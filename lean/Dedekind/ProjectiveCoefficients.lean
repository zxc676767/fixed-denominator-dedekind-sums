import Dedekind.ProjectiveAction
import Dedekind.AffineWalkCounts

/-! # Identifying the projective matrix coefficient with the weighted affine graph -/

open Finset
open scoped Classical InnerProductSpace ComplexConjugate

namespace Dedekind.ProjectiveAction

open Nonsplit (SL)
open ProjectiveFibers
open AffineWalkCounts (affineTestSum sigmaSum)

noncomputable section

variable {M : ℕ} [NeZero M]

private theorem extension_as_sum (f : ZMod M → ℝ) (P : Line M) :
    affineExtension f P = ∑ y : ZMod M, if P=affine y then f y else 0 := by
  by_cases hp : P ∈ Set.range affine
  · obtain ⟨x,rfl⟩ := hp
    simp [extension_affine,(affine_injective M).eq_iff]
  · have h (y : ZMod M) : P≠affine y := fun he => hp ⟨y,he.symm⟩
    simp [affineExtension,hp,h]

private theorem affine_sum (f : ZMod M → ℝ) (g : Line M → ℝ) :
    (∑ P : Line M, affineExtension f P*g P) = ∑ x : ZMod M, f x*g (affine x) := by
  let e : ZMod M ↪ Line M := ⟨affine,affine_injective M⟩
  calc
    _ = ∑ P ∈ univ.map e, affineExtension f P*g P := by
      symm
      apply sum_subset (subset_univ _)
      intro P _ hp
      have hn : P ∉ Set.range affine := by
        rintro ⟨x,rfl⟩
        exact hp (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
      simp [affineExtension,hn]
    _ = _ := by simp [e,extension_affine]

theorem chart_coefficient (S : SL M) (f g : ZMod M → ℝ) :
    ⟪permRep M S (chartVector f),chartVector g⟫_ℂ = Complex.ofReal (affineTestSum S f g) := by
  let F := affineExtension f
  let G := affineExtension g
  have hp : (∑ P : Line M, F (S⁻¹ • P)*G P) =
      ∑ P : Line M, F P*G (S • P) := by
    have h := (Equiv.sum_comp (MulAction.toPerm S : Line M ≃ Line M) (fun P => F (S⁻¹ • P)*G P)).symm
    simpa only [MulAction.toPerm_apply,inv_smul_smul] using h
  rw [PiLp.inner_apply]
  calc
    _ = ((∑ P : Line M, F (S⁻¹ • P)*G P : ℝ):ℂ) := by
      simp [F,G,RCLike.inner_apply,mul_comm]
    _ = ((∑ x : ZMod M, f x*G (S • affine x) : ℝ):ℂ) := congrArg Complex.ofReal
      (hp.trans (affine_sum f (fun P => G (S • P))))
    _ = _ := by
      apply congrArg Complex.ofReal
      apply sum_congr rfl
      intro x _
      rw [show G (S • affine x)=_ from extension_as_sum g (S • affine x),mul_sum]
      apply sum_congr rfl
      intro y _
      split <;> simp_all

theorem sigma_coefficient (H : ℕ) [NeZero H] (f g : ZMod M → ℝ) :
    ⟪SpectralShortWalk.operator (permRep M) (SpectralShortWalk.sigma H M) (chartVector f),
      chartVector g⟫_ℂ = (sigmaSum H f g:ℂ) := by
  rw [SpectralShortWalk.operator_apply,sum_inner]
  simp only [inner_smul_left,Complex.conj_ofReal,chart_coefficient,sigmaSum,Complex.ofReal_sum,Complex.ofReal_mul]

/-- On the affine chart this is the actual interval function sampled on
the grid, with the Lebesgue length of each interval removed. -/
def centeredGrid {ι : Type*} (M : ℕ) (S : Finset ι) (w l r : ι → ℝ) (x : ZMod M) : ℝ :=
  ∑ i ∈ S, w i*((if l i ≤ (x.val:ℝ)/M ∧ (x.val:ℝ)/M < r i then 1 else 0)-(r i-l i))

theorem intervalTest_eq_chart {ι : Type*} (S : Finset ι) (w l r : ι → ℝ) :
    intervalTest M S w l r = chartVector (centeredGrid M S w l r) := by
  ext P
  rw [intervalTest,space_sum_apply]
  by_cases hp : P ∈ Set.range affine
  · obtain ⟨x,rfl⟩ := hp
    simp [intervalVector, centeredGrid,chartVector_apply,extension_affine,PiLp.smul_apply]
  · simp [intervalVector,chartVector_apply,affineExtension,hp,PiLp.smul_apply]

theorem chart_point_bound (f : ZMod M → ℝ) {b : ℝ} (hb : 0≤b) (hf : ∀ x, |f x|≤b) :
    ∀ P : Line M, ‖chartVector f P‖ ≤ b := by
  intro P
  by_cases hp : P ∈ Set.range affine
  · obtain ⟨x,rfl⟩ := hp
    simpa using hf x
  · simp [affineExtension,hp,hb]

end
end Dedekind.ProjectiveAction
