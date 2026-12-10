import Dedekind.ProjectiveAction
import Dedekind.UnitaryKernelSplit

/-! # Simultaneous removal of small conductors from a projective interval test -/

open Finset
open scoped Classical InnerProductSpace

namespace Dedekind.UnitaryKernelSplit

universe u
variable {G ι : Type*} {V : Type u} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

noncomputable section

theorem stable_projection_commutes (ρ : Representation ℂ G V) (hu : SpectralFlattening.Unitary ρ)
    (A : Submodule ℂ V) (hA : Stable ρ A) (g : G) (v : V) :
    A.starProjection (ρ g v) = ρ g (A.starProjection v) := by
  apply A.eq_starProjection_of_mem_orthogonal (hA g (A.starProjection_apply_mem v))
  rw [← map_sub]
  exact stable_orthogonal ρ hu A hA g (A.sub_starProjection_mem_orthogonal v)

noncomputable def highSpace (ρ : Representation ℂ G V) (K : ι → Subgroup G) (s : Finset ι) :
    Submodule ℂ V := s.inf fun i => (fixedSpace ρ (K i))ᗮ

omit [FiniteDimensional ℂ V] in
theorem highSpace_stable (ρ : Representation ℂ G V) (hu : SpectralFlattening.Unitary ρ)
    (K : ι → Subgroup G) (hK : ∀ i, (K i).Normal) (s : Finset ι) : Stable ρ (highSpace ρ K s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [highSpace, Stable]
  | insert i s hi ih =>
    rw [highSpace, Finset.inf_insert]
    intro g x hx
    letI := hK i
    exact ⟨stable_fixedSpace_orthogonal ρ hu (K i) g hx.1, ih g hx.2⟩

/-- The low-conductor error for a simultaneous cutoff costs at most the sum
of the individual projection errors, including when the kernels overlap. -/
theorem distance_highSpace (ρ : Representation ℂ G V) (hu : SpectralFlattening.Unitary ρ)
    (K : ι → Subgroup G) (hK : ∀ i, (K i).Normal) (s : Finset ι) (v : V) :
    ‖v-(highSpace ρ K s).starProjection v‖ ≤ ∑ i ∈ s, ‖(fixedSpace ρ (K i)).starProjection v‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [highSpace, Submodule.starProjection_top]
  | insert i s hi ih =>
    let A := highSpace ρ K s
    let L := fixedSpace ρ (K i)
    have hA := highSpace_stable ρ hu K hK s
    have hs : highSpace ρ K (insert i s) = Lᗮ ⊓ A := Finset.inf_insert ..
    have hfix (y : V) (hy : y ∈ L) : A.starProjection y ∈ L := by
      apply mem_fixedSpace.mpr
      intro g hg
      rw [← stable_projection_commutes ρ hu A hA, mem_fixedSpace.mp hy g hg]
    let w := A.starProjection (Lᗮ.starProjection v)
    have hw : w ∈ Lᗮ ⊓ A := by
      refine ⟨?_, A.starProjection_apply_mem _⟩
      intro y hy
      rw [show w = A.starProjection (Lᗮ.starProjection v) from rfl,
        ← A.inner_starProjection_left_eq_right]
      exact (L.mem_orthogonal _).mp (Lᗮ.starProjection_apply_mem v) _ (hfix _ hy)
    rw [hs, Finset.sum_insert hi]
    calc
      _ ≤ ‖v-w‖ := by
        rw [Submodule.starProjection_minimal]
        exact ciInf_le (f := fun z : ↥(Lᗮ ⊓ A) => ‖v-(z:V)‖)
          ⟨(0:ℝ), fun x hx => by obtain ⟨y,rfl⟩ := hx; exact norm_nonneg _⟩ ⟨w,hw⟩
      _ ≤ ‖v-A.starProjection v‖ + ‖A.starProjection v-w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (∑ j ∈ s, ‖(fixedSpace ρ (K j)).starProjection v‖) + ‖L.starProjection v‖ := by
        apply add_le_add ih
        dsimp only [w]
        rw [← map_sub, L.starProjection_orthogonal_val, sub_sub_cancel]
        exact A.norm_starProjection_apply_le _
      _ = _ := add_comm ..

theorem fourier_bound_highSpace_of_all [Fintype G] (ρ : Representation ℂ G V)
    (hu : SpectralFlattening.Unitary ρ) (K : ι → Subgroup G) (hK : ∀ i, (K i).Normal)
    (s : Finset ι) (μ : G → ℂ) {b : ℝ} (hb : 0≤b)
    (hblocks : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [Nontrivial E] (τ : Representation ℂ G E),
      SpectralFlattening.Unitary τ → SpectralFlattening.Irreducible τ →
      (∀ i∈s, ∃ g∈K i, τ g≠1) → ‖SpectralFlattening.fourierOperator τ μ‖≤b)
    {v : V} (hv : v∈highSpace ρ K s) :
    ‖SpectralFlattening.fourierOperator ρ μ v‖≤b*‖v‖ := by
  apply fourier_bound_on_stable ρ hu _ (highSpace_stable ρ hu K hK s) μ hb _ hv
  intro P hP hne hi hsub
  letI : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hne
  exact hblocks (ρ.subrepresentation P hP) (unitary_subrepresentation ρ hu P hP) hi
    (fun i his => detects_of_high ρ (K i) hP hne (hsub.trans (Finset.inf_le his)))

end

end Dedekind.UnitaryKernelSplit

namespace Dedekind.ProjectiveAction

open ProjectiveFibers UnitaryKernelSplit

theorem projection_eq_low {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q) (v : Space q) :
    (fixedSpace (permRep q) (DenseGroup.reduction hd).ker).starProjection v = low hd v := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · apply mem_fixedSpace.mpr
    intro g hg
    ext P
    change fiberValue hd v (reduce hd (g⁻¹ • P)) = fiberValue hd v (reduce hd P)
    rw [reduce_smul, map_inv, show DenseGroup.reduction hd g = 1 from hg, inv_one, one_smul]
  · apply mem_fixedSpace_orthogonal.mpr
    exact fun w hw => residual_orthogonal hd v w (fun g => hw g.val g.property)

end Dedekind.ProjectiveAction
