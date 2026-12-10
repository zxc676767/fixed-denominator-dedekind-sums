import Dedekind.ProjectiveMixing
import Dedekind.ProjectiveCoefficients
import Dedekind.AffineWalkVariation

/-! # Quantitative decorrelation on the negative inverse graph modulo powers of seven -/

open Finset Filter
open scoped Classical Topology InnerProductSpace

namespace Dedekind.PrimePowerCorrelation

open ProjectiveAction ProjectiveFibers
open AffineWalkCounts (sigmaSum)
open AffineWalkVariation (variation gridMask)

noncomputable section

/-- Lebesgue integral of a linear combination of half-open interval indicators. -/
def integral {ι : Type*} (S : Finset ι) (w l r : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i*(r i-l i)

def sample {ι : Type*} (M : ℕ) (S : Finset ι) (w l r : ι → ℝ) (x : ZMod M) : ℝ :=
  ∑ i ∈ S, w i*gridMask M (l i) (r i) x

theorem centered_eq {ι : Type*} (M : ℕ) (S : Finset ι) (w l r : ι → ℝ) (x : ZMod M) :
    centeredGrid M S w l r x=sample M S w l r x-integral S w l r := by
  simp only [centeredGrid,sample,gridMask,integral,mul_sub,sum_sub_distrib]

private theorem centered_variation {ι : Type*} (M : ℕ) [NeZero M] (S : Finset ι) (w l r : ι → ℝ) :
    variation (centeredGrid M S w l r) ≤ 2*∑ i ∈ S, |w i| := by
  simpa only [sub_zero,centeredGrid,gridMask] using
    AffineWalkVariation.weighted_interval_variation M S w l r (fun i => r i-l i) 0

theorem raw_variation {ι : Type*} (M : ℕ) [NeZero M] (S : Finset ι) (w l r : ι → ℝ) :
    variation (sample M S w l r) ≤ 2*∑ i ∈ S, |w i| := by
  simpa only [sub_zero,sample] using
    AffineWalkVariation.weighted_interval_variation M S w l r (fun _ => 0) 0

private theorem seven_line_card (n : ℕ) : Nat.card (Line (7^n)) ≤ 4*(7^n).totient := by
  have h := line_totient_bound (M:=7^n) (by positivity)
  cases n with
  | zero => exact h.trans (by norm_num)
  | succ n => simpa [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) (by decide : Nat.Prime 7)] using h

/-- Uniform mean on the graph of u ↦ −u⁻¹ over the units of the residue ring. -/
def mean (M : ℕ) [NeZero M] (f g : ZMod M → ℝ) : ℝ :=
  (∑ u : (ZMod M)ˣ, f u.val*g (-(u⁻¹).val))/(M.totient:ℝ)

private theorem shifted_bound {M H : ℕ} [NeZero M] [NeZero H] (f g : ZMod M → ℝ)
    {R : ℝ} (hR : 0≤R) (hg : ∀ x, |g x|≤1)
    (hop : ‖SpectralShortWalk.operator (permRep M) (SpectralShortWalk.sigma H M) (chartVector f)‖ ≤
      Real.sqrt (Nat.card (Line M):ℝ)*R) :
    |sigmaSum H f g| ≤ (Nat.card (Line M):ℝ)*R := by
  let X := (Nat.card (Line M):ℝ)
  have hX : 0≤X := Nat.cast_nonneg _
  have hnorm : ‖chartVector g‖ ≤ Real.sqrt X := by
    simpa only [X,Nat.card_eq_fintype_card,mul_one] using
      vector_norm_bound (chartVector g) zero_le_one (chart_point_bound g zero_le_one hg)
  have hc := norm_inner_le_norm (𝕜:=ℂ)
    (SpectralShortWalk.operator (permRep M) (SpectralShortWalk.sigma H M) (chartVector f)) (chartVector g)
  rw [sigma_coefficient,Complex.norm_real,Real.norm_eq_abs] at hc
  apply hc.trans
  calc
    _ ≤ (Real.sqrt X*R)*Real.sqrt X :=
      mul_le_mul hop hnorm (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)
    _ = (Real.sqrt X)^2*R := by ring
    _ = _ := by rw [Real.sq_sqrt hX]

/-- A centered interval test can be paired with any bounded test of controlled
discrete variation. All constants and the lower cutoff for n are uniform in
the endpoints, coefficients and choice of the two functions. -/
theorem eventual_centered_correlation (D : ℕ) (hD : 0<D) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*}
      (S : Finset ι) (w l r : ι → ℝ) (g : ZMod (7^n) → ℝ),
      (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) →
      (∑ i ∈ S, |w i|) ≤ ((7:ℝ)^n)^(1-2/(D:ℝ)) →
      (∀ x, |centeredGrid (7^n) S w l r x| ≤ 1) → (∀ x, |g x|≤1) →
      variation g ≤ 2*((7:ℝ)^n)^(1-2/(D:ℝ)) →
      |mean (7^n) (centeredGrid (7^n) S w l r) g| ≤
        12*(((7:ℝ)^n)^(-ε)+((7:ℝ)^n)^(-(1/(D:ℝ)))) := by
  obtain ⟨ε,hε,hbound⟩ := eventual_bounded_test D D hD hD
  refine ⟨ε,hε,?_⟩
  filter_upwards [hbound] with n hn
  intro ι S w l r g hi hJ hf hg hvar
  let M : ℕ := 7^n
  let H : ℕ := 7^(n/D)
  let q := (7:ℝ)^n
  let θ := 1/(D:ℝ)
  let B := q^(1-2/(D:ℝ))
  let R := 3*q^(-ε)+2*q^(-θ)
  let X := (Nat.card (Line M):ℝ)
  let f := centeredGrid M S w l r
  have hq : 0<q := by dsimp [q]; positivity
  have hφ : (0:ℝ)<M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by dsimp [M]; positivity))
  have hR : 0≤R := by dsimp [R]; positivity
  have hs : ∀ P, ‖intervalTest M S w l r P‖ ≤ 1 := by
    rw [intervalTest_eq_chart]
    exact chart_point_bound f zero_le_one hf
  have hop : ‖SpectralShortWalk.operator (permRep M) (SpectralShortWalk.sigma H M) (chartVector f)‖
      ≤ Real.sqrt X*R := by simpa only [intervalTest_eq_chart] using hn S w l r hi hJ hs
  have hsigma := shifted_bound f g hR hg hop
  have htt : X ≤ 4*(M.totient:ℝ) := by
    dsimp [X,M]
    exact_mod_cast seven_line_card n
  have hφq : q ≤ 2*(M.totient:ℝ) := by
    dsimp [q,M]
    exact_mod_cast PrimePowerFlattening.half_totient n
  have hH : ((H-1 : ℕ):ℝ) ≤ q^θ := by
    calc
      _ ≤ (H:ℝ) := by exact_mod_cast Nat.sub_le H 1
      _ ≤ _ := by simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using (cutoff_scale n D hD).1
  have hsumvar : variation f+variation g ≤ 4*B := by
    have hF := (centered_variation M S w l r).trans
      (mul_le_mul_of_nonneg_left hJ (by norm_num : 0≤(2:ℝ)))
    change variation f≤2*B at hF
    change variation g≤2*B at hvar
    linarith
  have hpowers : q^θ*B = q*q^(-θ) := by
    dsimp [B]
    calc
      _ = q^(θ+(1-2/(D:ℝ))) := (Real.rpow_add hq _ _).symm
      _ = q^(1+(-θ)) := by congr 1; dsimp [θ]; ring
      _ = _ := by rw [Real.rpow_add hq,Real.rpow_one]
  let C := ∑ u : (ZMod M)ˣ, f u.val*g (-(u⁻¹).val)
  have hshift : |sigmaSum H f g-C| ≤ 4*(M.totient:ℝ)*q^(-θ) := by
    apply (AffineWalkVariation.sigma_deshift H f g hf hg).trans
    calc
      _ ≤ (q^θ*(4*B))/2 := div_le_div_of_nonneg_right
        (mul_le_mul hH hsumvar (add_nonneg (AffineWalkVariation.variation_nonneg _) (AffineWalkVariation.variation_nonneg _))
          (Real.rpow_nonneg hq.le _)) (by norm_num)
      _ = 2*(q^θ*B) := by ring
      _ = 2*(q*q^(-θ)) := by rw [hpowers]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hφq (Real.rpow_nonneg hq.le (-θ))]
  change |C/(M.totient:ℝ)| ≤ _
  rw [abs_div,abs_of_pos hφ]
  apply (div_le_iff₀ hφ).mpr
  calc
    _ = |(C-sigmaSum H f g)+sigmaSum H f g| := by rw [sub_add_cancel]
    _ ≤ |sigmaSum H f g-C|+|sigmaSum H f g| := by
      rw [abs_sub_comm (sigmaSum H f g) C]
      exact abs_add_le ..
    _ ≤ 4*(M.totient:ℝ)*q^(-θ)+(4*(M.totient:ℝ))*R :=
      add_le_add hshift (hsigma.trans (mul_le_mul_of_nonneg_right htt hR))
    _ = _ := by dsimp [R,θ,q]; ring

end
end Dedekind.PrimePowerCorrelation
