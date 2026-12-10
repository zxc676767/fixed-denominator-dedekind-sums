import Dedekind.MixedWalkProjective
import Dedekind.PrimePowerCorrelation

/-! # The unshifted affine inverse graph at mixed moduli -/

open Finset Filter
open scoped Classical Topology InnerProductSpace

namespace Dedekind.MixedWalk

open ProjectiveAction ProjectiveFibers
open AffineWalkCounts (sigmaSum)
open AffineWalkVariation (variation)
open PrimePowerCorrelation (mean)

noncomputable section

theorem shifted_bound {M H : ℕ} [NeZero M] [NeZero H] (f g : ZMod M → ℝ)
    {R : ℝ} (hR : 0≤R) (hg : ∀ x, |g x|≤1)
    (hop : ‖SpectralShortWalk.operator (permRep M) (SpectralShortWalk.sigma H M) (chartVector f)‖ ≤
      Real.sqrt (Nat.card (Line M):ℝ)*R) : |sigmaSum H f g| ≤ (Nat.card (Line M):ℝ)*R := by
  let X := (Nat.card (Line M):ℝ)
  have hX : 0≤X := Nat.cast_nonneg _
  have hnorm : ‖chartVector g‖≤Real.sqrt X := by
    simpa only [X,Nat.card_eq_fintype_card,mul_one] using
      vector_norm_bound (chartVector g) zero_le_one (chart_point_bound g zero_le_one hg)
  have hc := norm_inner_le_norm (𝕜:=ℂ)
    (SpectralShortWalk.operator (permRep M) (SpectralShortWalk.sigma H M) (chartVector f)) (chartVector g)
  rw [sigma_coefficient,Complex.norm_real,Real.norm_eq_abs] at hc
  apply hc.trans
  calc
    _ ≤ (Real.sqrt X*R)*Real.sqrt X := mul_le_mul hop hnorm (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)
    _ = (Real.sqrt X)^2*R := by ring
    _ = _ := by rw [Real.sq_sqrt hX]

/-- The full graph contains exactly one point for each unit. The elementary cardinality
loss is explicit and involves only the number of distinct prime factors. -/
theorem eventual_graph_raw (D : ℕ) (hD : 0<D) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, [NeZero a] → a.Coprime 7 →
      (a:ℝ) ≤ ((7:ℝ)^n)^((1/(D:ℝ))/24) → ∀ {ι : Type*}
      (S : Finset ι) (w l r : ι → ℝ) (g : ZMod (a*7^n) → ℝ),
      (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) → (∑ i ∈ S, |w i|) ≤ ((7:ℝ)^n)^(1-2/(D:ℝ)) →
      (∀ x, |centeredGrid (a*7^n) S w l r x|≤1) → (∀ x, |g x|≤1) →
      variation g ≤ 2*((7:ℝ)^n)^(1-2/(D:ℝ)) →
      |mean (a*7^n) (centeredGrid (a*7^n) S w l r) g| ≤
        (4:ℝ)^(a*7^n).primeFactors.card*(3*((7:ℝ)^n)^(-ε)+4*((7:ℝ)^n)^(-(1/(D:ℝ)))) := by
  obtain ⟨ε,hε,ht⟩ := eventual_bounded D D hD hD
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with n hn
  intro a _ hc ha ι S w l r g hi hJ hf hg hv
  let M := a*7^n
  let H := 7^(n/D)
  let E := (7:ℝ)^n
  let θ := 1/(D:ℝ)
  let B := E^(1-2/(D:ℝ))
  let R := 3*E^(-ε)+2*E^(-θ)
  let W := (4:ℝ)^M.primeFactors.card
  let f := centeredGrid M S w l r
  have hM : 0<M := Nat.mul_pos (NeZero.pos a) (by positivity)
  have hE : 0<E := by dsimp [E]; positivity
  have hφ : (0:ℝ)<M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  have hR : 0≤R := by dsimp [R]; positivity
  have hs : ∀ P, ‖intervalTest M S w l r P‖≤1 := by
    rw [intervalTest_eq_chart]; exact chart_point_bound f zero_le_one hf
  have hT := hn a hc ha S w l r hi hJ hs
  have hσ := shifted_bound f g hR hg (H:=H) (by simpa only [intervalTest_eq_chart] using hT)
  have hX : (Nat.card (Line M):ℝ) ≤ W*M.totient := by dsimp [W]; exact_mod_cast line_totient_bound hM
  have hEφ : E≤W*M.totient := by
    have he : E≤(M:ℝ) := by
      dsimp [E,M]; push_cast; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast NeZero.pos a)
    apply he.trans
    dsimp only [W]
    have hh := nat_le_pow_primeFactors_mul_totient M
    exact_mod_cast hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤4) _))
  have hH : ((H-1:ℕ):ℝ)≤E^θ := (show ((H-1:ℕ):ℝ)≤H by exact_mod_cast Nat.sub_le H 1).trans
    (by simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using (cutoff_scale n D hD).1)
  have hvar : variation f+variation g≤4*B := by
    have hF : variation f≤2*∑ i∈S, |w i| := by
      simpa only [f,sub_zero,centeredGrid,AffineWalkVariation.gridMask] using
        AffineWalkVariation.weighted_interval_variation M S w l r (fun i => r i-l i) 0
    change _≤B at hJ
    change _≤2*B at hv
    linarith
  have hpowers : E^θ*B=E*E^(-θ) := by
    dsimp [B]
    calc
      _ = E^(θ+(1-2/(D:ℝ))) := (Real.rpow_add hE _ _).symm
      _ = E^(1+(-θ)) := by congr 1; dsimp [θ]; ring
      _ = _ := by rw [Real.rpow_add hE,Real.rpow_one]
  let C := ∑ u : (ZMod M)ˣ, f u.val*g (-(u⁻¹).val)
  have hshift : |sigmaSum H f g-C| ≤ 2*(W*M.totient)*E^(-θ) := by
    apply (AffineWalkVariation.sigma_deshift H f g hf hg).trans
    calc
      _ ≤ (E^θ*(4*B))/2 := div_le_div_of_nonneg_right
        (mul_le_mul hH hvar (add_nonneg (AffineWalkVariation.variation_nonneg _) (AffineWalkVariation.variation_nonneg _))
          (Real.rpow_nonneg hE.le _)) (by norm_num)
      _ = 2*(E^θ*B) := by ring
      _ = 2*(E*E^(-θ)) := by rw [hpowers]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hEφ (Real.rpow_nonneg hE.le (-θ))]
  change |C/(M.totient:ℝ)| ≤ _
  rw [abs_div,abs_of_pos hφ]
  apply (div_le_iff₀ hφ).mpr
  calc
    _ = |(C-sigmaSum H f g)+sigmaSum H f g| := by rw [sub_add_cancel]
    _ ≤ |sigmaSum H f g-C|+|sigmaSum H f g| := by rw [abs_sub_comm (sigmaSum H f g) C]; exact abs_add_le ..
    _ ≤ 2*(W*M.totient)*E^(-θ)+(W*M.totient)*R := add_le_add hshift (hσ.trans (mul_le_mul_of_nonneg_right hX hR))
    _ = _ := by dsimp [R,W,M,E,θ]; ring

/-- Uniform power saving on the *unshifted* inverse graph at the full mixed
modulus, for left interval tests and all bounded right tests of controlled variation. -/
theorem eventual_centered_correlation (D : ℕ) (hD : 0<D) :
    ∃ C η : ℝ, 0<C ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, [NeZero a] → a.Coprime 7 →
      (a:ℝ) ≤ ((7:ℝ)^n)^((1/(D:ℝ))/24) → ∀ {ι : Type*}
      (S : Finset ι) (w l r : ι → ℝ) (g : ZMod (a*7^n) → ℝ),
      (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) → (∑ i ∈ S, |w i|)≤((7:ℝ)^n)^(1-2/(D:ℝ)) →
      (∀ x, |centeredGrid (a*7^n) S w l r x|≤1) → (∀ x, |g x|≤1) →
      variation g ≤ 2*((7:ℝ)^n)^(1-2/(D:ℝ)) →
      |mean (a*7^n) (centeredGrid (a*7^n) S w l r) g| ≤ C*((7:ℝ)^n)^(-η) := by
  obtain ⟨ε,hε,ht⟩ := eventual_graph_raw D hD
  let θ := 1/(D:ℝ)
  have hθ : 0<θ := by dsimp [θ]; positivity
  let η := min ε θ/2
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨C,hC,hbound⟩ := four_pow_primeFactors_subpower (show 0<η/2 by positivity)
  refine ⟨7*C,η,by positivity,hη,?_⟩
  filter_upwards [ht] with n hn
  intro a _ hc ha ι S w l r g hi hJ hf hg hv
  apply (hn a hc ha S w l r g hi hJ hf hg hv).trans
  let E := (7:ℝ)^n
  have hE : 1≤E := one_le_pow₀ (by norm_num)
  have hEpos := zero_lt_one.trans_le hE
  have hθ₁ : θ≤1 := (div_le_one (by exact_mod_cast hD : 0<(D:ℝ))).mpr (by exact_mod_cast hD)
  have haE : (a:ℝ)≤E := ha.trans ((Real.rpow_le_rpow_of_exponent_le hE (by linarith : θ/24≤1)).trans_eq (Real.rpow_one E))
  have hM : ((a*7^n:ℕ):ℝ)≤E^2 := by
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_two]
    exact mul_le_mul_of_nonneg_right haE hEpos.le
  have hW : (4:ℝ)^(a*7^n).primeFactors.card≤C*E^η := by
    apply (hbound (a*7^n) (Nat.mul_pos (NeZero.pos a) (by positivity))).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply (Real.rpow_le_rpow (by positivity) hM (by positivity : 0≤η/2)).trans_eq
    rw [←Real.rpow_natCast_mul hEpos.le]; congr 1; norm_num; ring
  have hε' : E^(-ε)≤E^(-2*η) := Real.rpow_le_rpow_of_exponent_le hE (by dsimp [η]; linarith [min_le_left ε θ])
  have hθ' : E^(-θ)≤E^(-2*η) := Real.rpow_le_rpow_of_exponent_le hE (by dsimp [η]; linarith [min_le_right ε θ])
  calc
    _ ≤ (C*E^η)*(7*E^(-2*η)) := mul_le_mul hW (by linarith only [hε',hθ'])
      (by positivity) (mul_nonneg hC.le (Real.rpow_nonneg hEpos.le _))
    _ = 7*C*(E^η*E^(-2*η)) := by ring
    _ = _ := by rw [←Real.rpow_add hEpos,show η + (-2*η) = -η by ring]

end
end Dedekind.MixedWalk
