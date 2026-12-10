import Dedekind.FullProjectiveCutoff
import Dedekind.MixedStoppedEnds

/-! # From decay in large dimensions to correlation on the unshifted inverse graph -/

open Finset
open scoped Classical InnerProductSpace

namespace Dedekind.FullModulus

open Nonsplit (SL)
open ProjectiveFibers ProjectiveAction
open SpectralShortWalk (operator sigma)
open SpectralFlattening (Unitary Irreducible)
open AffineWalkCounts (sigmaSum)
open AffineWalkVariation (variation)
open PrimePowerCorrelation (mean)
noncomputable section

/-- Finite estimate at the original modulus. Both the loss from moving the inverse
graph and the loss from every low conductor are explicit in the last term. -/
theorem centered_bound {q H : ℕ} [NeZero q] [NeZero H] {X b J : ℝ}
    (hb : 0≤b) (hX : 0≤X) (hH : ((H-1:ℕ):ℝ)≤X)
    (hlarge : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [Nontrivial E] (τ : Representation ℂ (SL q) E), Unitary τ →
      Irreducible τ → X < (64:ℝ)^64*(Module.finrank ℂ E:ℝ)^2 →
      ‖operator τ (sigma H q)‖≤b)
    {ι : Type*} (S : Finset ι) (w l r : ι → ℝ) (g : ZMod q → ℝ)
    (hi : ∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) (hJ : (∑ i ∈ S, |w i|)≤J)
    (hf : ∀ x, |centeredGrid q S w l r x|≤1) (hg : ∀ x, |g x|≤1)
    (hvar : variation g≤2*J) :
    |mean q (centeredGrid q S w l r) g| ≤
      (4:ℝ)^q.primeFactors.card*(b+2*((q.divisors.card:ℝ)+1)*J*X/q) := by
  let f := centeredGrid q S w l r
  let v := intervalTest q S w l r
  let N := Real.sqrt (Nat.card (Line q):ℝ)
  let W := (4:ℝ)^q.primeFactors.card
  let τ := (q.divisors.card:ℝ)
  let R := b+τ*(J*(2*X/q))
  let C := ∑ u : (ZMod q)ˣ, f u.val*g (-(u⁻¹).val)
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hφ : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hN : 0≤N := Real.sqrt_nonneg _
  have hW : 0≤W := by dsimp [W]; positivity
  have hJ0 : 0≤J := (sum_nonneg fun _ _ => abs_nonneg _).trans hJ
  have hR : 0≤R := by dsimp [R,τ]; positivity
  have hsup : ∀ P, ‖v P‖≤1 := by
    dsimp only [v]; rw [intervalTest_eq_chart]; exact chart_point_bound f zero_le_one hf
  have hv : ‖v‖≤N := by simpa only [N,mul_one] using vector_norm_bound v zero_le_one hsup
  have hop : ‖operator (permRep q) (sigma H q) v‖ ≤ N*R := by
    apply (interval_of_dimension hb hlarge S w l r hi hX).trans
    calc
      _ ≤ b*N+τ*(N*(J*(2*X/q))) := add_le_add (mul_le_mul_of_nonneg_left hv hb)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (by positivity)) hN) (Nat.cast_nonneg _))
      _ = _ := by dsimp [R]; ring
  have hσ := MixedWalk.shifted_bound f g hR hg (H:=H) (by simpa only [v,intervalTest_eq_chart] using hop)
  have hline : (Nat.card (Line q):ℝ)≤W*q.totient := by
    dsimp [W]; exact_mod_cast line_totient_bound (NeZero.pos q)
  have hratio : (q:ℝ)≤W*q.totient := by
    dsimp [W]; exact_mod_cast (nat_le_pow_primeFactors_mul_totient q).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤4) _))
  have hFvar : variation f≤2*J := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hJ (by norm_num))
    simpa only [f,sub_zero,centeredGrid,AffineWalkVariation.gridMask] using
      AffineWalkVariation.weighted_interval_variation q S w l r (fun i => r i-l i) 0
  have hshift : |sigmaSum H f g-C|≤2*X*J := by
    apply (AffineWalkVariation.sigma_deshift H f g hf hg).trans
    apply (div_le_div_of_nonneg_right (mul_le_mul hH (add_le_add hFvar hvar)
      (add_nonneg (AffineWalkVariation.variation_nonneg f) (AffineWalkVariation.variation_nonneg g)) hX)
      (by norm_num : (0:ℝ)≤2)).trans_eq
    ring
  change |C/(q.totient:ℝ)|≤_
  rw [abs_div,abs_of_pos hφ,div_le_iff₀ hφ]
  calc
    _ = |(C-sigmaSum H f g)+sigmaSum H f g| := by rw [sub_add_cancel]
    _ ≤ |sigmaSum H f g-C|+|sigmaSum H f g| := by rw [abs_sub_comm (sigmaSum H f g) C]; exact abs_add_le ..
    _ ≤ 2*X*J+(W*q.totient)*R := add_le_add hshift (hσ.trans (mul_le_mul_of_nonneg_right hline hR))
    _ ≤ (W*q.totient)*(2*X*J/q)+(W*q.totient)*R := by
      apply add_le_add_right
      calc
        _ = (q:ℝ)*(2*X*J/q) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by dsimp [W,R,τ]; ring

end
end Dedekind.FullModulus
