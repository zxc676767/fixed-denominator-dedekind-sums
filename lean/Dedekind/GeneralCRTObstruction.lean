import Dedekind.GeneralCRTKernel
import Dedekind.SquarefreeSmoothSpectrum

/-! # Finite counting-norm obstruction for all integer moduli from prime-field coverage -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.GeneralCRT

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)
open BlockGrowth (blockCost smoothLoss)

noncomputable section

theorem lower_cut {q H L p : ℕ} [NeZero H] (hq : 1<q) (hL : 0<L) (hsize : q^4≤H^L)
    (hp : p∈largePrimes q H L) : (q:ℝ)^((1:ℝ)/(factorLimit L:ℝ)) ≤ min (H:ℝ) (p:ℝ) := by
  let E := factorLimit L
  have hE : 0<E := by dsimp [E,factorLimit]; positivity
  have hLE : L≤E := Nat.le_mul_of_pos_left L (Nat.mul_pos (by decide : 0<8) hL)
  have hqH : q≤H^E := (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (by decide : 1≤4) : q≤q^4).trans
    (hsize.trans (Nat.pow_le_pow_right (NeZero.pos H) hLE))
  have root (m : ℕ) (hm : q ≤ m^E) : (q:ℝ)^((1:ℝ)/(E:ℝ)) ≤ m := by
    have hr : 0<(E:ℝ) := Nat.cast_pos.mpr hE
    calc
      _ ≤ ((m:ℝ)^E)^((1:ℝ)/(E:ℝ)) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) (by positivity)
      _ = _ := by rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _),one_div,mul_inv_cancel₀ hr.ne',Real.rpow_one]
  exact le_min (root _ hqH) (root _ ((large_bounds hq hsize).2 p hp).2)

/-- Every arithmetic lifting and CRT assertion is proved inside the finite
reduction. The remaining input controls a single large prime field. -/
theorem norm_of_field_input {q H L w D : ℕ} [NeZero q] [NeZero H] {c : ℝ}
    (hfield : PrimeFieldInput w D c) (hq : 1<q) (hL : 0<L) (hsize : q^4≤H^L)
    (j : ℕ) (A : Finset (SL q)) (g : SL q) {C : ℝ} (hC : 0<C)
    (hA : IsApproximateSubgroup C (A:Set (SL q)))
    (hsz : (A.card:ℝ)≤C/(l2 (doubles (empirical (shortWalk H q)) j))^2)
    (hmass : C⁻¹≤∑x∈({g}*A:Finset _),doubles (empirical (shortWalk H q)) j x)
    (h7 : ∀ p∈largePrimes q H L,7≤p)
    (hnum : ∀ p∈largePrimes q H L,(8:ℝ)^16*(blockCost q C)^96<p)
    (hcut : ∀ p∈largePrimes q H L,c*C^D < min (H:ℝ) (p:ℝ)) :
    (q:ℝ)^3*(l2 (doubles (empirical (shortWalk H q)) j))^2≤C^(wordBound L w)*smoothLoss q L C := by
  obtain ⟨R,k,hR,hk,hkB,hQ,hker⟩ := kernel_of_field_covers hq hL hsize j A g hC hA hmass h7 hnum
    (fun p hp => hfield j A g hC hA hsz hmass p (mem_filter.mp hp).1 (h7 p hp) (hcut p hp))
  have hv := WeightedBSG.l2_pos_of_sum_one _ (ProjectedWalk.doubles_probability
    (f:=empirical (shortWalk H q)) (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) j).2
  have hpos : 0<wordBound L w := Nat.mul_pos (lt_of_lt_of_le (by dsimp [BlockGrowth.smoothLength,BlockGrowth.anchoredLength]; positivity : 0<BlockGrowth.smoothLength L)
    (le_max_left ..)) (pow_pos (by decide : 0<attachLength) _)
  exact BlockGrowth.norm_from_kernel hpos hR hk A hC hv hA hsz hkB hQ hker

end
end Dedekind.GeneralCRT
