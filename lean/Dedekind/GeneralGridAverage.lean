import Dedekind.GeneralInverseCorrelation
import Dedekind.ReducedGridRay

/-! # Averaging ordinary and reflected interval tests over reduced numerators -/

open Finset
open scoped BigOperators Classical

namespace Dedekind.GeneralInverseCorrelation

open AffineWalkVariation (gridMask)
open PrimePowerCorrelation (sample)

noncomputable section

variable {q : ℕ} [NeZero q]

/-- Uniform unit-grid discrepancy per interval. -/
def meshError (q : ℕ) : ℝ := 2*(4:ℝ)^q.primeFactors.card/q

theorem unitAverage_neg (f : ZMod q → ℝ) : unitAverage (fun x => f (-x)) = unitAverage f := by
  unfold unitAverage
  exact congrArg (fun z : ℝ => z/q.totient) (Equiv.sum_comp (Equiv.neg ((ZMod q)ˣ)) (fun u => f u.val))

omit [NeZero q] in
private theorem unit_ne_zero (hq : 2 ≤ q) (u : (ZMod q)ˣ) : u.val ≠ 0 := by
  intro h
  have hc := ZMod.val_coe_unit_coprime u
  rw [h,ZMod.val_zero,Nat.coprime_zero_left] at hc
  omega

theorem unitAverage_mask {l r : ℝ} (hq : 2≤q) (hl : 0≤l) (hlr : l≤r) (hr : r≤1) :
    |unitAverage (gridMask q l r) - (r-l)| ≤ meshError q := by
  have hq' : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hφ : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  let f := fun a : ℕ => if 1-r < (a:ℝ)/q ∧ (a:ℝ)/q ≤ 1-l then (1:ℝ) else 0
  have he (u : (ZMod q)ˣ) : gridMask q l r (-u.val) = f u.val.val := by
    letI : NeZero u.val := ⟨unit_ne_zero hq u⟩
    have hc : ((-u.val).val:ℝ)/q=1-(u.val.val:ℝ)/q := by
      rw [ZMod.val_neg_of_ne_zero u.val,Nat.cast_sub u.val.val_lt.le,sub_div,div_self hq']
    unfold f gridMask
    rw [hc]
    have hh : (l≤1-(u.val.val:ℝ)/q ∧ 1-(u.val.val:ℝ)/q<r) ↔
        (1-r<(u.val.val:ℝ)/q ∧ (u.val.val:ℝ)/q≤1-l) := by
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [hh]
  have hc : unitAverage (gridMask q l r)=((gridInterval q (1-r) (1-l)).card:ℝ)/q.totient := by
    rw [← unitAverage_neg (gridMask q l r),unitAverage]
    apply congrArg (fun z : ℝ => z/q.totient)
    calc
      _ = ∑ u : (ZMod q)ˣ, f u.val.val := Finset.sum_congr rfl (fun u _ => he u)
      _ = ∑ a ∈ units q, f a :=
        ((reducedUnitEquiv q).symm.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ _)
      _ = _ := by unfold f gridInterval; rw [← Finset.sum_filter]; simp
  rw [hc]
  have h := gridInterval_discrepancy hq (sub_nonneg.mpr hr) (sub_le_sub_left hlr 1) (by linarith : 1-l≤1)
  rw [show 1-l-(1-r)=r-l by ring] at h
  have he' : ((gridInterval q (1-r) (1-l)).card:ℝ)/q.totient-(r-l) =
      (((gridInterval q (1-r) (1-l)).card:ℝ)-q.totient*(r-l))/q.totient := by field_simp
  rw [he',abs_div,abs_of_pos hφ]
  apply (div_le_div_of_nonneg_right h hφ.le).trans
  simpa only [meshError,mul_div_assoc] using
    mul_le_mul_of_nonneg_left (pow_primeFactors_div_totient_le (NeZero.pos q)) (show (0:ℝ)≤2 by norm_num)

/-- The error is uniform in the real endpoints and the signs of the coefficients. -/
theorem unitAverage_sample {ι : Type*} (hq : 2≤q) (S : Finset ι) (w l r : ι → ℝ)
    (hI : ∀ i∈S,0≤l i ∧ l i≤r i ∧ r i≤1) :
    |unitAverage (sample q S w l r)-PrimePowerCorrelation.integral S w l r| ≤
      (∑ i∈S, |w i|)*meshError q := by
  have havg : unitAverage (sample q S w l r) = ∑ i∈S, w i*unitAverage (gridMask q (l i) (r i)) := by
    unfold unitAverage sample
    rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by rw [←Finset.mul_sum,mul_div_assoc])
  rw [havg,PrimePowerCorrelation.integral,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (unitAverage_mask hq (hI i hi).1 (hI i hi).2.1 (hI i hi).2.2) (abs_nonneg _)

end
end Dedekind.GeneralInverseCorrelation
