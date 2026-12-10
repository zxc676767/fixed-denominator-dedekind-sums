import Dedekind.GeneralExceedanceMean

/-! # Same-end lower bounds for all positive factorial moments -/

open Filter
open scoped Topology
namespace Dedekind.GeneralExceedance
open FixedDenominator
noncomputable section

theorem falling_mono {a b : ℕ} (hab : a≤b) (k : ℕ) : a.descFactorial k≤b.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul (Nat.sub_le_sub_right hab k) ih

/-- Count ordered distinct tuples using one of the two disjoint blocks. -/
theorem falling_add (a b k : ℕ) :
    a.descFactorial (k+1)+b.descFactorial (k+1)≤(a+b).descFactorial (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := k+1
    change (a-m)*a.descFactorial m+(b-m)*b.descFactorial m≤((a+b)-m)*(a+b).descFactorial m
    calc
      _ ≤ (a+b-m)*a.descFactorial m+(a+b-m)*b.descFactorial m := Nat.add_le_add
        (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = (a+b-m)*(a.descFactorial m+b.descFactorial m) := (Nat.mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ ih

def factorialMean (x : ℝ) (k q : ℕ) : ℝ := average q fun a => ((exceed q a x).descFactorial k:ℝ)

theorem factorial_bounded {x : ℝ} (hx : 0<x) (k : ℕ) :
    IsBoundedUnder (·≤·) atTop (factorialMean x k) ∧ IsBoundedUnder (·≥·) atTop (factorialMean x k) := by
  obtain ⟨C,hC⟩ := bounded_moments hx k
  refine ⟨⟨C,?_⟩,⟨0,?_⟩⟩
  · change ∀ᶠ q : ℕ in atTop, factorialMean x k q≤C
    filter_upwards [eventually_ge_atTop 2] with q hq
    apply (hC q hq).trans'
    exact average_mono (fun a _ => by exact_mod_cast Nat.descFactorial_le_pow (exceed q a x) k)
  · change ∀ᶠ q : ℕ in atTop, 0≤factorialMean x k q
    apply Eventually.of_forall
    intro q
    unfold factorialMean average
    positivity

/-- Every single denominator contributes both ordered-tuples-in-one-end
families. No joint law of the two ends is used. -/
theorem factorial_lower {x : ℝ} (hx : 0<x) (k : ℕ) (hk : 1≤k) :
    2*(rate x/2)^k ≤ liminf (factorialMean x k) atTop := by
  obtain ⟨hu,hl⟩ := factorial_bounded hx k
  apply (le_liminf_iff hu.isCoboundedUnder_ge hl).mpr
  intro z hz
  have hc : Continuous (fun α : ℝ=>2*(α*rate x)^k) := by fun_prop
  have hh : z<2*((1/2)*rate x)^k := by simpa only [one_div_mul_eq_div] using hz
  have hnear := hc.continuousAt.tendsto.eventually_const_lt hh
  have hpos : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), 0<α := (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α<1/2 := self_mem_nhdsWithin
  obtain ⟨α,ha,hα,hzα⟩ := (hb.and (hpos.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
  have he := (end_factorial false hα ha hx k).add (end_factorial true hα ha hx k)
  have hz' : z<(α*rate x)^k+(α*rate x)^k := by simpa only [two_mul] using hzα
  filter_upwards [he.eventually_const_lt hz',eventually_gt_atTop 2] with q hq hq'
  apply hq.trans_le
  rw [←average_add]
  apply average_mono
  intro a hunit
  have hsplit := both_le hα ha x hq' hunit
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact_mod_cast (falling_add (endCount false α x q a) (endCount true α x q a) j).trans
    (falling_mono hsplit (j+1))

theorem second_same_end_lower {x : ℝ} (hx : 0<x) :
    (rate x)^2/2 ≤ liminf (factorialMean x 2) atTop := by
  convert factorial_lower hx 2 (by decide) using 1
  ring

end
end Dedekind.GeneralExceedance
