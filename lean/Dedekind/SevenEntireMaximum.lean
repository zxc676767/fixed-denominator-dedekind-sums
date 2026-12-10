import Dedekind.LevyTime
import Dedekind.StoppedMaximumFixed
import Dedekind.SevenEntireLimit

/-! # The maximum of the full Euclidean expansion on a fixed-power denominator -/

open Finset Filter
open scoped Topology Classical

namespace Dedekind.SevenEntire

noncomputable section

/-- The empirical distribution function of the largest Euclidean quotient,
normalized by the natural logarithm of the denominator. -/
def empiricalCDF (q : ℕ) (x : ℝ) : ℝ :=
  (((units q).filter (fun a => (digitMax (digits a q):ℝ)/Real.log q ≤ x)).card:ℝ) / q.totient

private theorem empirical_eq {q : ℕ} (hq : 1<q) (x : ℝ) : empiricalCDF q x = whole q (x*Real.log q) := by
  have hl : 0<Real.log q := Real.log_pos (by exact_mod_cast hq)
  unfold empiricalCDF whole PricingMedian.sampleMass
  rw [units_card_eq_totient]
  congr 2
  exact congrArg Finset.card (Finset.filter_congr (fun _ _ => div_le_iff₀ hl))

theorem empirical_nonpositive {q : ℕ} (hq : 1<q) {x : ℝ} (hx : x≤0) : empiricalCDF q x = 0 := by
  rw [empirical_eq hq]
  have hh : (units q).filter (fun a => (digitMax (digits a q):ℝ) ≤ x*Real.log q) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha,hmax⟩ := mem_filter.mp ha
    obtain ⟨har,hac⟩ := mem_filter.mp ha
    have haq := mem_range.mp har
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hac
      omega
    have hp : 0<digitMax (digits a q) := by
      rw [digits,dif_neg ha0,digitMax]
      exact (Nat.div_pos haq.le (Nat.pos_of_ne_zero ha0)).trans_le (le_max_left ..)
    have hh := mul_nonpos_of_nonpos_of_nonneg hx (Real.log_pos (by exact_mod_cast hq : (1:ℝ)<q)).le
    exact (Nat.cast_pos.mpr hp).not_ge (hmax.trans hh)
  simp [whole,PricingMedian.sampleMass,hh]

/-- For every positive threshold, take the complete expansion of every reduced
numerator at the individual denominator `7^n` and then let `n` tend to infinity. -/
theorem entire_maximum_cdf {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => empiricalCDF (7^n) x) atTop (𝓝 (Real.exp (-(12/(Real.pi^2*x))))) := by
  have hlevy : StoppedMaximum.Concentrates := by
    intro ε hε η hη
    exact Levy.continuant_concentration hε hη
  have h := whole_limit_of_models hlevy StoppedMaximum.full_fixed_law StoppedMaximum.half_fixed_law hx
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply h.congr'
  filter_upwards [hq.eventually_ge_atTop 2] with n hn
  simpa only [scaledWhole,StoppedMaximum.logQ,Nat.cast_pow,Nat.cast_ofNat] using
    (empirical_eq (show 1<7^n by omega) x).symm

/-- The full empirical distribution converges at every real argument. -/
theorem entire_maximum_cdf_all (x : ℝ) :
    Tendsto (fun n : ℕ => empiricalCDF (7^n) x) atTop
      (𝓝 (if 0<x then Real.exp (-(12/(Real.pi^2*x))) else 0)) := by
  by_cases hx : 0<x
  · rw [if_pos hx]
    exact entire_maximum_cdf hx
  · rw [if_neg hx]
    have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [hq.eventually_ge_atTop 2] with n hn
    exact (empirical_nonpositive (show 1<7^n by omega) (le_of_not_gt hx)).symm

end
end Dedekind.SevenEntire
