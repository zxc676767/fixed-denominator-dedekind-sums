import Dedekind.FixedDenominatorLaws

/-! # Distribution of the midpoint price error along a fixed-denominator family -/

open Filter Real
open scoped Topology Classical

namespace Dedekind.FixedDenominator
open PricingMedian

/-- The scaled signed price error has the same Cauchy law as the Dedekind sum
on every denominator family for which the arithmetic law holds. -/
theorem price_cdf_along (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) {d : ℝ} (hd : 0 < d)
    (h : ∀ t : ℝ, Tendsto (fun n => sampleMass (units (Q n)) (fun a => scaledSum (Q n) a ≤ t))
      atTop (𝓝 (cauchyCDF t))) (t : ℝ) :
    Tendsto (fun n => sampleMass (units (Q n)) (fun a =>
      priceScale (Q n) d * (midpointPrice a (Q n) d - d/4) ≤ t)) atTop (𝓝 (cauchyCDF t)) := by
  let r := fun n => (π/2)/log (Q n:ℝ)
  have hr : Tendsto r atTop (𝓝 0) :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hQ)).const_div_atTop _
  apply signed_along_of_uniform h hr _ t
  filter_upwards [hQ.eventually_ge_atTop 2] with n hn a ha
  let q := Q n
  have hq : (1:ℝ) < q := by exact_mod_cast (show 1 < Q n by omega)
  have hL : 0 < log (q:ℝ) := Real.log_pos hq
  have hc : a.Coprime q := (Finset.mem_filter.mp ha).2
  have hp : priceScale q d * (midpointPrice a q d - d/4) - scaledSum q a =
      ((π/2)/log (q:ℝ))*(((q:ℝ)-1)/q) := by
    rw [midpoint_price_error hn hc]
    unfold priceScale scaledSum
    field_simp [hd.ne', (zero_lt_one.trans hq).ne', hL.ne']
    ring
  change |scaledSum q a - priceScale q d * (midpointPrice a q d - d/4)| ≤ (π/2)/log (q:ℝ)
  have hb : 0 ≤ ((q:ℝ)-1)/q := div_nonneg (sub_nonneg.mpr hq.le) (zero_lt_one.trans hq).le
  rw [abs_sub_comm,hp,abs_of_nonneg (mul_nonneg (by positivity) hb)]
  apply mul_le_of_le_one_right (by positivity)
  exact (div_le_one (zero_lt_one.trans hq)).mpr (by linarith)

end Dedekind.FixedDenominator
