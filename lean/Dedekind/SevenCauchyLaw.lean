import Dedekind.SevenParityStair
import Dedekind.SevenCauchyReduction
import Dedekind.PriceCauchy

/-! # Signed Dedekind sums and price errors at the fixed denominators 7ⁿ -/

open Filter Real
open scoped Topology

namespace Dedekind.SevenCauchy
open CauchyStair FixedDenominator PricingMedian

/-- The characteristic functions on each bounded stair partition of the
actual Euclidean digits converge to their symmetric Poisson exponent. -/
theorem seven_steps : StepLaw :=
  fun j t => SevenParity.stair_phase_limit (low_pos j) (mesh_pos j) (bins j) t

/-- For every real threshold, the distribution of 2πs(a,7ⁿ)/log(7ⁿ)
on the reduced numerators converges to the standard Cauchy CDF. -/
theorem signed_cdf (t : ℝ) :
    Tendsto (fun n : ℕ => sampleMass (units (7^n)) (fun a => scaledSum (7^n) a ≤ t))
      atTop (𝓝 (cauchyCDF t)) :=
  cdf_of_steps seven_steps t

private theorem denominators_tendsto : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop :=
  Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)

/-- The signed error of the actual discounted midpoint rule has the same
full distribution when divided by d log(q)/(2πq). -/
theorem price_cdf {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Tendsto (fun n : ℕ => sampleMass (units (7^n)) (fun a =>
      priceScale (7^n) d * (midpointPrice a (7^n) d - d/4) ≤ t)) atTop (𝓝 (cauchyCDF t)) :=
  price_cdf_along _ denominators_tendsto hd signed_cdf t

/-- Every choice of finite-sample median for the absolute price error has
the indicated asymptotic. Ties in the finite sample are permitted. -/
theorem price_median {d : ℝ} (hd : 0 < d) (m : ℕ → ℝ)
    (hm : ∀ᶠ n : ℕ in atTop, IsSampleMedian (units (7^n))
      (fun a => |midpointPrice a (7^n) d - d/4|) (m n)) :
    Tendsto (fun n : ℕ => m n/(d*log ((7^n:ℕ):ℝ)/(2*π*((7^n:ℕ):ℝ)))) atTop (𝓝 1) := by
  apply midpoint_median_ratio_tendsto _ denominators_tendsto hd m hm
  exact fun _ ht => central_along signed_cdf ht

end Dedekind.SevenCauchy
