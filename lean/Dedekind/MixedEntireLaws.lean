import Dedekind.GeneralEntireLaws
import Dedekind.MixedEntireCount

/-! # Fixed-denominator laws when the power of seven accounts for log q asymptotically -/

open Filter Real
open scoped Topology

namespace Dedekind.MixedEntire
open FixedDenominator PricingMedian

/-- The exponent may skip values or repeat. The positive cofactor may grow
and may itself contain powers of seven. -/
theorem limit_laws_along {r e : ℕ→ℕ} (he : Tendsto e atTop atTop)
    (hr : ∀ᶠ j in atTop, 0<r j) (hsmall : Tendsto (fun j => log (r j:ℝ)/(e j:ℝ)) atTop (𝓝 0)) :
    LimitLawsAlong (fun j => r j*7^(e j)) :=
  GeneralEntire.limit_laws_of_branch_control _ (denom_tendsto_along he hr) (branch_control_along he hr hsmall)

theorem price_cdf_along {r e : ℕ→ℕ} (he : Tendsto e atTop atTop)
    (hr : ∀ᶠ j in atTop, 0<r j) (hsmall : Tendsto (fun j => log (r j:ℝ)/(e j:ℝ)) atTop (𝓝 0))
    {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun j => let q := r j*7^(e j)
      sampleMass (units q) (fun a => priceScale q d*(midpointPrice a q d-d/4)≤t)) atTop (𝓝 (cauchyCDF t)) :=
  FixedDenominator.price_cdf_along _ (denom_tendsto_along he hr) hd
    (limit_laws_along he hr hsmall).2.2.2.2 t

theorem price_median_along {r e : ℕ→ℕ} (he : Tendsto e atTop atTop)
    (hr : ∀ᶠ j in atTop, 0<r j) (hsmall : Tendsto (fun j => log (r j:ℝ)/(e j:ℝ)) atTop (𝓝 0))
    {d : ℝ} (hd : 0<d) (m : ℕ→ℝ)
    (hm : ∀ᶠ j in atTop, let q := r j*7^(e j)
      IsSampleMedian (units q) (fun a => |midpointPrice a q d-d/4|) (m j)) :
    Tendsto (fun j => let q := r j*7^(e j)
      m j/(d*log (q:ℝ)/(2*π*(q:ℝ)))) atTop (𝓝 1) := by
  apply midpoint_median_ratio_tendsto _ (denom_tendsto_along he hr) hd m hm
  exact fun _ ht => central_along (limit_laws_along he hr hsmall).2.2.2.2 ht

end Dedekind.MixedEntire
