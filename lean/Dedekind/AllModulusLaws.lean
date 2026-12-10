import Dedekind.PrimeFieldCover
import Dedekind.GeneralBlockSpectrum
import Dedekind.FullModulusTransfer
import Dedekind.PriceCauchy

/-! # Fixed-denominator distributions on all integers and their pricing consequences -/

open Filter Real
open scoped Topology
namespace Dedekind.AllModulus
open FixedDenominator PricingMedian

theorem dimension_decay : FullModulus.DimensionDecayAlong id :=
  GeneralCRT.dimension_of_field PrimeWalk.field_input

/-- No hypothesis on the factorization of the denominator. -/
theorem fixed_denominator_limit_laws : FixedDenominatorLimitLaws :=
  limitLawsAlong_id.mp (FullModulus.laws_of_dimension tendsto_id dimension_decay)

theorem limit_laws_along {Q : ℕ→ℕ} (hQ : Tendsto Q atTop atTop) : LimitLawsAlong Q := by
  apply FullModulus.laws_of_dimension hQ
  intro κ hκ θ hθ
  obtain ⟨ε,hε,he⟩ := dimension_decay κ hκ θ hθ
  exact ⟨ε,hε,hQ.eventually he⟩

theorem dedekind_cdf (t : ℝ) :
    Tendsto (fun q => sampleMass (units q) (fun a => 2*π*sawSum a q/log (q:ℝ)≤t))
      atTop (𝓝 (1/2+arctan t/π)) :=
  fixed_denominator_limit_laws.2.2.2.2 t

theorem price_cdf_along {Q : ℕ→ℕ} (hQ : Tendsto Q atTop atTop) {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun n => sampleMass (units (Q n)) (fun a =>
      priceScale (Q n) d*(midpointPrice a (Q n) d-d/4)≤t)) atTop (𝓝 (cauchyCDF t)) :=
  FixedDenominator.price_cdf_along Q hQ hd (limit_laws_along hQ).2.2.2.2 t

theorem price_median_along {Q : ℕ→ℕ} (hQ : Tendsto Q atTop atTop) {d : ℝ} (hd : 0<d) (m : ℕ→ℝ)
    (hm : ∀ᶠ n in atTop, IsSampleMedian (units (Q n))
      (fun a => |midpointPrice a (Q n) d-d/4|) (m n)) :
    Tendsto (fun n => m n/(d*log (Q n:ℝ)/(2*π*(Q n:ℝ)))) atTop (𝓝 1) :=
  price_median_of_signed fixed_denominator_limit_laws.2.2.2.2 Q hQ hd m hm

end Dedekind.AllModulus
