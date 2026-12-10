import Dedekind.FullModulusTransfer
import Dedekind.SquarefreeBlockSpectrum

/-! # Full laws when the denominator is squarefree with subpower prime factors -/

open Filter Real
open scoped Topology
namespace Dedekind.SmoothSquarefree
open FixedDenominator PricingMedian

/-- Every prime factor becomes smaller than each fixed positive power of the modulus. -/
def Smooth (Q : ℕ→ℕ) : Prop :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∀ p∈(Q n).primeFactors, (p:ℝ)≤(Q n:ℝ)^δ

theorem dimension_decay {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop)
    (hs : ∀ᶠ n in atTop, Squarefree (Q n)) (hp : Smooth Q) : FullModulus.DimensionDecayAlong Q := by
  intro κ hκ θ hθ
  obtain ⟨ε,hε,he⟩ := BlockGrowth.eventual_dimension_short.{0} κ θ hκ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht.eventually he,hs,hp (κ/4) (by positivity)] with n hn hsq hsm
  intro _
  exact hn hsq hsm

theorem limit_laws_along {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop)
    (hs : ∀ᶠ n in atTop, Squarefree (Q n)) (hp : Smooth Q) : LimitLawsAlong Q :=
  FullModulus.laws_of_dimension ht (dimension_decay ht hs hp)

theorem price_cdf_along {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop)
    (hs : ∀ᶠ n in atTop, Squarefree (Q n)) (hp : Smooth Q) {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun n => sampleMass (units (Q n)) (fun a =>
      priceScale (Q n) d*(midpointPrice a (Q n) d-d/4)≤t)) atTop (𝓝 (cauchyCDF t)) :=
  FixedDenominator.price_cdf_along Q ht hd (limit_laws_along ht hs hp).2.2.2.2 t

theorem price_median_along {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop)
    (hs : ∀ᶠ n in atTop, Squarefree (Q n)) (hp : Smooth Q) {d : ℝ} (hd : 0<d) (m : ℕ→ℝ)
    (hm : ∀ᶠ n in atTop, IsSampleMedian (units (Q n))
      (fun a => |midpointPrice a (Q n) d-d/4|) (m n)) :
    Tendsto (fun n => m n/(d*log (Q n:ℝ)/(2*π*(Q n:ℝ)))) atTop (𝓝 1) := by
  apply midpoint_median_ratio_tendsto Q ht hd m hm
  exact fun _ hu => central_along (limit_laws_along ht hs hp).2.2.2.2 hu

end Dedekind.SmoothSquarefree
