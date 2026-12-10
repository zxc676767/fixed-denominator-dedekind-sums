import Dedekind.SublogMaximum
import Lean.Util.CollectAxioms

/-! Acceptance check for the English paper. Run `lake env lean CheckPaper.lean`
from this directory after `lake build`. The five projections below check the
meaning of the combined theorem against the empirical definitions. -/

open Filter Real Lean
open scoped Topology

namespace Dedekind.Paper

open FixedDenominator PricingMedian

theorem marked : MarkedPoissonLaw := AllModulus.fixed_denominator_limit_laws.1
theorem counts : CountLaw := AllModulus.fixed_denominator_limit_laws.2.1
theorem factorial : FactorialMomentLaw := AllModulus.fixed_denominator_limit_laws.2.2.1
theorem maximum : MaximumLaw := AllModulus.fixed_denominator_limit_laws.2.2.2.1

theorem cauchy (t : ℝ) :
    Tendsto (fun q => sampleMass (units q) (fun a =>
      2 * π * sawSum a q / log (q : ℝ) ≤ t)) atTop (𝓝 (1 / 2 + arctan t / π)) :=
  AllModulus.dedekind_cdf t

theorem price (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Tendsto (fun n => sampleMass (units (Q n)) (fun a =>
      (2 * π * (Q n : ℝ) / (d * log (Q n : ℝ))) * (midpointPrice a (Q n) d - d / 4) ≤ t))
      atTop (𝓝 (1 / 2 + arctan t / π)) :=
  AllModulus.price_cdf_along hQ hd t

theorem median (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) {d : ℝ} (hd : 0 < d)
    (m : ℕ → ℝ) (hm : ∀ᶠ n in atTop, IsSampleMedian (units (Q n))
      (fun a => |midpointPrice a (Q n) d - d / 4|) (m n)) :
    Tendsto (fun n => m n / (d * log (Q n : ℝ) / (2 * π * (Q n : ℝ)))) atTop (𝓝 1) :=
  AllModulus.price_median_along hQ hd m hm

theorem sublog_rate :
    Tendsto (fun q : ℕ => (SublogMaximum.threshold q : ℝ) / log (q : ℝ)) atTop (𝓝 0) :=
  SublogMaximum.threshold_sublog

theorem sublog_count (q : ℕ) :
    (q.totient : ℝ) / (1 + log (q : ℝ)) ≤
      ((SublogMaximum.wholeNumerators q (SublogMaximum.threshold q)).card : ℝ) :=
  SublogMaximum.count_lower q

run_cmd do
  let declarations := #[``marked, ``counts, ``factorial, ``maximum, ``cauchy,
    ``Dedekind.midpoint_price_error, ``price, ``median, ``sublog_rate, ``sublog_count]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun n => !allowed.contains n
    unless extra.isEmpty do
      throwError "{decl} depends on unexpected axioms: {extra}"
    logInfo m!"{decl}: {axioms}"

end Dedekind.Paper
