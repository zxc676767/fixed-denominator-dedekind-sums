import Dedekind.MixedEntireLaws
import Lean.Util.CollectAxioms

/-! End-to-end positive checks on 7ⁿ and the larger family rⱼ·7^eⱼ,
including signed price distributions and absolute-error medians. -/

open Lean Elab Command

example : Dedekind.FixedDenominator.LimitLawsAlong (fun n : ℕ => 7^n) :=
  Dedekind.FixedDenominator.seven_power_limit_laws

example : Dedekind.FixedDenominator.LimitLawsAlong id ↔
    Dedekind.FixedDenominator.FixedDenominatorLimitLaws := Iff.rfl

open Filter in
example {r e : ℕ → ℕ} (he : Tendsto e atTop atTop) (hr : ∀ᶠ j in atTop, 0<r j)
    (hl : Tendsto (fun j => Real.log (r j:ℝ)/(e j:ℝ)) atTop (nhds 0)) :
    Dedekind.FixedDenominator.LimitLawsAlong (fun j => r j * 7^(e j)) :=
  Dedekind.MixedEntire.limit_laws_along he hr hl

run_cmd do
  for name in #[``Dedekind.FixedDenominator.seven_power_limit_laws, ``Dedekind.SevenCauchy.price_cdf,
      ``Dedekind.SevenCauchy.price_median, ``Dedekind.MixedEntire.limit_laws_along,
      ``Dedekind.MixedEntire.price_cdf_along, ``Dedekind.MixedEntire.price_median_along] do
    let dependencies ← collectAxioms name
    unless dependencies.all (fun n => #[``propext, ``Classical.choice, ``Quot.sound].contains n) do
      throwError "Unexpected kernel dependency for {name}: {dependencies}."
    logInfo m!"Verified {name}. Kernel axioms: {dependencies}."
