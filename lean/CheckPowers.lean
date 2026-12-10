import Dedekind.PrimeTowerSpectrum
import Dedekind.SmoothPowerLaws
import Dedekind.SmoothLaws
import Lean.Util.CollectAxioms

/-! End-to-end checks on high prime powers, general smooth moduli and factorials. -/

open Filter Lean Elab Command
open scoped Topology

example {p n : ℕ→ℕ} (hp : ∀ i, (p i).Prime) (hn : Tendsto n atTop atTop) :
    Dedekind.FixedDenominator.LimitLawsAlong (fun i => p i^n i) :=
  Dedekind.PrimeTower.limit_laws_along hp hn

run_cmd do
  for name in #[``Dedekind.PrimeTower.limit_laws_along, ``Dedekind.PrimeTower.cofactor_laws_along,
      ``Dedekind.PrimeTower.price_cdf_along, ``Dedekind.PrimeTower.price_median_along,
      ``Dedekind.SmoothPowers.limit_laws_along, ``Dedekind.SmoothModulus.limit_laws_along,
      ``Dedekind.SmoothModulus.price_cdf_along, ``Dedekind.SmoothModulus.price_median_along,
      ``Dedekind.SmoothModulus.factorial_laws] do
    let deps ← collectAxioms name
    unless deps.all (fun n => #[``propext, ``Classical.choice, ``Quot.sound].contains n) do
      throwError "Unexpected kernel dependency for {name}: {deps}."
    logInfo m!"Verified {name}. Kernel axioms: {deps}."
