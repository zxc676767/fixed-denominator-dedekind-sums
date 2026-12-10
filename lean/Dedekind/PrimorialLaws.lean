import Dedekind.SmoothSquarefreeLaws
import Dedekind.PrimorialSmooth

/-! # Entire fixed-denominator distributions on every primorial -/

open Filter
namespace Dedekind.Primorial

theorem limit_laws : FixedDenominator.LimitLawsAlong primorial :=
  SmoothSquarefree.limit_laws_along tendsto_primorial (Eventually.of_forall squarefree)
    (fun _ h => prime_factors_subpower h)

end Dedekind.Primorial
