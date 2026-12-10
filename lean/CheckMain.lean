import Dedekind
import Lean.Util.CollectAxioms

/-!
# End-to-end acceptance check

Run `lake env lean CheckMain.lean` after `lake build`. This command
checks for a proof of the whole manuscript statement, independently of
the theorem's name. Conditional implications and the definition of the
proposition have different types. A failed check produces a nonzero exit.
-/

open Lean Elab Command Meta

private def closedWitness (target : Expr) : MetaM (Option Name) := do
  for (name, info) in (← getEnv).constants do
    if !(`Dedekind).isPrefixOf name || info.type.isForall || !info.levelParams.isEmpty then
      continue
    unless ← isDefEq info.type target do continue
    let dependencies ← collectAxioms name
    if dependencies.all (fun n => #[``propext, ``Classical.choice, ``Quot.sound].contains n) then
      return some name
  return none

run_cmd do
  let central ← getConstInfo ``Dedekind.FixedDenominator.signed_cdf_at_zero
  unless (← liftTermElabM (closedWitness central.type)).isSome do
    throwError "The proved central CDF did not pass the witness check."
  let target := mkConst ``Dedekind.FixedDenominator.FixedDenominatorLimitLaws
  let some witness ← liftTermElabM (closedWitness target)
    | throwError "No unconditional proof of FixedDenominatorLimitLaws in the imported Dedekind project."
  let dependencies ← collectAxioms witness
  logInfo m!"Complete fixed-denominator theorem: {witness}. Kernel axioms: {dependencies}."
