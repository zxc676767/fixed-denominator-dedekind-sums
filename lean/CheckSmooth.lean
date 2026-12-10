import Dedekind.PrimorialLaws
import Lean.Util.CollectAxioms

/-! Positive checks for full laws on smooth squarefree denominators. -/

open Filter Lean Elab Command

example : Dedekind.FixedDenominator.LimitLawsAlong primorial := Dedekind.Primorial.limit_laws

example {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    (hs : ∀ᶠ n in atTop, Squarefree (Q n))
    (hp : ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∀ p∈(Q n).primeFactors, (p:ℝ)≤(Q n:ℝ)^δ) :
    Dedekind.FixedDenominator.LimitLawsAlong Q :=
  Dedekind.SmoothSquarefree.limit_laws_along hQ hs hp

run_cmd do
  for name in #[``Dedekind.Primorial.limit_laws, ``Dedekind.SmoothSquarefree.limit_laws_along,
      ``Dedekind.SmoothSquarefree.price_cdf_along, ``Dedekind.SmoothSquarefree.price_median_along] do
    let deps ← collectAxioms name
    unless deps.all (fun n => #[``propext, ``Classical.choice, ``Quot.sound].contains n) do
      throwError "Unexpected kernel dependency for {name}: {deps}."
    logInfo m!"Verified {name}. Kernel axioms: {deps}."
