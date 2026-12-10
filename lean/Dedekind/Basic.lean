import Mathlib

/-! Finite-sample objects from the fixed-denominator Dedekind moment manuscript. -/

open scoped BigOperators

namespace Dedekind

/-- Reduced residue classes represented in the interval `[0, N)`. -/
def units (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun a => a.Coprime N)

/-- Uniform average over the reduced numerator classes. -/
noncomputable def average (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ a ∈ units N, f a) / ((units N).card : ℝ)

/-- The unscaled Dedekind sum for a reduced numerator, written using residues. -/
noncomputable def sawSum (a N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 N, ((j : ℝ) / (N : ℝ) - 1 / 2) *
    (((a * j % N : ℕ) : ℝ) / (N : ℝ) - 1 / 2)

noncomputable def normalizedSum (a N : ℕ) : ℝ := 12 * sawSum a N

/-- Discounted rank-one midpoint cubature rule for the product payoff. -/
noncomputable def midpointPrice (a N : ℕ) (d : ℝ) : ℝ :=
  d / (N : ℝ) * ∑ j ∈ Finset.range N, (((j : ℝ) + 1 / 2) / (N : ℝ)) *
    ((((a * j % N : ℕ) : ℝ) + 1 / 2) / (N : ℝ))

end Dedekind
