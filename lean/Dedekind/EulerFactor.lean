import Mathlib

/-! The local factor in (16)–(17). The variable `x` represents `p ^ (-z)`. -/

open scoped BigOperators
open Finset

namespace Dedekind

/-- Local factor before cancellation, allowing any nonzero real base. -/
noncomputable def localFactor (p : ℝ) (e : ℕ) (x : ℝ) : ℝ :=
  (1 - x)^2 * (∑ i ∈ range e, (p * x^2)^i) +
    (1 - p⁻¹) * (p * x^2)^e

private theorem finite_geom (r : ℝ) (e : ℕ) :
    (1 - r) * (∑ i ∈ range e, r^i) = 1 - r^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem localFactor_eq_square (p : ℝ) (hp : p ≠ 0) (e : ℕ) (x : ℝ) :
    localFactor p e x = 1 - p⁻¹ +
      ((1 - p*x)^2 / p) * (∑ i ∈ range e, (p*x^2)^i) := by
  have h : (1-x)^2 = (1-p⁻¹) * (1-p*x^2) + (1-p*x)^2 / p := by
    field_simp
    ring
  unfold localFactor
  rw [h, add_mul, mul_assoc, finite_geom]
  ring

theorem localFactor_at_inv (p : ℝ) (hp : p ≠ 0) (e : ℕ) :
    localFactor p e p⁻¹ = 1 - p⁻¹ := by
  rw [localFactor_eq_square p hp]
  simp [hp]

/-- The derivative of the original local factor in its local variable vanishes. -/
theorem localFactor_hasDerivAt_inv (p : ℝ) (hp : p ≠ 0) (e : ℕ) :
    HasDerivAt (localFactor p e) 0 p⁻¹ := by
  have H : localFactor p e = fun x : ℝ => 1 - p⁻¹ +
      ((1-p*x)^2 / p) * (∑ i ∈ range e, (p*x^2)^i) :=
    funext (localFactor_eq_square p hp e)
  rw [H]
  have hlin : HasDerivAt (fun x : ℝ => 1 - p*x) (-p) p⁻¹ := by
    convert (hasDerivAt_const p⁻¹ (1 : ℝ)).sub ((hasDerivAt_id p⁻¹).const_mul p) using 1
    simp
  have hsq : HasDerivAt (fun x : ℝ => (1-p*x)^2 / p) 0 p⁻¹ := by
    simpa [hp] using (hlin.pow 2).div_const p
  let g : ℝ → ℝ := fun x => ∑ i ∈ range e, (p*x^2)^i
  have hg : Differentiable ℝ g := by dsimp [g]; fun_prop
  have hprod := hsq.mul (hg p⁻¹).hasDerivAt
  apply HasDerivAt.const_add
  exact hprod.congr_deriv (by simp [hp])

/-- Formula (17) after the substitution from the Dirichlet series,
including the vanishing derivative in the manuscript's variable `z`. -/
theorem localFactor_dirichlet_at_one (p : ℝ) (hp : 0 < p) (e : ℕ) :
    localFactor p e (p ^ (-(1 : ℝ))) = 1 - p⁻¹ ∧
    HasDerivAt (fun z : ℝ => localFactor p e (p ^ (-z))) 0 1 := by
  have hone : p ^ (-(1 : ℝ)) = p⁻¹ := by rw [Real.rpow_neg hp.le, Real.rpow_one]
  refine ⟨hone ▸ localFactor_at_inv p hp.ne' e, ?_⟩
  have hpne : p ≠ 0 := hp.ne'
  have hg : DifferentiableAt ℝ (fun z : ℝ => p ^ (-z)) 1 := by fun_prop (disch := assumption)
  have hf : HasDerivAt (localFactor p e) 0 (p ^ (-(1 : ℝ))) := hone ▸ localFactor_hasDerivAt_inv p hp.ne' e
  simpa [Function.comp_def] using hf.comp 1 hg.hasDerivAt

end Dedekind
