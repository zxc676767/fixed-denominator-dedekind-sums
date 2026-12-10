import Mathlib

/-!
# Bilinear Fourier coefficients over a cyclic residue ring

The transform below uses counting measure and the positive sign convention.
The sixteenth-power formulation avoids fractional exponents in the statement.
-/

open scoped ComplexConjugate

namespace Dedekind.DenseRing

variable {k : ℕ} [NeZero k]

noncomputable def transform (χ : AddChar (ZMod k) ℂ) (g : ZMod k → ℂ) (x : ZMod k) : ℂ :=
  ∑ y : ZMod k, χ (x*y) * g y

private theorem character_pair (χ : AddChar (ZMod k) ℂ) (hχ : χ.IsPrimitive) (u v : ZMod k) :
    (∑ x : ZMod k, χ (x*u) * conj (χ (x*v))) = if u = v then (k : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div, ← mul_sub]
  rw [AddChar.sum_mulShift (u-v) hχ]
  by_cases hu : u = v <;> simp [sub_eq_zero, ZMod.card, hu]

theorem transform_gram (χ : AddChar (ZMod k) ℂ) (hχ : χ.IsPrimitive) (g h : ZMod k → ℂ) :
    (∑ x : ZMod k, transform χ g x * conj (transform χ h x)) =
      (k : ℂ) * ∑ y : ZMod k, g y * conj (h y) := by
  let term (x u v : ZMod k) := (χ (x*u) * conj (χ (x*v))) * (g u * conj (h v))
  have row (x : ZMod k) : transform χ g x * conj (transform χ h x) =
      ∑ u : ZMod k, ∑ v : ZMod k, term x u v := by
    unfold transform
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [term, map_mul]
    ring
  calc
    _ = ∑ x : ZMod k, ∑ u : ZMod k, ∑ v : ZMod k, term x u v := Finset.sum_congr rfl (fun x _ => row x)
    _ = ∑ u : ZMod k, ∑ x : ZMod k, ∑ v : ZMod k, term x u v := Finset.sum_comm
    _ = ∑ u : ZMod k, ∑ v : ZMod k, ∑ x : ZMod k, term x u v :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      simp only [term, ← Finset.sum_mul, character_pair χ hχ, ite_mul, zero_mul]
      simp [Finset.mul_sum]

/-- Unnormalized Plancherel, valid for every primitive additive character at
an arbitrary positive, possibly composite modulus. -/
theorem transform_energy (χ : AddChar (ZMod k) ℂ) (hχ : χ.IsPrimitive) (g : ZMod k → ℂ) :
    (∑ x : ZMod k, ‖transform χ g x‖^2) = (k : ℝ) * ∑ y : ZMod k, ‖g y‖^2 := by
  have e := transform_gram χ hχ g g
  simp only [Complex.mul_conj, ← Complex.sq_norm] at e
  exact_mod_cast e

noncomputable def bilinear (χ : AddChar (ZMod k) ℂ) (f g : ZMod k → ℝ) : ℂ :=
  ∑ x : ZMod k, (f x : ℂ) * transform χ (fun y => (g y : ℂ)) x

theorem bilinear_norm_sq_le (χ : AddChar (ZMod k) ℂ) (hχ : χ.IsPrimitive)
    (f g : ZMod k → ℝ) : ‖bilinear χ f g‖^2 ≤
      (k : ℝ) * (∑ x : ZMod k, (f x)^2) * ∑ y : ZMod k, (g y)^2 := by
  let t := transform χ (fun y => (g y : ℂ))
  have tri : ‖bilinear χ f g‖ ≤ ∑ x : ZMod k, |f x| * ‖t x‖ := by
    simpa [bilinear, t, norm_mul] using
      norm_sum_le (Finset.univ : Finset (ZMod k)) (fun x => (f x : ℂ) * t x)
  have energy : (∑ x : ZMod k, ‖t x‖^2) = (k : ℝ) * ∑ y : ZMod k, (g y)^2 := by
    simpa [t, Real.norm_eq_abs, sq_abs] using transform_energy χ hχ (fun y => (g y : ℂ))
  calc
    _ ≤ (∑ x : ZMod k, |f x| * ‖t x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) tri 2
    _ ≤ (∑ x : ZMod k, |f x|^2) * ∑ x : ZMod k, ‖t x‖^2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs, energy]; ring

theorem marginal_energy_fourth (f : ZMod k → ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ∑ x, f x = 1)
    (hm : ∀ x, (k : ℝ)^3 * (f x)^4 ≤ 1) : (k : ℝ)^3 * (∑ x, (f x)^2)^4 ≤ 1 := by
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod k)) f Finset.univ_nonempty
  have hsum : (∑ x : ZMod k, (f x)^2) ≤ f z := by
    calc
      _ ≤ ∑ x : ZMod k, f x * f z := Finset.sum_le_sum (fun x hx => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (hz x hx) (hf x))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  apply le_trans _ (hm z)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsum 4)
    (by positivity)

/-- Point masses at most `k^(-3/4)` give a sixteenth power Fourier coefficient
at most `k^(-4)`. Only the two marginal point bounds are hypotheses. -/
theorem bilinear_pow_sixteen_le (χ : AddChar (ZMod k) ℂ) (hχ : χ.IsPrimitive)
    (f g : ZMod k → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsf : ∑ x, f x = 1) (hsg : ∑ x, g x = 1)
    (hmf : ∀ x, (k : ℝ)^3 * (f x)^4 ≤ 1) (hmg : ∀ x, (k : ℝ)^3 * (g x)^4 ≤ 1) :
    (k : ℝ)^4 * ‖bilinear χ f g‖^16 ≤ 1 := by
  let a := ∑ x : ZMod k, (f x)^2
  let b := ∑ x : ZMod k, (g x)^2
  have ha : (k : ℝ)^3 * a^4 ≤ 1 := marginal_energy_fourth f hf hsf hmf
  have hb : (k : ℝ)^3 * b^4 ≤ 1 := marginal_energy_fourth g hg hsg hmg
  have h₁ : ((k : ℝ)^3*a^4)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) ha 2
  have h₂ : ((k : ℝ)^3*b^4)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) hb 2
  calc
    _ = (k : ℝ)^4 * (‖bilinear χ f g‖^2)^8 := by ring
    _ ≤ (k : ℝ)^4 * ((k : ℝ)*a*b)^8 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (bilinear_norm_sq_le χ hχ f g) 8) (by positivity)
    _ = ((k : ℝ)^3*a^4)^2 * ((k : ℝ)^3*b^4)^2 := by ring
    _ ≤ 1 := by simpa only [one_mul] using mul_le_mul h₁ h₂ (sq_nonneg _) zero_le_one

end Dedekind.DenseRing
