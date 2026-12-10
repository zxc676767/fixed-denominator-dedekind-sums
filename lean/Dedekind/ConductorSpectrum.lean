import Dedekind.Nonsplit

/-! # Primitive upper-shear eigenvalues and conjugacy orbits -/

open Polynomial
open scoped Polynomial

namespace Dedekind.Conductor

open Nonsplit

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A finite-order operator whose order does not drop one prime-power level
has an actual eigenvalue of full order. -/
theorem exists_primitive_eigenvalue {p : ℕ} [Fact p.Prime] (n : ℕ) (A : Module.End ℂ V)
    (hbig : A ^ (p ^ (n + 1)) = 1) (hsmall : A ^ (p ^ n) ≠ 1) :
    ∃ z : ℂ, A.HasEigenvalue z ∧ orderOf z = p ^ (n + 1) := by
  classical
  let P : ℂ[X] := X ^ (p ^ (n + 1)) - 1
  let Q : ℂ[X] := X ^ (p ^ n) - 1
  let m := minpoly ℂ A
  have hm : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : m ∣ P := minpoly.dvd_iff.mpr (by simp [P, hbig])
  have hQ : ¬m ∣ Q := fun h => hsmall (by simpa [Q, sub_eq_zero] using minpoly.dvd_iff.mp h)
  have hsep : P.Separable := Polynomial.X_pow_sub_one_separable_iff.mpr
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne'))
  have hQ0 : Q ≠ 0 := by simpa [Q] using (X_pow_sub_C_ne_zero (pow_pos hp n) (1 : ℂ))
  have hroots : ¬m.roots ⊆ Q.roots := fun h => hQ <|
    (IsAlgClosed.splits m).dvd_of_roots_le_roots hm <|
      (Multiset.le_iff_subset (Polynomial.nodup_roots (hsep.of_dvd hP))).mpr h
  obtain ⟨z, hzm, hzQ⟩ : ∃ z, z ∈ m.roots ∧ z ∉ Q.roots := by
    by_contra! h
    exact hroots fun z hz => h z hz
  have hroot := (Polynomial.mem_roots hm).mp hzm
  have heig : A.HasEigenvalue z := Module.End.hasEigenvalue_of_isRoot hroot
  have hsmall' : z ^ (p ^ n) ≠ 1 := by
    intro hz
    exact hzQ ((Polynomial.mem_roots hQ0).mpr (by simp [Q, Polynomial.IsRoot.def, hz]))
  have hlarge' : z ^ (p ^ (n + 1)) = 1 := by
    have hr := (Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hroot).trans hP))
    simpa [P, Polynomial.IsRoot.def, sub_eq_zero] using hr
  exact ⟨z, heig, orderOf_eq_prime_pow hsmall' hlarge'⟩

theorem upper_mul (q : ℕ) (x y : ZMod q) : upperElement q x * upperElement q y = upperElement q (x+y) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperElement, upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upper_pow_nat (q k : ℕ) : (upperElement q 1)^k = upperElement q (k : ZMod q) := by
  induction k with
  | zero => apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [upperElement, upper]
  | succ k ih => rw [pow_succ, ih, upper_mul, Nat.cast_succ]

def diagonal {q : ℕ} (u : (ZMod q)ˣ) : SL q :=
  ⟨!![↑(u⁻¹), 0; 0, ↑u], by simp [Matrix.det_fin_two]⟩

private theorem upper_diagonal {q : ℕ} (u : (ZMod q)ˣ) :
    upperElement q 1 * diagonal u = diagonal u * upperElement q ((u : ZMod q)^2) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperElement, upper, diagonal, Matrix.mul_apply,
    Fin.sum_univ_two, pow_two, ← mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem diagonal_eigenvector {q : ℕ} [NeZero q] (ρ : Representation ℂ (SL q) V)
    {z : ℂ} {v : V} (hv : Module.End.HasEigenvector (ρ (upperElement q 1)) z v) (u : (ZMod q)ˣ) :
    Module.End.HasEigenvector (ρ (upperElement q 1)) (z ^ ((u : ZMod q)^2).val) (ρ (diagonal u) v) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    have hpow : (upperElement q 1) ^ ((u : ZMod q)^2).val = upperElement q ((u : ZMod q)^2) := by
      rw [upper_pow_nat, ZMod.natCast_zmod_val]
    calc
      _ = ρ (upperElement q 1 * diagonal u) v := by rw [map_mul]; rfl
      _ = ρ (diagonal u) (((ρ (upperElement q 1)) ^ ((u : ZMod q)^2).val) v) := by
        rw [upper_diagonal, ← hpow, map_mul, map_pow]; rfl
      _ = _ := by rw [hv.pow_apply, LinearMap.map_smul]
  · intro hzero
    apply hv.2
    calc
      v = ρ ((diagonal u)⁻¹ * diagonal u) v := by simp
      _ = 0 := by rw [map_mul, Module.End.mul_apply, hzero, map_zero]

noncomputable def squareWeight {q : ℕ} (z : ℂ) (u : (ZMod q)ˣ) (i : Fin (orderOf (u ^ 2))) : ℂ :=
  z ^ (((u ^ i.val : (ZMod q)ˣ) : ZMod q) ^ 2).val

theorem squareWeight_injective {q : ℕ} [NeZero q] (z : ℂ) (ho : orderOf z = q) (u : (ZMod q)ˣ) :
    Function.Injective (squareWeight z u) := by
  intro i j hij
  have hvlt (a : ZMod q) : a.val ∈ Set.Iio (orderOf z) := by rw [ho]; exact ZMod.val_lt _
  have hval := pow_injOn_Iio_orderOf (x := z) (hvlt _) (hvlt _) hij
  have hxy := ZMod.val_injective q hval
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := u ^ 2) i.isLt j.isLt
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm] using hxy

/-- One cyclic orbit of squared units already forces as many independent
vectors as the order of the square. -/
theorem square_order_le_finrank {q : ℕ} [NeZero q] (ρ : Representation ℂ (SL q) V)
    {z : ℂ} (hz : Module.End.HasEigenvalue (ρ (upperElement q 1)) z) (ho : orderOf z = q) (u : (ZMod q)ˣ) :
    orderOf (u ^ 2) ≤ Module.finrank ℂ V := by
  classical
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hlin := Module.End.eigenvectors_linearIndependent' (ρ (upperElement q 1))
    (squareWeight z u) (squareWeight_injective z ho u)
    (fun i => ρ (diagonal (u ^ i.val)) v) (fun i => diagonal_eigenvector ρ hv (u ^ i.val))
  simpa using hlin.fintype_card_le_finrank

private theorem order_le_twice_square {G : Type*} [Group G] (u : G) : orderOf u ≤ 2 * orderOf (u^2) := by
  rw [orderOf_pow' _ (by decide : 2 ≠ 0)]
  have h := Nat.mul_le_mul_left (orderOf u / (orderOf u).gcd 2)
    (Nat.gcd_le_right (orderOf u) (by decide : 0 < 2))
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at h
  omega

/-- At every prime power, a single diagonal square has an orbit of size
at least one eighth of the modulus, including the noncyclic two-adic case. -/
theorem exists_long_square {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∃ u : (ZMod (p ^ (n + 1)))ˣ, p ^ (n + 1) ≤ 8 * orderOf (u ^ 2) := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst p
    cases n with
    | zero => exact ⟨1, by simp⟩
    | succ k =>
      have ho := ZMod.orderOf_five k
      have hf : IsOfFinOrder (5 : ZMod (2 ^ (k + 2))) := orderOf_pos_iff.mp (by rw [ho]; positivity)
      let u := hf.isUnit.unit
      have hu : orderOf u = 2 ^ k := by
        rw [← orderOf_injective _ Units.coeHom_injective u, Units.coeHom_apply]
        exact (congrArg orderOf hf.isUnit.unit_spec).trans ho
      refine ⟨u, ?_⟩
      have h := order_le_twice_square u
      rw [hu] at h
      calc
        2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; omega
        _ ≤ _ := by omega
  · obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_of_prime_pow p hp hp2 (n+1))
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp] at hu
    refine ⟨u, ?_⟩
    have h := order_le_twice_square u
    have hh := Nat.mul_le_mul_left (p ^ n) (show p ≤ 2 * (p - 1) by have := hp.two_le; omega)
    calc
      p ^ (n + 1) = p ^ n * p := pow_succ ..
      _ ≤ _ := by nlinarith

theorem dimension_of_upper_detects {p : ℕ} [Fact p.Prime] (n : ℕ)
    (ρ : Representation ℂ (SL (p ^ (n + 1))) V)
    (h : ρ (upperElement (p ^ (n + 1)) (p ^ n : ℕ)) ≠ 1) :
    p ^ (n + 1) ≤ 8 * Module.finrank ℂ V := by
  let A := ρ (upperElement (p ^ (n + 1)) 1)
  have hbig : A ^ (p ^ (n+1)) = 1 := by dsimp [A]; rw [← map_pow, upperElement_pow_self, map_one]
  have hsmall : A ^ (p ^ n) ≠ 1 := by dsimp [A]; rwa [← map_pow, upper_pow_nat]
  obtain ⟨z, hz, ho⟩ := exists_primitive_eigenvalue n A hbig hsmall
  obtain ⟨u, hu⟩ := exists_long_square (p := p) n
  exact hu.trans (Nat.mul_le_mul_left 8 (square_order_le_finrank ρ hz ho u))

end Dedekind.Conductor
