import Dedekind.ConductorSpectrum

/-! # Normal generation of the last congruence layer by one elementary shear -/

namespace Dedekind.Conductor

open Nonsplit

def lowerElement (q : ℕ) (t : ZMod q) : SL q := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
def weyl (q : ℕ) : SL q := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem upper_pow_param (q : ℕ) (t : ZMod q) (k : ℕ) :
    (upperElement q t) ^ k = upperElement q (t * k) := by
  induction k with
  | zero => simpa using (upper_pow_nat q 0)
  | succ k ih => rw [pow_succ, ih, upper_mul, Nat.cast_succ, mul_add, mul_one]

private theorem lower_conjugate (q : ℕ) (z : ZMod q) :
    lowerElement q z = weyl q * upperElement q (-z) * (weyl q)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerElement, weyl, upperElement, upper, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem lower_add (q : ℕ) (x y : ZMod q) : lowerElement q x * lowerElement q y = lowerElement q (x+y) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerElement, Matrix.mul_apply, Fin.sum_univ_two]

private theorem lower_zero (q : ℕ) : lowerElement q 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerElement]

variable {H : Type*} [Monoid H]

private theorem all_scaled_upper {q : ℕ} [NeZero q] (ρ : SL q →* H) (t : ZMod q)
    (hr : ρ (upperElement q t) = 1) (x : ZMod q) : ρ (upperElement q (t*x)) = 1 := by
  rw [← ZMod.natCast_zmod_val x, ← upper_pow_param, map_pow, hr, one_pow]

private theorem lower_of_upper {q : ℕ} (ρ : SL q →* H) (x : ZMod q)
    (hx : ρ (upperElement q (-x)) = 1) : ρ (lowerElement q x) = 1 := by
  rw [lower_conjugate, map_mul, map_mul, hx, mul_one, ← map_mul, mul_inv_cancel, map_one]

private theorem all_scaled_lower {q : ℕ} [NeZero q] (ρ : SL q →* H) (t : ZMod q)
    (hr : ρ (upperElement q t) = 1) (x : ZMod q) : ρ (lowerElement q (t*x)) = 1 := by
  apply lower_of_upper
  simpa using all_scaled_upper ρ t hr (-x)

theorem gauss_matrix {p : ℕ} [Fact p.Prime] (a b c d : ZMod p)
    (hc : c ≠ 0) (hd : a*d-b*c = 1) :
    (upperElement p ((a-1)/c) * lowerElement p c * upperElement p ((d-1)/c)).val = !![a,b;c,d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperElement, upper, lowerElement, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc] <;> first | ring1 | linear_combination hd

/-- At the prime level, killing the generator of the upper elementary group
kills every element. The two cases are the ordinary two-by-two elimination. -/
theorem prime_trivial_of_upper {p : ℕ} [Fact p.Prime] (ρ : SL p →* H)
    (hr : ρ (upperElement p 1) = 1) (g : SL p) : ρ g = 1 := by
  have hu (t : ZMod p) : ρ (upperElement p t) = 1 := by simpa using all_scaled_upper ρ 1 hr t
  have hl (t : ZMod p) : ρ (lowerElement p t) = 1 := lower_of_upper ρ t (hu _)
  have gauss (z : SL p) (hc : z.val 1 0 ≠ 0) : ρ z = 1 := by
    let a := z.val 0 0
    let b := z.val 0 1
    let c := z.val 1 0
    let d := z.val 1 1
    have hdet : a*d - b*c = 1 := by simpa only [Matrix.det_fin_two] using z.prop
    have hmat : z = upperElement p ((a-1)/c) * lowerElement p c * upperElement p ((d-1)/c) := by
      apply Subtype.ext
      rw [gauss_matrix a b c d hc hdet]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hmat, map_mul, map_mul, hu, hu, hl, one_mul, one_mul]
  by_cases hc : g.val 1 0 = 0
  · have hdet := g.prop
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have h00 : g.val 0 0 ≠ 0 := by intro hz; rw [hz, zero_mul] at hdet; exact zero_ne_one hdet
    have h10 : (lowerElement p 1 * g).val 1 0 ≠ 0 := by
      simpa [lowerElement, Matrix.mul_apply, Fin.sum_univ_two, hc] using h00
    simpa [hl] using gauss _ h10
  · exact gauss g hc

private theorem seed_word_matrix {q : ℕ} (t a b c : ZMod q) (ht : t ^ 2 = 0) :
    (lowerElement q 1 * upperElement q (t*(-a)) * lowerElement q (-1) *
      upperElement q (t*(b+a)) * lowerElement q (t*(c-a))).val = !![1+t*a, t*b; t*c, 1-t*a] := by
  have h3 : t ^ 3 = 0 := by rw [pow_succ, ht, zero_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerElement, upperElement, upper, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [ht, h3]

private theorem kill_square_zero_layer {q : ℕ} [NeZero q] (ρ : SL q →* H) (t : ZMod q)
    (ht : t^2 = 0) (hr : ρ (upperElement q t) = 1) (g : SL q)
    (hentries : ∀ i j : Fin 2, ∃ w : ZMod q, (g.val - 1) i j = t*w) : ρ g = 1 := by
  obtain ⟨a, ha⟩ := hentries 0 0
  obtain ⟨b, hb⟩ := hentries 0 1
  obtain ⟨c, hc⟩ := hentries 1 0
  obtain ⟨d, hd⟩ := hentries 1 1
  have h00 : g.val 0 0 = 1+t*a := by change g.val 0 0 - 1 = _ at ha; linear_combination ha
  have h01 : g.val 0 1 = t*b := by simpa using hb
  have h10 : g.val 1 0 = t*c := by simpa using hc
  have h11' : g.val 1 1 = 1+t*d := by change g.val 1 1 - 1 = _ at hd; linear_combination hd
  have hdet := g.prop
  rw [Matrix.det_fin_two, h00, h01, h10, h11'] at hdet
  have h11 : g.val 1 1 = 1-t*a := by rw [h11']; linear_combination hdet - (a*d-b*c)*ht
  have hword : g = lowerElement q 1 * upperElement q (t*(-a)) * lowerElement q (-1) *
      upperElement q (t*(b+a)) * lowerElement q (t*(c-a)) := by
    apply Subtype.ext
    rw [seed_word_matrix t a b c ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  rw [hword, map_mul, map_mul, map_mul, map_mul, all_scaled_upper ρ t hr,
    all_scaled_upper ρ t hr, all_scaled_lower ρ t hr, mul_one, mul_one, mul_one, ← map_mul,
    lower_add, add_neg_cancel, lower_zero, map_one]

def lastScalar (p n : ℕ) : ZMod (p ^ (n+1)) →+* ZMod (p ^ n) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))

/-- The actual last reduction in the tower, including reduction to modulus one. -/
def lastReduction (p n : ℕ) : SL (p ^ (n+1)) →* SL (p ^ n) :=
  Matrix.SpecialLinearGroup.map (lastScalar p n)

private theorem last_scalar_kernel {p n : ℕ} [Fact p.Prime] (x : ZMod (p ^ (n+1)))
    (hx : lastScalar p n x = 0) : ∃ y : ZMod (p ^ (n+1)), x = (p ^ n : ℕ)*y := by
  have h := map_natCast (lastScalar p n) x.val
  rw [ZMod.natCast_zmod_val] at h
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (h.symm.trans hx)
  exact ⟨k, by calc
    x = (x.val : ZMod (p^(n+1))) := (ZMod.natCast_zmod_val _).symm
    _ = _ := by rw [hk, Nat.cast_mul]⟩

/-- A representation, or any monoid-valued homomorphism, cannot detect an
element in the last kernel without detecting this one elementary matrix. -/
theorem upper_detects_last {p : ℕ} [Fact p.Prime] (n : ℕ)
    (ρ : SL (p ^ (n+1)) →* H) (h : ∃ g, lastReduction p n g = 1 ∧ ρ g ≠ 1) :
    ρ (upperElement (p ^ (n+1)) (p ^ n : ℕ)) ≠ 1 := by
  intro hr
  obtain ⟨g,hg,hρ⟩ := h
  apply hρ
  cases n with
  | zero =>
    have hbase (M : ℕ) (hM : M = p) (τ : SL M →* H) (z : SL M)
        (hz : τ (upperElement M 1) = 1) : τ z = 1 := by
      subst M
      exact prime_trivial_of_upper τ hz z
    exact hbase _ (by simp) ρ g (by simpa only [pow_zero, Nat.cast_one] using hr)
  | succ k =>
    let n := k+1
    let t : ZMod (p ^ (n+1)) := (p ^ n : ℕ)
    have ht : t ^ 2 = 0 := by
      change ((p ^ n : ℕ) : ZMod (p ^ (n+1))) ^ 2 = 0
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
      exact pow_dvd_pow p (by dsimp [n]; omega)
    apply kill_square_zero_layer ρ t ht hr g
    have hm : (lastScalar p n).mapMatrix g.val = 1 := congrArg Subtype.val hg
    have hm' : (lastScalar p n).mapMatrix (g.val-1) = 0 := by rw [map_sub, hm, map_one, sub_self]
    intro i j
    exact last_scalar_kernel _ (congrArg (fun A : Mat (ZMod (p^n)) => A i j) hm')

end Dedekind.Conductor
