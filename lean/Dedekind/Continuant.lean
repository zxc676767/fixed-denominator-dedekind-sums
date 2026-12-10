import Dedekind.Digits

/-! Continuant inequalities for cutting a canonical Euclidean word from both ends. -/

namespace Dedekind.Continuant

abbrev Mat := Matrix (Fin 2) (Fin 2) ℕ

def step (b : ℕ) : Mat := !![b, 1; 1, 0]

def word : List ℕ → Mat
  | [] => 1
  | b :: bs => step b * word bs

def K (bs : List ℕ) : ℕ := word bs 0 0

private theorem mul_entry (A B : Mat) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem word_append (xs ys : List ℕ) : word (xs ++ ys) = word xs * word ys := by
  induction xs with
  | nil => simp [word]
  | cons b xs ih => simp [word, ih, Matrix.mul_assoc]

theorem word_reverse (xs : List ℕ) : word xs.reverse = (word xs).transpose := by
  induction xs with
  | nil => simp [word]
  | cons b bs ih =>
    have hs : (step b).transpose = step b := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp [List.reverse_cons, word_append, word, ih, Matrix.transpose_mul, hs]

theorem reverse_K (xs : List ℕ) : K xs.reverse = K xs := by
  simp [K, word_reverse]

theorem product_le_append (xs ys : List ℕ) : K xs * K ys ≤ K (xs ++ ys) := by
  simp only [K, word_append, mul_entry]
  omega

/-- Remove two disjoint completed endpoint words. -/
theorem middle_product_le (front mid back : List ℕ) :
    K front * K mid * K back ≤ K (front ++ mid ++ back) := by
  exact (Nat.mul_le_mul_right _ (product_le_append front mid)).trans
    (product_le_append (front ++ mid) back)

/-- If two completed prefixes share the digit b, their denominators have product
at least the denominator of the entire word. -/
theorem shared_digit_bound (xs ys : List ℕ) {b : ℕ} (hb : 0 < b) :
    K (xs ++ b :: ys) ≤ K (xs ++ [b]) * K (b :: ys) := by
  simp only [K, word_append, word, Matrix.mul_one, mul_entry]
  change word xs 0 0 * (b * word ys 0 0 + 1 * word ys 1 0) +
    word xs 0 1 * (1 * word ys 0 0 + 0 * word ys 1 0) ≤
    (word xs 0 0 * b + word xs 0 1 * 1) * (b * word ys 0 0 + 1 * word ys 1 0)
  simp only [one_mul, zero_mul, add_zero, mul_one]
  have hleft : word xs 0 0 ≤ word xs 0 0 * b := Nat.le_mul_of_pos_right _ hb
  have hright : word ys 0 0 ≤ b * word ys 0 0 + word ys 1 0 := by
    have h := Nat.le_mul_of_pos_left (word ys 0 0) hb
    omega
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hleft) (Nat.mul_le_mul_left _ hright)

/-- The first column reads off the reduced denominator and numerator, even
when the inputs to Euclid had a common factor. -/
theorem digits_column (a N : ℕ) :
    K (digits a N) * a.gcd N = N ∧ word (digits a N) 1 0 * a.gcd N = a := by
  induction a using Nat.strong_induction_on generalizing N with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      simp [K, word]
    · have h := ih (N % a) (Nat.mod_lt _ (Nat.pos_of_ne_zero ha)) a
      rw [Nat.gcd_rec a N] at ⊢
      rw [digits_step ha]
      simp only [K, word, mul_entry]
      change ((N / a) * word (digits (N % a) a) 0 0 + 1 * word (digits (N % a) a) 1 0) *
          (N % a).gcd a = N ∧
          (1 * word (digits (N % a) a) 0 0 + 0 * word (digits (N % a) a) 1 0) *
          (N % a).gcd a = a
      change word (digits (N % a) a) 0 0 * (N % a).gcd a = a ∧ _ at h
      simp only [one_mul, zero_mul, add_zero, add_mul, Nat.mul_assoc, h.1, h.2]
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N a

theorem digits_denominator {a N : ℕ} (ha : a.Coprime N) : K (digits a N) = N := by
  simpa [Nat.Coprime.gcd_eq_one ha] using (digits_column a N).1

end Dedekind.Continuant
