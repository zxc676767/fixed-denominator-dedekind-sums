import Dedekind.Continuant
import Dedekind.ReducedGridRay

/-! # The modular ray of an omitted Euclidean digit -/

namespace Dedekind
open Continuant

private theorem entry_mul (A B : Mat) (i j : Fin 2) :
    (A*B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem K_cons (b : ℕ) (ys : List ℕ) :
    K (b::ys) = b*K ys + word ys 1 0 := by
  simp only [K, word, entry_mul]
  change b * _ + 1 * _ = _
  simp

private theorem second_cons (b : ℕ) (ys : List ℕ) :
    word (b::ys) 1 0 = K ys := by
  simp only [K, word, entry_mul]
  change 1 * _ + 0 * _ = _
  simp

theorem K_pos_of_digits (xs : List ℕ) (hx : ∀ b ∈ xs, 0 < b) : 0 < K xs := by
  induction xs with
  | nil => simp [K, word]
  | cons b ys ih =>
    rw [K_cons]
    have h := Nat.mul_pos (hx b (by simp)) (ih (fun k hk => hx k (by simp [hk])))
    omega

private theorem K_append_digit (xs : List ℕ) (b : ℕ) :
    K (xs++[b]) = K xs*b + word xs 0 1 := by
  simp only [K, word_append, word, Matrix.mul_one, entry_mul]
  change word xs 0 0*b + word xs 0 1*1 = word xs 0 0*b + word xs 0 1
  simp

private theorem prev_le_K (xs : List ℕ) (hx : ∀ b ∈ xs, 0 < b) :
    word xs 0 1 ≤ K xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [word, K]
  | append_singleton ys b _ =>
    have hb : 0 < b := hx b (by simp)
    rw [K_append_digit, word_append]
    simp only [word, Matrix.mul_one, entry_mul]
    change _ * 1 + _ * 0 ≤ _
    simp only [mul_one, mul_zero, add_zero]
    exact (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_add_right _ _)

private theorem det_word_sign (xs : List ℕ) :
    let A := word xs
    (A 0 0 : ℤ)*A 1 1 - (A 0 1 : ℤ)*A 1 0 = 1 ∨
      (A 0 0 : ℤ)*A 1 1 - (A 0 1 : ℤ)*A 1 0 = -1 := by
  induction xs with
  | nil => simp [word]
  | cons b xs ih =>
    let A := word xs
    have h : ((word (b::xs) 0 0 : ℕ) : ℤ)*word (b::xs) 1 1 -
        (word (b::xs) 0 1 : ℤ)*word (b::xs) 1 0 =
        -((A 0 0 : ℤ)*A 1 1 - (A 0 1 : ℤ)*A 1 0) := by
      simp only [word, entry_mul]
      change ((b*A 0 0+1*A 1 0 : ℕ) : ℤ)*(1*A 0 1+0*A 1 1 : ℕ) -
        ((b*A 0 1+1*A 1 1 : ℕ) : ℤ)*(1*A 0 0+0*A 1 0 : ℕ) = _
      push_cast
      ring
    dsimp only
    rw [h]
    rcases ih with he | he
    · right; exact congrArg Neg.neg he
    · left; simpa using congrArg Neg.neg he

theorem K_append_digit_le (xs : List ℕ) (b : ℕ) (hx : ∀ k ∈ xs, 0 < k) :
    K (xs++[b]) ≤ (b+1)*K xs := by
  rw [K_append_digit]
  calc
    _ ≤ K xs*b + K xs := Nat.add_le_add_left (prev_le_K xs hx) _
    _ = _ := by ring

/-- A digit yields a signed congruence with the prefix and suffix denominators. -/
theorem digit_signed_ray {a q b : ℕ} (ha : a.Coprime q) (xs ys : List ℕ)
    (hword : digits a q = xs++b::ys) :
    (a*K xs ≡ K ys [MOD q]) ∨ (a*K xs+K ys ≡ 0 [MOD q]) := by
  let A := word xs
  let L := K (b::ys)
  let w := K ys
  have hq : K (xs++b::ys) = q := hword ▸ digits_denominator ha
  have han : word (xs++b::ys) 1 0 = a := by
    have h := (digits_column a q).2
    simpa [ha.gcd_eq_one, hword] using h
  have hn : q = A 0 0 * L + A 0 1 * w := by
    simpa only [K, word_append, entry_mul, second_cons] using hq.symm
  have hnum : a = A 1 0 * L + A 1 1 * w := by
    simpa only [word_append, entry_mul, second_cons] using han.symm
  have he : (a : ℤ)*A 0 0 - (q : ℤ)*A 1 0 =
      ((A 0 0 : ℤ)*A 1 1 - (A 0 1 : ℤ)*A 1 0)*w := by
    have hn' : (q : ℤ) = (A 0 0 : ℤ)*L + (A 0 1 : ℤ)*w := by exact_mod_cast hn
    have hnum' : (a : ℤ) = (A 1 0 : ℤ)*L + (A 1 1 : ℤ)*w := by exact_mod_cast hnum
    rw [hn', hnum']
    ring
  rcases det_word_sign xs with hs | hs
  · left
    change (A 0 0 : ℤ)*A 1 1 - (A 0 1 : ℤ)*A 1 0 = 1 at hs
    rw [hs, one_mul] at he
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-(A 1 0 : ℤ), ?_⟩
    change (w : ℤ) - ((a*(A 0 0) : ℕ) : ℤ) = _
    push_cast
    linarith
  · right
    change (A 0 0 : ℤ)*A 1 1 - (A 0 1 : ℤ)*A 1 0 = -1 at hs
    rw [hs, neg_one_mul] at he
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-(A 1 0 : ℤ), ?_⟩
    change ((0 : ℕ) : ℤ) - ((a*(A 0 0)+w : ℕ) : ℤ) = _
    push_cast
    linarith

/-- If the prefix and reversed suffix ending at this digit both exceed Q,
the modular ray lies in the central denominator range and its ordinate is small. -/
theorem omittedDigit_ray {a q b B Q : ℕ} (ha : 0 < a) (haq : a < q) (hc : a.Coprime q)
    (xs ys : List ℕ) (hword : digits a q = xs++b::ys) (hB : B ≤ b) (hb : b < 2*B)
    (hleft : Q < K (xs++[b])) (hright : Q < K (b::ys)) :
    0 < K xs ∧ 0 < K ys ∧ Q < (2*B+1)*K xs ∧ K xs*Q < q ∧ B*K xs*K ys ≤ q ∧
      ((a*K xs ≡ K ys [MOD q]) ∨ (a*K xs+K ys ≡ 0 [MOD q])) := by
  have hdig := (digits_canonical ha haq).1
  rw [hword] at hdig
  have hxs : ∀ k ∈ xs, 0 < k := fun k hk => hdig k (by simp [hk])
  have hys : ∀ k ∈ ys, 0 < k := fun k hk => hdig k (by simp [hk])
  have hu := K_pos_of_digits xs hxs
  have hw := K_pos_of_digits ys hys
  have htot : K (xs++b::ys) = q := hword ▸ digits_denominator hc
  have hprod := product_le_append xs (b::ys)
  rw [htot] at hprod
  refine ⟨hu, hw, ?_, (Nat.mul_lt_mul_of_pos_left hright hu).trans_le hprod, ?_,
    digit_signed_ray hc xs ys hword⟩
  · apply hleft.trans_le
    exact (K_append_digit_le xs b hxs).trans (Nat.mul_le_mul_right _ (by omega))
  · apply le_trans _ hprod
    rw [K_cons]
    calc
      _ = K xs * (B*K ys) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hB).trans (Nat.le_add_right _ _))

end Dedekind
