import Dedekind.ReducedGridRayGeometry

/-! # A quadratic catalogue of all bounded-denominator Euclidean words -/

open Finset

namespace Dedekind
open Continuant

/-- Appending the digit two makes every positive word canonical. -/
def wordCode (w : List ℕ) : ℕ × ℕ :=
  (word (w++[2]) 1 0, K (w++[2]))

private theorem code_cons (b : ℕ) (w : List ℕ) :
    wordCode (b::w) = ((wordCode w).2, b*(wordCode w).2+(wordCode w).1) := by
  simp only [wordCode, List.cons_append, K, word, Matrix.mul_apply, Fin.sum_univ_two]
  change (1 * _ + 0 * _, b * _ + 1 * _) = _
  simp

theorem wordCode_decodes (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    0 < (wordCode w).1 ∧ (wordCode w).1 < (wordCode w).2 ∧
      digits (wordCode w).1 (wordCode w).2 = w++[2] := by
  induction w with
  | nil =>
    have he : wordCode [] = (1,2) := by decide
    rw [he]
    norm_num [digits_step (a := 1) (by omega)]
  | cons b w ih =>
    let a := (wordCode w).1
    let q := (wordCode w).2
    have hb := hw b (by simp)
    obtain ⟨ha, haq, he⟩ := ih (fun k hk => hw k (by simp [hk]))
    have hq : 0 < q := ha.trans haq
    have hdiv : (b*q+a)/q = b := by
      rw [Nat.add_comm, Nat.mul_comm b q, Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt haq, Nat.zero_add]
    have hmod : (b*q+a)%q = a := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haq]
    rw [code_cons]
    change 0 < q ∧ q < b*q+a ∧ digits q (b*q+a) = b::(w++[2])
    refine ⟨hq, ?_, ?_⟩
    · have h1 : q ≤ b*q := Nat.le_mul_of_pos_left _ hb
      omega
    · rw [digits_step hq.ne', hdiv, hmod]
      exact congrArg (List.cons b) he

/-- The catalogue is built from integer pairs in a square, and contains
exactly the positive words whose continuant is at most Q. -/
noncomputable def admissibleWords (Q : ℕ) : Finset (List ℕ) := by
  classical
  exact (((range (3*Q+1)) ×ˢ (range (3*Q+1))).image
    (fun p : ℕ × ℕ => (digits p.1 p.2).dropLast)).filter
    (fun w => (∀ b ∈ w, 0 < b) ∧ K w ≤ Q)

theorem mem_admissibleWords {w : List ℕ} {Q : ℕ} :
    w ∈ admissibleWords Q ↔ (∀ b ∈ w, 0 < b) ∧ K w ≤ Q := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨hw, hQ⟩
    obtain ⟨_, hlt, he⟩ := wordCode_decodes w hw
    have hden : (wordCode w).2 ≤ 3*Q := by
      apply (K_append_digit_le w 2 hw).trans
      exact Nat.mul_le_mul_left 3 hQ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨wordCode w,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      ?_⟩, hw, hQ⟩
    rw [he]
    simp

theorem admissibleWords_card_le (Q : ℕ) : (admissibleWords Q).card ≤ (3*Q+1)^2 := by
  classical
  unfold admissibleWords
  apply (Finset.card_filter_le ..).trans
  exact (Finset.card_image_le).trans (by simp [pow_two])

end Dedekind
