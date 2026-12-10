import Dedekind.SevenParityBranch
import Dedekind.SevenEntireCountGeometry
import Dedekind.LevyParityMark
import Dedekind.Moment

/-! # The parity of the right-hand digit marks in a reduced rational expansion -/

open Finset
open scoped Classical
namespace Dedekind.SevenParity
open SevenOppositeMoments (stopped)
open ParityPGF (test test_append test_reverse test_range)
noncomputable section

private theorem inactive (m : List ℕ) (f g : ℕ → ℝ) (hm : ∀ b∈m,f b=1 ∧ g b=1) :
    test m f g=1 := by
  induction m generalizing f g with
  | nil => rfl
  | cons b s ih =>
    rw [test,(hm b (by simp)).1,one_mul]
    exact ih g f (fun b hb => (hm b (by simp [hb])).symm)

/-- Reversal switches the terminal marks exactly when the entire word has
even length. The number of invisible middle digits may have either parity. -/
theorem test_split (l m r : List ℕ) (f g : ℕ → ℝ) (hm : ∀ b∈m,f b=1 ∧ g b=1) :
    test (l++m++r.reverse) f g =
      test l f g * (if Even (l++m++r.reverse).length then test r g f else test r f g) := by
  have h1 := inactive m f g hm
  have h2 := inactive m g f (fun b hb => (hm b hb).symm)
  simp only [test_append,test_reverse,List.length_append,List.length_reverse,h1,h2,ite_self,mul_one]
  split_ifs <;> first | rfl | (exfalso; simp only [Nat.even_iff] at *; omega)

def entireTest (q : ℕ) (f g : ℕ → ℝ) := average q fun a => test (digits a q) f g

def oppositeTest (q Q : ℕ) (f g : ℕ → ℝ) :=
  branchMean q Q false (fun w => test w f g) (fun w => test w g f) +
    branchMean q Q true (fun w => test w f g) (fun w => test w f g)

private theorem branch_pair (q Q : ℕ) (f g : ℕ → ℝ) : oppositeTest q Q f g =
    average q fun a => let d := digits a q
      test (stopped Q d) f g * (if Even d.length then test (stopped Q d.reverse) g f else test (stopped Q d.reverse) f g) := by
  unfold oppositeTest branchMean
  rw [←Dedekind.average_add]
  congr 1
  funext a
  by_cases h : Even (digits a q).length
  · have hn := Nat.not_odd_iff_even.mpr h
    simp [selects,h,hn]
  · have ho := Nat.not_even_iff_odd.mp h
    simp [selects,h,ho]

private theorem average_exception {q : ℕ} (O : Finset ℕ) (hO : O⊆units q) (F G : ℕ → ℝ)
    (hF : ∀ a∈units q,F a∈Set.Icc 0 1) (hG : ∀ a∈units q,G a∈Set.Icc 0 1)
    (he : ∀ a∈units q,a∉O → F a=G a) :
    |average q F-average q G|≤(O.card:ℝ)/(units q).card := by
  have hp (a : ℕ) (ha : a∈units q) : |F a-G a|≤(if a∈O then (1:ℝ) else 0) := by
    by_cases h : a∈O
    · rw [if_pos h]
      exact abs_le.mpr ⟨by linarith [(hF a ha).1,(hG a ha).2],by linarith [(hF a ha).2,(hG a ha).1]⟩
    · simp [h,he a ha h]
  unfold average
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (units q).card),←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hp).trans ?_)
  rw [←Finset.sum_filter]
  have he : (units q).filter (·∈O)=O := by ext a; exact mem_filter.trans ⟨And.right,fun h => ⟨hO h,h⟩⟩
  simp [he]

/-- Both digit tests may vary with the digit and with the denominator. On
each appropriate branch the two stopped ends account for all active marks. -/
theorem omission {q Q B T : ℕ} (hq : 2≤q) (hQ : 1≤Q) (hlarge : Q*Q<q) (hTB : T≤B)
    (f g : ℕ → ℝ) (hf : ∀ b, f b∈Gauss.unitInterval) (hg : ∀ b, g b∈Gauss.unitInterval)
    (hoff : ∀ b<B,f b=1 ∧ g b=1) :
    |entireTest q f g-oppositeTest q Q f g| ≤ ((omittedTail q Q T).card:ℝ)/(units q).card := by
  rw [entireTest,branch_pair]
  apply average_exception _ (filter_subset ..)
  · exact fun a _ => test_range (digits a q) hf hg
  · intro a _
    simp only
    have hl := test_range (stopped Q (digits a q)) hf hg
    have hr : (if Even (digits a q).length then test (stopped Q (digits a q).reverse) g f
        else test (stopped Q (digits a q).reverse) f g)∈Gauss.unitInterval := by
      split
      · exact test_range _ hg hf
      · exact test_range _ hf hg
    exact ⟨mul_nonneg hl.1 hr.1,(mul_le_of_le_one_right hl.1 hr.2).trans hl.2⟩
  · intro a ha ho
    let d := digits a q
    let l := stopped Q d
    let r := stopped Q d.reverse
    obtain ⟨m,hm,hs⟩ := SevenEntire.clean_middle hq ha hQ hlarge hTB ho
    change d=l++m++r.reverse at hm
    change test d f g = test l f g * (if Even d.length then test r g f else test r f g)
    conv_lhs => rw [hm]
    rw [test_split l m r f g (fun b hb => hoff b (hs b hb))]
    rw [←hm]

end
end Dedekind.SevenParity
