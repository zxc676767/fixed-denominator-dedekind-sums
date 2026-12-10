import Dedekind.ReversedUnitWord
import Dedekind.SevenStoppedCorrelationTransfer

/-! # Prefix maxima of the negative inverse and of the reversed Euclidean word -/

namespace Dedekind.ReversedMaximum

open ReversedUnitWord SevenStoppedCorrelation

/-- Maximum among the first `m` digits, with value zero for the empty prefix. -/
def height (w : List ℕ) (m : ℕ) : ℕ := digitMax (w.take m)

@[simp] private theorem height_zero (w : List ℕ) : height w 0 = 0 := rfl

@[simp] private theorem height_cons_succ (b : ℕ) (w : List ℕ) (m : ℕ) :
    height (b :: w) (m+1) = max b (height w m) := rfl

private theorem height_mono_succ (w : List ℕ) (m : ℕ) : height w m ≤ height w (m+1) := by
  induction w generalizing m with
  | nil => simp [height, digitMax]
  | cons b w ih =>
    cases m with
    | zero => simp
    | succ m => simpa only [height_cons_succ] using max_le_max_left b (ih m)

/-- Absorbing the trailing one into its predecessor can raise a prefix maximum by one. -/
private theorem merge_last_one (w : List ℕ) (b m : ℕ) :
    height (w ++ [b,1]) m ≤ height (w ++ [b+1]) m ∧
    height (w ++ [b+1]) m ≤ height (w ++ [b,1]) m + 1 := by
  induction w generalizing m with
  | nil =>
    cases m with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp [height, digitMax]
      | succ m => simp [height, digitMax]
  | cons c w ih =>
    cases m with
    | zero => simp
    | succ m =>
      obtain ⟨h₁, h₂⟩ := ih m
      simp only [List.cons_append, height_cons_succ]
      omega

theorem canonical_reverse_height (w : List ℕ) (m : ℕ) :
    height w.reverse m ≤ height (canonicalReverse w) m ∧
    height (canonicalReverse w) m ≤ height w.reverse m + 1 := by
  cases w with
  | nil => simp [canonicalReverse]
  | cons a w =>
    cases w with
    | nil => simp [canonicalReverse]
    | cons b t =>
      by_cases ha : a = 1
      · subst a
        simpa [canonicalReverse, List.reverse_cons, List.append_assoc] using
          merge_last_one t.reverse b m
      · simp [canonicalReverse, ha]

/-- Replacing an initial digit `b+1` by the pair `1,b` delays the remaining digits. -/
private theorem split_first (b : ℕ) (w : List ℕ) (m : ℕ) :
    height (1 :: b :: w) m ≤ height ((b+1) :: w) m ∧
    height ((b+1) :: w) m ≤ height (1 :: b :: w) (m+1) + 1 := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [height_cons_succ]
    constructor
    · cases m with
      | zero => simp
      | succ m =>
        simp only [height_cons_succ]
        have := height_mono_succ w m
        omega
    · omega

theorem reflect_upper {q y : ℕ} (hy : y < q) (hupper : q-y < y) :
    ∃ b w, digits y q = 1 :: b :: w ∧ digits (q-y) q = (b+1) :: w := by
  let d := q-y
  have hd : 0 < d := Nat.sub_pos_of_lt hy
  have hdy : d < y := hupper
  have hyp : 0 < y := hd.trans hdy
  have hq : q = d+y := by dsimp [d]; omega
  have hdiv : q / y = 1 := by rw [hq, Nat.add_div_right _ hyp, Nat.div_eq_of_lt hdy]
  have hmod : q % y = d := by rw [hq, Nat.add_mod_right, Nat.mod_eq_of_lt hdy]
  have hdiv' : q / d = y/d + 1 := by rw [hq, Nat.add_comm, Nat.add_div_right _ hd]
  have hmod' : q % d = y % d := by rw [hq, Nat.add_comm, Nat.add_mod_right]
  refine ⟨y/d, digits (y%d) d, ?_, ?_⟩
  · rw [digits_step hyp.ne', hdiv, hmod, digits_step hd.ne']
  · change digits d q = _
    rw [digits_step hd.ne', hdiv', hmod']

theorem folded_height {q y : ℕ} (hy : y < q) (m : ℕ) :
    height (digits y q) m ≤ height (digits (min y (q-y)) q) m ∧
    height (digits (min y (q-y)) q) m ≤ height (digits y q) (m+1) + 1 := by
  by_cases h : y ≤ q-y
  · rw [min_eq_left h]
    exact ⟨le_rfl, (height_mono_succ _ _).trans (Nat.le_add_right ..)⟩
  · have hupper : q-y < y := by omega
    obtain ⟨b, w, hraw, hfold⟩ := reflect_upper hy hupper
    rw [min_eq_right hupper.le, hraw, hfold]
    exact split_first b w m

/-- Both comparisons hold with a single unit of height error for every prefix length. -/
theorem compare_one {q a : ℕ} [NeZero q] (hq : 2 < q) (ha : a ∈ units q) (m : ℕ) :
    height (digits (inverseNumerator q a) q) m ≤ height (digits a q).reverse m + 1 ∧
    height (digits a q).reverse m ≤ height (digits (inverseNumerator q a) q) (m+1) + 1 := by
  let u := reducedUnitEquiv q ⟨a,ha⟩
  have hua : u.val.val = a := by
    change (a : ZMod q).val = a
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have hy : inverseNumerator q a = partner u := by
    calc
      _ = inverseNumerator q u.val.val := congrArg (inverseNumerator q) hua.symm
      _ = partner u := by simp [inverseNumerator, partner, ZMod.inv_coe_unit]
  have he := digits_folded_partner hq.le u
  rw [hua, ← hy] at he
  have hp := folded_height (q := q) (y := inverseNumerator q a) (ZMod.val_lt _) m
  rw [he] at hp
  obtain ⟨h₁, h₂⟩ := canonical_reverse_height (digits a q) m
  exact ⟨hp.1.trans h₂, h₁.trans hp.2⟩

theorem compare {q a : ℕ} [NeZero q] (hq : 2 < q) (ha : a ∈ units q) (m : ℕ) :
    height (digits (inverseNumerator q a) q) m ≤ height (digits a q).reverse m + 2 ∧
    height (digits a q).reverse m ≤ height (digits (inverseNumerator q a) q) (m+1) + 2 := by
  obtain ⟨h₁, h₂⟩ := compare_one hq ha m
  omega

end Dedekind.ReversedMaximum
