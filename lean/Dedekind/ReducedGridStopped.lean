import Dedekind.ReducedGridWordTransfer

/-! # Transfer at a denominator stopping rule -/

open Finset
open scoped BigOperators

namespace Dedekind
open Continuant

noncomputable def admissibleChildren (Q : ℕ) (w : List ℕ) : Finset (List ℕ) := by
  classical
  exact (admissibleWords Q).filter fun v => ∃ b : ℕ, v = w++[b]

noncomputable def stoppedWordSample (q Q : ℕ) (w : List ℕ) : Finset ℕ :=
  wordSample q w \ (admissibleChildren Q w).biUnion (wordSample q)

noncomputable def stoppedWordLength (Q : ℕ) (w : List ℕ) : ℝ :=
  wordLengthMass w - ∑ v ∈ admissibleChildren Q w, wordLengthMass v

theorem mem_admissibleWords_of_prefix {Q : ℕ} {w v : List ℕ} (hp : w <+: v)
    (had : v ∈ admissibleWords Q) : w ∈ admissibleWords Q := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨hpos, hQ⟩ := mem_admissibleWords.mp had
  have ht : 0 < K t := K_pos_of_digits t (fun k hk => hpos k (by simp [hk]))
  exact mem_admissibleWords.mpr ⟨fun k hk => hpos k (by simp [hk]),
    (Nat.le_mul_of_pos_right (K w) ht).trans ((product_le_append w t).trans hQ)⟩

theorem admissibleChildren_length (Q : ℕ) (w : List ℕ) :
    ∀ v ∈ admissibleChildren Q w, v.length=w.length+1 := by
  classical
  intro v hv
  obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hv).2
  simp

private theorem no_strict_extension {q Q a : ℕ} {w v : List ℕ} (ha : a ∈ stoppedWordSample q Q w)
    (hv : v ∈ admissibleWords Q) (hvpre : v <+: digits a q) (hpre : w <+: v) : w=v := by
  classical
  obtain ⟨t, rfl⟩ := hpre
  cases t with
  | nil => simp
  | cons b t =>
    have hp : w++[b] <+: w++b::t := ⟨t, by simp⟩
    have hac := mem_admissibleWords_of_prefix hp hv
    have hchild : w++[b] ∈ admissibleChildren Q w := Finset.mem_filter.mpr ⟨hac, b, rfl⟩
    obtain ⟨hwp, hn⟩ := Finset.mem_sdiff.mp ha
    exact False.elim (hn (Finset.mem_biUnion.mpr ⟨_, hchild,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwp).1, hp.trans hvpre⟩⟩))

theorem stoppedSamples_disjoint {q Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    (s : Set (List ℕ)).PairwiseDisjoint (stoppedWordSample q Q) := by
  intro w hw v hv hne
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hwp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
  have hvp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
  rcases List.prefix_or_prefix_of_prefix hwp hvp with he | he
  · exact hne (no_strict_extension ha (hs hv) hvp he)
  · exact hne (no_strict_extension hb (hs hw) hwp he).symm

theorem stoppedSample_mass_error {q Q : ℕ} (hq : 2 ≤ q) {w : List ℕ} (hw : w ∈ admissibleWords Q) :
    |((stoppedWordSample q Q w).card : ℝ)/(units q).card - stoppedWordLength Q w| ≤
      (1+((admissibleChildren Q w).card : ℝ))*(3*(4 : ℝ)^q.primeFactors.card/q) := by
  classical
  let ch := admissibleChildren Q w
  let A := wordSample q w
  let B := ch.biUnion (wordSample q)
  have hsub : B ⊆ A := by
    intro a ha
    obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨hau, hp⟩ := Finset.mem_filter.mp hav
    exact Finset.mem_filter.mpr ⟨hau, (List.prefix_append w [b]).trans hp⟩
  have hc : ((stoppedWordSample q Q w).card : ℝ) + B.card = A.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hmass : ((stoppedWordSample q Q w).card : ℝ)/(units q).card =
      (A.card : ℝ)/(units q).card - wordFamilyMass q ch := by
    change _ = (A.card : ℝ)/(units q).card - B.card/(units q).card
    rw [← sub_div, ← hc, add_sub_cancel_right]
  have hwE := wordSample_mass_error hq w (mem_admissibleWords.mp hw).1
  have hcE := fixedLength_wordFamily_error hq ch (admissibleChildren_length Q w)
    (fun v hv => (mem_admissibleWords.mp (Finset.mem_filter.mp hv).1).1)
  rw [hmass, stoppedWordLength]
  change |((A.card : ℝ)/(units q).card-wordFamilyMass q ch) -
    (wordLengthMass w-∑ v ∈ ch, wordLengthMass v)| ≤ _
  rw [show ((A.card : ℝ)/(units q).card-wordFamilyMass q ch) -
      (wordLengthMass w-∑ v ∈ ch, wordLengthMass v) =
      ((A.card : ℝ)/(units q).card-wordLengthMass w) -
      (wordFamilyMass q ch-∑ v ∈ ch, wordLengthMass v) by ring]
  exact (abs_sub ..).trans ((add_le_add hwE hcE).trans (by ring_nf; exact le_rfl))

/-- Every admissible nonempty child in the entire forest is charged only once. -/
theorem total_children_card_le (Q : ℕ) (s : Finset (List ℕ)) :
    ∑ w ∈ s, (admissibleChildren Q w).card ≤ (admissibleWords Q).card := by
  classical
  have hdis : (s : Set (List ℕ)).PairwiseDisjoint (admissibleChildren Q) := by
    intro w _ v _ hne
    apply Finset.disjoint_left.mpr
    intro z hzw hzv
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hzw).2
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hzv).2
    exact hne (by simpa using congrArg List.dropLast (hb.symm.trans hc))
  rw [← Finset.card_biUnion hdis]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨w, _, h⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_filter.mp h).1

/-- The absolute discrepancies of all the stopped cells can be added with the same bound. -/
theorem stoppedFamily_sum_abs_error {q Q : ℕ} (hq : 2 ≤ q) (s : Finset (List ℕ))
    (hs : s ⊆ admissibleWords Q) :
    (∑ w ∈ s, |((stoppedWordSample q Q w).card : ℝ)/(units q).card - stoppedWordLength Q w|) ≤
      (2*((3*Q+1 : ℕ) : ℝ)^2)*(3*(4 : ℝ)^q.primeFactors.card/q) := by
  let e := 3*(4 : ℝ)^q.primeFactors.card/q
  have hsc := (Finset.card_le_card hs).trans (admissibleWords_card_le Q)
  have hcc := (total_children_card_le Q s).trans (admissibleWords_card_le Q)
  have hrs : (s.card : ℝ) ≤ ((3*Q+1 : ℕ) : ℝ)^2 := by exact_mod_cast hsc
  have hrc : (∑ w ∈ s, ((admissibleChildren Q w).card : ℝ)) ≤ ((3*Q+1 : ℕ) : ℝ)^2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast hcc
  calc
    _ ≤ ∑ w ∈ s, (1+((admissibleChildren Q w).card : ℝ))*e :=
      Finset.sum_le_sum fun w hw => stoppedSample_mass_error hq (hs hw)
    _ = ((s.card : ℝ)+∑ w ∈ s, ((admissibleChildren Q w).card : ℝ))*e := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [e]; positivity)

/-- Any selected set of stopped words, without a common-length assumption. -/
theorem stoppedFamily_mass_error {q Q : ℕ} (hq : 2 ≤ q) (s : Finset (List ℕ))
    (hs : s ⊆ admissibleWords Q) :
    |((s.biUnion (stoppedWordSample q Q)).card : ℝ)/(units q).card -
      ∑ w ∈ s, stoppedWordLength Q w| ≤
      (2*((3*Q+1 : ℕ) : ℝ)^2)*(3*(4 : ℝ)^q.primeFactors.card/q) := by
  rw [Finset.card_biUnion (stoppedSamples_disjoint s hs), Nat.cast_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (stoppedFamily_sum_abs_error hq s hs)

/-- Every numerator has one longest prefix below the denominator cutoff. -/
theorem stoppedWords_cover_units (q Q : ℕ) (hQ : 1 ≤ Q) :
    (admissibleWords Q).biUnion (stoppedWordSample q Q) = units q := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨w, _, h⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  · intro ha
    let S := (admissibleWords Q).filter fun w => w <+: digits a q
    have hn : S.Nonempty := ⟨[], Finset.mem_filter.mpr
      ⟨mem_admissibleWords.mpr ⟨by simp, by simpa [K, word] using hQ⟩, List.nil_prefix⟩⟩
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S List.length hn
    obtain ⟨had, hp⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_biUnion.mpr
    refine ⟨w, had, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ha, hp⟩, ?_⟩⟩
    intro hmore
    obtain ⟨v, hv, ham⟩ := Finset.mem_biUnion.mp hmore
    have hin : v ∈ S := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp ham).2⟩
    have hlen := hmax v hin
    have he := admissibleChildren_length Q w v hv
    omega

end Dedekind
