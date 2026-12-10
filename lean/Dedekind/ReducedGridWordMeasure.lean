import Dedekind.ReducedGridStopped

/-! # Lebesgue measure of the real sets associated to denominator stopping -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Dedekind

/-- A common half-open convention for every inverse-branch interval. -/
noncomputable def realWordCell (w : List ℕ) : Set ℝ :=
  Set.Ioc (wordEndpoints w).1 (wordEndpoints w).2

theorem realWordCell_volume (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    volume.real (realWordCell w) = wordLengthMass w :=
  Real.volume_real_Ioc_of_le (wordEndpoints_bounds w hw).2.1.le

private theorem wordInverse_append (w t : List ℕ) (x : ℝ) :
    wordInverse (w++t) x = wordInverse w (wordInverse t x) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, wordInverse, ih]

theorem realWordCell_subset_of_prefix {w v : List ℕ} (hp : w <+: v)
    (hv : ∀ b ∈ v, 0 < b) : realWordCell v ⊆ realWordCell w := by
  obtain ⟨t, rfl⟩ := hp
  have hw : ∀ k ∈ w, 0 < k := fun k hk => hv k (by simp [hk])
  have ht : ∀ k ∈ t, 0 < k := fun k hk => hv k (by simp [hk])
  have hclos : Set.Icc (wordEndpoints (w++t)).1 (wordEndpoints (w++t)).2 ⊆
      Set.Icc (wordEndpoints w).1 (wordEndpoints w).2 := by
    rw [← wordInverse_image (w++t) hv, ← wordInverse_image w hw]
    rintro _ ⟨x, hx, rfl⟩
    have him : wordInverse t x ∈ Set.Icc (wordEndpoints t).1 (wordEndpoints t).2 := by
      rw [← wordInverse_image t ht]; exact ⟨x, hx, rfl⟩
    obtain ⟨hl, _, hr⟩ := wordEndpoints_bounds t ht
    exact ⟨wordInverse t x, ⟨hl.trans him.1, him.2.trans hr⟩, (wordInverse_append w t x).symm⟩
  have hh := (wordEndpoints_bounds (w++t) hv).2.1.le
  exact Set.Ioc_subset_Ioc (hclos (Set.left_mem_Icc.mpr hh)).1
    (hclos (Set.right_mem_Icc.mpr hh)).2

/-- Incomparable words have disjoint half-open cells. An interior overlap
would contain an actual reduced rational having both prefixes. -/
theorem realWordCell_disjoint_of_incomparable {w v : List ℕ}
    (hw : ∀ b ∈ w, 0 < b) (hv : ∀ b ∈ v, 0 < b) (h₁ : ¬w <+: v) (h₂ : ¬v <+: w) :
    Disjoint (realWordCell w) (realWordCell v) := by
  apply Set.disjoint_left.mpr
  intro x hxw hxv
  let l := max (wordEndpoints w).1 (wordEndpoints v).1
  let r := min (wordEndpoints w).2 (wordEndpoints v).2
  let m := (l+r)/2
  have hlx : l < x := max_lt hxw.1 hxv.1
  have hxr : x ≤ r := le_min hxw.2 hxv.2
  have hlm : l < m := by dsimp [m]; linarith
  have hmr : m < r := by dsimp [m]; linarith
  have hl : 0 ≤ l := (wordEndpoints_bounds w hw).1.trans (le_max_left ..)
  have hr : r ≤ 1 := (min_le_left ..).trans (wordEndpoints_bounds w hw).2.2
  have hp := (gridIntervalMass_tendsto hl hlm.le (hmr.le.trans hr)).eventually_const_lt
    (show 0 < m-l by linarith)
  obtain ⟨q, hq, he⟩ := ((eventually_ge_atTop 1).and hp).exists
  have hne : (gridInterval q l m).Nonempty := by
    rw [← Finset.card_pos]
    by_contra! hh
    rw [Nat.le_zero.mp hh, Nat.cast_zero, zero_div] at he
    exact (lt_irrefl _ he)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨hau, hal, ham⟩ := Finset.mem_filter.mp ha
  have haq := (Finset.mem_range.mp (Finset.mem_filter.mp hau).1).le
  have hpp (t : List ℕ) (ht : ∀ b ∈ t, 0 < b) (htl : (wordEndpoints t).1 ≤ l)
      (htr : r ≤ (wordEndpoints t).2) : t <+: digits a q :=
    (word_prefix_sandwich t ht hq haq).1 ⟨htl.trans_lt hal, (ham.trans_lt hmr).trans_le htr⟩
  exact (List.prefix_or_prefix_of_prefix (hpp w hw (le_max_left ..) (min_le_left ..))
    (hpp v hv (le_max_right ..) (min_le_right ..))).elim h₁ h₂

theorem realWordCells_fixed_disjoint {n : ℕ} (s : Finset (List ℕ))
    (hn : ∀ w ∈ s, w.length=n) (hw : ∀ w ∈ s, ∀ b ∈ w, 0 < b) :
    (s : Set (List ℕ)).PairwiseDisjoint realWordCell := by
  intro w hws v hvs hne
  have he : w.length=v.length := (hn w hws).trans (hn v hvs).symm
  exact realWordCell_disjoint_of_incomparable (hw w hws) (hw v hvs)
    (fun h => hne (h.eq_of_length he)) (fun h => hne (h.eq_of_length he.symm).symm)

theorem realWordFamily_volume {n : ℕ} (s : Finset (List ℕ))
    (hn : ∀ w ∈ s, w.length=n) (hw : ∀ w ∈ s, ∀ b ∈ w, 0 < b) :
    volume.real (⋃ w ∈ s, realWordCell w) = ∑ w ∈ s, wordLengthMass w := by
  rw [measureReal_biUnion_finset (realWordCells_fixed_disjoint s hn hw)
    (fun _ _ => measurableSet_Ioc) (fun _ _ => by simp [realWordCell, Real.volume_Ioc])]
  exact Finset.sum_congr rfl fun w he => realWordCell_volume w (hw w he)

noncomputable def realStoppedCell (Q : ℕ) (w : List ℕ) : Set ℝ :=
  realWordCell w \ ⋃ v ∈ admissibleChildren Q w, realWordCell v

theorem realStoppedCell_volume {Q : ℕ} {w : List ℕ} (had : w ∈ admissibleWords Q) :
    volume.real (realStoppedCell Q w) = stoppedWordLength Q w := by
  classical
  let ch := admissibleChildren Q w
  have hpos (v : List ℕ) (hv : v ∈ ch) : ∀ b ∈ v, 0 < b :=
    (mem_admissibleWords.mp (Finset.mem_filter.mp hv).1).1
  have hlen (v : List ℕ) (hv : v ∈ ch) : v.length=w.length+1 := by
    obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hv).2
    simp
  have hsub : (⋃ v ∈ ch, realWordCell v) ⊆ realWordCell w := by
    intro x hx
    obtain ⟨v, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hv, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hv).2
    exact realWordCell_subset_of_prefix (hb ▸ List.prefix_append w [b]) (hpos v hv) hm
  have hmeas : MeasurableSet (⋃ v ∈ ch, realWordCell v) :=
    Finset.measurableSet_biUnion ch fun _ _ => measurableSet_Ioc
  change volume.real (realWordCell w \ ⋃ v ∈ ch, realWordCell v) = _
  rw [measureReal_diff hsub hmeas (by simp [realWordCell, Real.volume_Ioc]),
    realWordCell_volume w (mem_admissibleWords.mp had).1, realWordFamily_volume ch hlen hpos]
  rfl

private theorem stoppedReal_no_extension {Q : ℕ} {w v : List ℕ} {x : ℝ}
    (hx : x ∈ realStoppedCell Q w) (hv : v ∈ admissibleWords Q)
    (hcell : x ∈ realWordCell v) (hp : w <+: v) : w=v := by
  classical
  obtain ⟨t, rfl⟩ := hp
  cases t with
  | nil => simp
  | cons b t =>
    have hpre : w++[b] <+: w++b::t := ⟨t, by simp⟩
    have hc : w++[b] ∈ admissibleChildren Q w := Finset.mem_filter.mpr
      ⟨mem_admissibleWords_of_prefix hpre hv, b, rfl⟩
    have hmem := realWordCell_subset_of_prefix hpre (mem_admissibleWords.mp hv).1 hcell
    exact False.elim (hx.2 (Set.mem_iUnion.mpr ⟨w++[b], Set.mem_iUnion.mpr ⟨hc, hmem⟩⟩))

theorem realStoppedCells_disjoint {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    (s : Set (List ℕ)).PairwiseDisjoint (realStoppedCell Q) := by
  intro w hw v hv hne
  apply Set.disjoint_left.mpr
  intro x hxw hxv
  by_cases hp : w <+: v
  · exact hne (stoppedReal_no_extension hxw (hs hv) hxv.1 hp)
  by_cases hp' : v <+: w
  · exact hne (stoppedReal_no_extension hxv (hs hw) hxw.1 hp').symm
  exact Set.disjoint_left.mp
    (realWordCell_disjoint_of_incomparable (mem_admissibleWords.mp (hs hw)).1
      (mem_admissibleWords.mp (hs hv)).1 hp hp') hxw.1 hxv.1

theorem realStoppedFamily_volume {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    volume.real (⋃ w ∈ s, realStoppedCell Q w) = ∑ w ∈ s, stoppedWordLength Q w := by
  have hmeas (w : List ℕ) : MeasurableSet (realStoppedCell Q w) :=
    measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc)
  have hfinite (w : List ℕ) : volume (realStoppedCell Q w) ≠ ⊤ := by
    apply measure_ne_top_of_subset (Set.diff_subset (s := realWordCell w))
    simp [realWordCell, Real.volume_Ioc]
  rw [measureReal_biUnion_finset (realStoppedCells_disjoint s hs) (fun w _ => hmeas w)
    (fun w _ => hfinite w)]
  exact Finset.sum_congr rfl fun _ hw => realStoppedCell_volume (hs hw)

/-- A denominator cutoff q^α, α<1/2, transfers every varying union of actual
stopped sample events to its genuine Lebesgue-measured real counterpart. -/
theorem stoppedFamily_Lebesgue_transfer {α : ℝ} (hα : 0 ≤ α) (hhalf : α < 1/2)
    (s : ℕ → Finset (List ℕ))
    (hs : ∀ᶠ q in atTop, s q ⊆ admissibleWords ⌊(q : ℝ)^α⌋₊) :
    Tendsto (fun q : ℕ =>
      (((s q).biUnion (stoppedWordSample q ⌊(q : ℝ)^α⌋₊)).card : ℝ)/(units q).card -
        volume.real (⋃ w ∈ s q, realStoppedCell ⌊(q : ℝ)^α⌋₊ w)) atTop (𝓝 0) := by
  have hcap := (wordCatalogue_error_tendsto hα hhalf).const_mul 2
  rw [mul_zero] at hcap
  apply squeeze_zero_norm' _ hcap
  filter_upwards [eventually_ge_atTop 2, hs] with q hq hqs
  rw [Real.norm_eq_abs, realStoppedFamily_volume (s q) hqs]
  exact (stoppedFamily_mass_error hq (s q) hqs).trans_eq (by ring)

theorem realStoppedWords_cover (Q : ℕ) (hQ : 1 ≤ Q) :
    (⋃ w ∈ admissibleWords Q, realStoppedCell Q w) = Set.Ioc (0 : ℝ) 1 := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨w, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hw, hx⟩ := Set.mem_iUnion.mp hx
    exact realWordCell_subset_of_prefix (w := []) List.nil_prefix
      (mem_admissibleWords.mp hw).1 hx.1
  · intro hx
    let S := (admissibleWords Q).filter fun w => x ∈ realWordCell w
    have hn : S.Nonempty := ⟨[], Finset.mem_filter.mpr
      ⟨mem_admissibleWords.mpr ⟨by simp, by simpa [Continuant.K, Continuant.word] using hQ⟩, hx⟩⟩
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S List.length hn
    obtain ⟨had, hp⟩ := Finset.mem_filter.mp hw
    refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨had, hp, ?_⟩⟩
    intro hmore
    obtain ⟨v, hh⟩ := Set.mem_iUnion.mp hmore
    obtain ⟨hv, hxv⟩ := Set.mem_iUnion.mp hh
    have hin : v ∈ S := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hxv⟩
    have hlen := hmax v hin
    have he := admissibleChildren_length Q w v hv
    omega

/-- Twice the total-variation distance between the two full stopping-word laws
tends to zero, although the underlying catalogue grows with q. -/
theorem stoppedLaw_L1_tendsto {α : ℝ} (hα : 0 ≤ α) (hhalf : α < 1/2) :
    Tendsto (fun q : ℕ =>
      ∑ w ∈ admissibleWords ⌊(q : ℝ)^α⌋₊,
        |((stoppedWordSample q ⌊(q : ℝ)^α⌋₊ w).card : ℝ)/(units q).card -
          volume.real (realStoppedCell ⌊(q : ℝ)^α⌋₊ w)|) atTop (𝓝 0) := by
  have hcap := (wordCatalogue_error_tendsto hα hhalf).const_mul 2
  rw [mul_zero] at hcap
  apply squeeze_zero' (Eventually.of_forall (fun q => Finset.sum_nonneg fun _ _ => abs_nonneg _)) _ hcap
  filter_upwards [eventually_ge_atTop 2] with q hq
  let Q := ⌊(q : ℝ)^α⌋₊
  calc
    _ = ∑ w ∈ admissibleWords Q,
        |((stoppedWordSample q Q w).card : ℝ)/(units q).card-stoppedWordLength Q w| := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [realStoppedCell_volume hw]
    _ ≤ _ := (stoppedFamily_sum_abs_error hq (admissibleWords Q) (by rfl)).trans_eq (by ring)

end Dedekind
