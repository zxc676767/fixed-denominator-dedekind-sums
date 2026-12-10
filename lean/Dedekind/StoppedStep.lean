import Dedekind.ReducedGridStopped

/-! # Left-closed interval tests for genuine stopped Euclidean words -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Dedekind.StoppedStep

noncomputable section

abbrev left (w : List ℕ) : ℝ := (wordEndpoints w).1
abbrev right (w : List ℕ) : ℝ := (wordEndpoints w).2

/-- Each selected word contributes its cylinder, and its admissible children
subtract their cylinders. Each nonempty word has just one parent. -/
def coeff (Q : ℕ) (s : Finset (List ℕ)) (w : List ℕ) : ℝ :=
  (if w ∈ s then 1 else 0) - (if w ∈ s.biUnion (admissibleChildren Q) then 1 else 0)

def value (Q : ℕ) (s : Finset (List ℕ)) (x : ℝ) : ℝ :=
  ∑ w ∈ admissibleWords Q, coeff Q s w * (if left w ≤ x ∧ x < right w then 1 else 0)

theorem endpoints_bounds {Q : ℕ} {w : List ℕ} (hw : w ∈ admissibleWords Q) :
    0 ≤ left w ∧ left w ≤ right w ∧ right w ≤ 1 := by
  obtain ⟨hl, hm, hr⟩ := wordEndpoints_bounds w (mem_admissibleWords.mp hw).1
  exact ⟨hl, hm.le, hr⟩

theorem sum_abs_coeff_le (Q : ℕ) (s : Finset (List ℕ)) :
    ∑ w ∈ admissibleWords Q, |coeff Q s w| ≤ ((admissibleWords Q).card : ℝ) := by
  calc
    _ ≤ ∑ _w ∈ admissibleWords Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      unfold coeff
      split_ifs <;> norm_num
    _ = _ := by simp

private theorem children_disjoint (Q : ℕ) (s : Finset (List ℕ)) :
    (s : Set (List ℕ)).PairwiseDisjoint (admissibleChildren Q) := by
  classical
  intro w _ v _ hne
  apply Finset.disjoint_left.mpr
  intro z hw hv
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hv).2
  exact hne (by simpa using congrArg List.dropLast (hb.symm.trans hc))

theorem sum_coeff_mul {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q)
    (f : List ℕ → ℝ) :
    ∑ w ∈ admissibleWords Q, coeff Q s w * f w =
      ∑ w ∈ s, (f w - ∑ v ∈ admissibleChildren Q w, f v) := by
  classical
  have hchild : s.biUnion (admissibleChildren Q) ⊆ admissibleWords Q := by
    intro v hv
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp h).1
  have cut (t : Finset (List ℕ)) (ht : t ⊆ admissibleWords Q) :
      ∑ w ∈ admissibleWords Q, (if w ∈ t then f w else 0) = ∑ w ∈ t, f w := by
    rw [← Finset.sum_filter]
    congr 1
    ext w
    exact Finset.mem_filter.trans ⟨And.right, fun hw => ⟨ht hw, hw⟩⟩
  simp only [coeff, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  rw [cut s hs, cut _ hchild, Finset.sum_biUnion (children_disjoint Q s)]

theorem mean_eq {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    ∑ w ∈ admissibleWords Q, coeff Q s w * (right w - left w) =
      ∑ w ∈ s, stoppedWordLength Q w :=
  sum_coeff_mul s hs wordLengthMass

private theorem cell_eq_indicator (w : List ℕ) :
    (fun x : ℝ => if left w ≤ x ∧ x < right w then (1 : ℝ) else 0) =
      (Set.Ico (left w) (right w)).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext x
  simp only [Set.indicator_apply, Set.mem_Ico]

private theorem cell_integrable (w : List ℕ) :
    Integrable (fun x : ℝ => if left w ≤ x ∧ x < right w then (1 : ℝ) else 0) := by
  rw [cell_eq_indicator]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico (left w) (right w)) volume :=
    integrableOn_const (by simp [Real.volume_Ico])
  exact (integrable_indicator_iff measurableSet_Ico).2 hc

theorem value_integral {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    (∫ x : ℝ, value Q s x) = ∑ w ∈ s, stoppedWordLength Q w := by
  rw [← mean_eq s hs]
  unfold value
  rw [integral_finset_sum _ (fun w _ => (cell_integrable w).const_mul (coeff Q s w))]
  apply Finset.sum_congr rfl
  intro w hw
  rw [integral_const_mul]
  congr 1
  rw [cell_eq_indicator]
  calc
    _ = volume.real (Set.Ico (left w) (right w)) • (1 : ℝ) :=
      integral_indicator_const (μ := volume) 1 measurableSet_Ico
    _ = _ := by rw [smul_eq_mul, mul_one, Real.volume_real_Ico_of_le (endpoints_bounds hw).2.1]

private theorem sum_hit {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (huniq : ∀ i ∈ s, ∀ j ∈ s, p i → p j → i = j) :
    (∑ i ∈ s, if p i then (1 : ℝ) else 0) = if ∃ i ∈ s, p i then 1 else 0 := by
  classical
  by_cases hex : ∃ i ∈ s, p i
  · obtain ⟨i, hi, hp⟩ := hex
    rw [if_pos ⟨i,hi,hp⟩, Finset.sum_eq_single i]
    · exact if_pos hp
    · intro j hj hji
      exact if_neg (fun hpj => hji (huniq j hj i hi hpj hp))
    · exact fun h => (h hi).elim
  · rw [if_neg hex]
    exact Finset.sum_eq_zero fun i hi => if_neg (fun hp => hex ⟨i,hi,hp⟩)

private theorem sample_sum {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q)
    (a q : ℕ) :
    (∑ w ∈ admissibleWords Q, coeff Q s w * (if a ∈ wordSample q w then (1 : ℝ) else 0)) =
      if a ∈ s.biUnion (stoppedWordSample q Q) then 1 else 0 := by
  classical
  rw [sum_coeff_mul s hs (fun w => if a ∈ wordSample q w then (1 : ℝ) else 0)]
  have hchildren (w : List ℕ) :
      (∑ v ∈ admissibleChildren Q w, if a ∈ wordSample q v then (1 : ℝ) else 0) =
        if a ∈ (admissibleChildren Q w).biUnion (wordSample q) then 1 else 0 := by
    simp only [Finset.mem_biUnion]
    apply sum_hit
    intro i hi j hj hai haj
    by_contra hne
    exact Finset.disjoint_left.mp
      (fixedLength_wordSamples_disjoint q _ (admissibleChildren_length Q w) hi hj hne) hai haj
  have convert (w : List ℕ) :
      (if a ∈ wordSample q w then (1 : ℝ) else 0) -
      (∑ v ∈ admissibleChildren Q w, if a ∈ wordSample q v then 1 else 0) =
      if a ∈ stoppedWordSample q Q w then 1 else 0 := by
    rw [hchildren]
    by_cases he : a ∈ (admissibleChildren Q w).biUnion (wordSample q)
    · obtain ⟨v, hv, ha⟩ := Finset.mem_biUnion.mp he
      obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨hu,hp⟩ := Finset.mem_filter.mp ha
      have hpa : a ∈ wordSample q w := Finset.mem_filter.mpr ⟨hu,(List.prefix_append w [b]).trans hp⟩
      simp [he, hpa, stoppedWordSample]
    · simp [he, stoppedWordSample]
  simp_rw [convert]
  simp only [Finset.mem_biUnion]
  apply sum_hit
  intro i hi j hj hai haj
  by_contra hne
  exact Finset.disjoint_left.mp (stoppedSamples_disjoint s hs hi hj hne) hai haj

theorem value_eq_sample_of_trace {q Q a : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q)
    {x : ℝ} (ht : ∀ w ∈ admissibleWords Q, (left w ≤ x ∧ x < right w) ↔ a ∈ wordSample q w) :
    value Q s x = if a ∈ s.biUnion (stoppedWordSample q Q) then 1 else 0 := by
  rw [← sample_sum s hs a q]
  apply Finset.sum_congr rfl
  intro w hw
  simp [ht w hw]

def endpoints (Q : ℕ) : Finset ℝ := (admissibleWords Q).image left ∪ (admissibleWords Q).image right

private theorem left_mem {Q : ℕ} {w : List ℕ} (hw : w ∈ admissibleWords Q) :
    left w ∈ endpoints Q := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw)

private theorem right_mem {Q : ℕ} {w : List ℕ} (hw : w ∈ admissibleWords Q) :
    right w ∈ endpoints Q := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)

theorem endpoints_card_le (Q : ℕ) : (endpoints Q).card ≤ 2 * (admissibleWords Q).card := by
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
    (two_mul _).symm)

theorem value_eq_sample_off_endpoints {q Q a : ℕ} (hq : 0 < q) (ha : a ∈ units q)
    (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) (he : (a : ℝ)/q ∉ endpoints Q) :
    value Q s ((a : ℝ)/q) = if a ∈ s.biUnion (stoppedWordSample q Q) then 1 else 0 := by
  apply value_eq_sample_of_trace s hs
  intro w hw
  have hl : (a : ℝ)/q ≠ left w := fun h => he (h ▸ left_mem hw)
  have hr : (a : ℝ)/q ≠ right w := fun h => he (h ▸ right_mem hw)
  have haq := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1).le
  obtain ⟨hf,hb⟩ := word_prefix_sandwich w (mem_admissibleWords.mp hw).1 hq haq
  constructor
  · rintro ⟨hx, hy⟩
    exact Finset.mem_filter.mpr ⟨ha, hf ⟨lt_of_le_of_ne hx hl.symm,hy⟩⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := hb (Finset.mem_filter.mp h).2
    exact ⟨h₁,lt_of_le_of_ne h₂ hr⟩

theorem sample_disagreements_card_le {q Q : ℕ} (hq : 0 < q) (s : Finset (List ℕ))
    (hs : s ⊆ admissibleWords Q) :
    ((units q).filter fun a : ℕ => value Q s ((a : ℝ)/q) ≠
      (if a ∈ s.biUnion (stoppedWordSample q Q) then (1 : ℝ) else 0)).card ≤
      2 * (admissibleWords Q).card := by
  apply le_trans _ (endpoints_card_le Q)
  apply Finset.card_le_card_of_injOn (fun a : ℕ => (a : ℝ)/q)
  · intro a ha
    obtain ⟨hu,hdiff⟩ := Finset.mem_filter.mp ha
    by_contra he
    exact hdiff (value_eq_sample_off_endpoints hq hu s hs he)
  · intro a _ b _ hab
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.mpr hq.ne' : (q : ℝ) ≠ 0)).mp hab

/-- Moving a short distance to the right gives the common orientation
of all the half-open intervals, including at a shared endpoint. -/
private theorem right_gap (t : Finset ℝ) (x : ℝ) :
    ∃ d, x < d ∧ ∀ y ∈ t, x < y → d ≤ y := by
  classical
  let u := t.filter fun y => x < y
  by_cases hu : u.Nonempty
  · exact ⟨u.min' hu, (Finset.mem_filter.mp (Finset.min'_mem u hu)).2,
      fun y hy hxy => Finset.min'_le u y (Finset.mem_filter.mpr ⟨hy,hxy⟩)⟩
  · exact ⟨x+1, by linarith, fun y hy hxy => (hu ⟨y, Finset.mem_filter.mpr ⟨hy,hxy⟩⟩).elim⟩

private theorem exists_unit_between {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    ∃ q a : ℕ, 0 < q ∧ a ∈ units q ∧ l < (a : ℝ)/q ∧ (a : ℝ)/q < r := by
  let m := (l+r)/2
  have hlm : l < m := by dsimp [m]; linarith
  have hmr : m < r := by dsimp [m]; linarith
  have hp := (gridIntervalMass_tendsto hl hlm.le (hmr.le.trans hr)).eventually_const_lt
    (show 0 < m-l by linarith)
  obtain ⟨q, hq, he⟩ := ((eventually_ge_atTop 1).and hp).exists
  have hne : (gridInterval q l m).Nonempty := by
    rw [← Finset.card_pos]
    by_contra! hzero
    rw [Nat.le_zero.mp hzero, Nat.cast_zero, zero_div] at he
    exact (lt_irrefl _ he)
  obtain ⟨a,ha⟩ := hne
  obtain ⟨hu,ha₁,ha₂⟩ := Finset.mem_filter.mp ha
  exact ⟨q,a,hq,hu,ha₁,ha₂.trans_lt hmr⟩

/-- The trace of every left-closed cylinder at x is simultaneously the
actual Euclidean-prefix trace of one reduced rational just to its right. -/
theorem exists_unit_trace (Q : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    ∃ q a : ℕ, 0 < q ∧ a ∈ units q ∧ x < (a : ℝ)/q ∧
      ∀ w ∈ admissibleWords Q, (left w ≤ x ∧ x < right w) ↔ a ∈ wordSample q w := by
  obtain ⟨d, hd, hgap⟩ := right_gap (endpoints Q) x
  obtain ⟨q,a,hq,ha,hxy,hy⟩ := exists_unit_between hx₀ (lt_min hd hx₁) (min_le_right d 1)
  have hyd : (a : ℝ)/q < d := hy.trans_le (min_le_left ..)
  have haq := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1).le
  refine ⟨q,a,hq,ha,hxy,?_⟩
  intro w hw
  obtain ⟨hf,hb⟩ := word_prefix_sandwich w (mem_admissibleWords.mp hw).1 hq haq
  constructor
  · rintro ⟨hl,hr⟩
    exact Finset.mem_filter.mpr ⟨ha, hf ⟨hl.trans_lt hxy, hyd.trans_le (hgap _ (right_mem hw) hr)⟩⟩
  · intro h
    obtain ⟨hl,hr⟩ := hb (Finset.mem_filter.mp h).2
    refine ⟨?_,hxy.trans_le hr⟩
    by_contra! hx
    exact (not_le_of_gt hyd) ((hgap _ (left_mem hw) hx).trans hl)

theorem value_zero_or_one {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) (x : ℝ) :
    value Q s x = 0 ∨ value Q s x = 1 := by
  by_cases hx : 0 ≤ x ∧ x < 1
  · obtain ⟨q,a,_,_,_,ht⟩ := exists_unit_trace Q hx.1 hx.2
    rw [value_eq_sample_of_trace s hs ht]
    split_ifs <;> simp
  · left
    apply Finset.sum_eq_zero
    intro w hw
    have hbound := endpoints_bounds hw
    have hn : ¬ (left w ≤ x ∧ x < right w) :=
      fun h => hx ⟨hbound.1.trans h.1, h.2.trans_le hbound.2.2⟩
    simp [hn]

theorem value_mem_Icc {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) (x : ℝ) :
    value Q s x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases value_zero_or_one s hs x with h | h <;> simp [h]

end
end Dedekind.StoppedStep
