import Dedekind.SevenEntireEvents
import Dedekind.PrefixWeights

/-! # Comparing denominator-stopped survival with fixed-time cylinders -/

open Finset MeasureTheory
open scoped Classical

namespace Dedekind.StoppedMaximum
open Continuant
open SevenEntire (allowed allowed_subset max_le_iff)

noncomputable section

def cylinders (s : Finset (List ℕ)) : Set ℝ := ⋃ w ∈ s, realWordCell w
def stoppedRegion (Q N : ℕ) : Set ℝ := ⋃ w ∈ allowed Q N, realStoppedCell Q w
def clipped (h : ℝ) (s : Set ℝ) : ℝ := volume.real (s ∩ Set.Iic h)
def slow (Q N m : ℕ) := (digitWords N m).filter fun w => K w ≤ Q
def fast (Q N m : ℕ) := (digitWords N m).filter fun w => Q < K w

private theorem mem_cyl {x : ℝ} {s : Finset (List ℕ)} :
    x ∈ cylinders s ↔ ∃ w ∈ s, x ∈ realWordCell w := by simp [cylinders]

private theorem mem_stop {x : ℝ} {Q N : ℕ} :
    x ∈ stoppedRegion Q N ↔ ∃ w ∈ allowed Q N, x ∈ realStoppedCell Q w := by simp [stoppedRegion]

private abbrev I := Set.Ioc (0 : ℝ) 1

theorem cylinders_sub {N m : ℕ} {s : Finset (List ℕ)} (hs : s ⊆ digitWords N m) :
    cylinders s ⊆ I := by
  intro x hx
  obtain ⟨w,hw,h⟩ := mem_cyl.mp hx
  exact realWordCell_subset_of_prefix (w:=[]) List.nil_prefix
    (fun b hb => ((mem_digitWords _ _ _).mp (hs hw)).2 b hb |>.1) h

theorem stop_sub (Q N : ℕ) : stoppedRegion Q N ⊆ I := by
  intro x hx
  obtain ⟨w,hw,h⟩ := mem_stop.mp hx
  exact realWordCell_subset_of_prefix (w:=[]) List.nil_prefix
    (mem_admissibleWords.mp (allowed_subset Q N hw)).1 h.1

theorem volume_cylinders {m N : ℕ} {s : Finset (List ℕ)} (hs : s ⊆ digitWords N m) :
    volume.real (cylinders s) = ∑ w ∈ s, wordMass 0 w := by
  rw [show cylinders s = ⋃ w ∈ s, realWordCell w from rfl,
    realWordFamily_volume s (fun w hw => ((mem_digitWords _ _ _).mp (hs hw)).1)
      (fun w hw b hb => ((mem_digitWords _ _ _).mp (hs hw)).2 b hb |>.1)]
  simp only [wordLengthMass,wordMass_zero]

private theorem comparable {w v : List ℕ} {x : ℝ} (hw : ∀ b∈w, 0<b) (hv : ∀ b∈v, 0<b)
    (hx : x∈realWordCell w) (hy : x∈realWordCell v) : w <+: v ∨ v <+: w := by
  by_contra! hh
  exact Set.disjoint_left.mp (realWordCell_disjoint_of_incomparable hw hv hh.1 hh.2) hx hy

private theorem to_stopped {Q : ℕ} {v w : List ℕ} {x : ℝ}
    (had : v ∈ admissibleWords Q) (hw : w ∈ admissibleWords Q)
    (hv : x ∈ realWordCell v) (hx : x ∈ realStoppedCell Q w) : v <+: w := by
  rcases comparable (mem_admissibleWords.mp had).1 (mem_admissibleWords.mp hw).1 hv hx.1 with h | ⟨u,he⟩
  · exact h
  · cases u with
    | nil => simp [←he]
    | cons b u =>
      have hp : w++[b] <+: v := ⟨u,by simpa using he⟩
      have hin : w++[b] ∈ admissibleChildren Q w := mem_filter.mpr
        ⟨mem_admissibleWords_of_prefix hp had,b,rfl⟩
      have hm := realWordCell_subset_of_prefix hp (mem_admissibleWords.mp had).1 hv
      exact (hx.2 (Set.mem_iUnion.mpr ⟨w++[b],Set.mem_iUnion.mpr ⟨hin,hm⟩⟩)).elim

private theorem unit_finite {s : Set ℝ} (hs : s ⊆ I) : volume s ≠ ⊤ :=
  measure_ne_top_of_subset hs (by simp [I,Real.volume_Ioc])

/-- The too-short denominators at the longer test time are the only loss
when passing from fixed-time survival to stopped survival. -/
theorem lower_comparison (h : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) (N m : ℕ) :
    clipped h (cylinders (digitWords N m)) - (∑ w ∈ slow Q N m, wordMass 0 w) ≤
      clipped h (stoppedRegion Q N) := by
  let A := cylinders (digitWords N m)
  let B := cylinders (slow Q N m)
  let S := stoppedRegion Q N
  have ha : A ⊆ I := cylinders_sub (Subset.rfl)
  have hb : B ⊆ I := cylinders_sub (filter_subset ..)
  have hs : S ⊆ I := stop_sub Q N
  have hum : A ∩ Set.Iic h ⊆ (S ∩ Set.Iic h) ∪ B := by
    rintro x ⟨hx,hh⟩
    obtain ⟨v,hv,hxv⟩ := mem_cyl.mp hx
    by_cases hn : K v ≤ Q
    · exact Or.inr (mem_cyl.mpr ⟨v,mem_filter.mpr ⟨hv,hn⟩,hxv⟩)
    · have hu := ha hx
      change x∈Set.Ioc (0:ℝ) 1 at hu
      rw [← realStoppedWords_cover Q hQ] at hu
      obtain ⟨w,hh'⟩ := Set.mem_iUnion.mp hu
      obtain ⟨hw,hxw⟩ := Set.mem_iUnion.mp hh'
      have hp := ((mem_digitWords _ _ _).mp hv).2
      have hpre := (comparable (mem_admissibleWords.mp hw).1 (fun b h => (hp b h).1) hxw.1 hxv).resolve_right
        (fun he => hn (mem_admissibleWords.mp (mem_admissibleWords_of_prefix he hw)).2)
      exact Or.inl ⟨mem_stop.mpr ⟨w,mem_filter.mpr ⟨hw,(max_le_iff w N).mpr
        (fun b hb' => (hp b (hpre.mem hb')).2)⟩,hxw⟩,hh⟩
  have hu := (measureReal_mono (μ:=volume) hum (unit_finite (Set.union_subset (Set.inter_subset_left.trans hs) hb))).trans
    (measureReal_union_le ..)
  apply sub_le_iff_le_add.mpr
  simpa only [A,B,S,clipped,volume_cylinders (show slow Q N m ⊆ digitWords N m from filter_subset ..)] using hu

/-- For the shorter fixed test time, discard words whose denominator is
too large and the complement of an auxiliary bounded digit family. -/
theorem upper_comparison (h : ℝ) (Q N m B : ℕ) :
    clipped h (stoppedRegion Q N) ≤ clipped h (cylinders (digitWords N m)) +
      (1-volume.real (cylinders (digitWords B m))) + ∑ w ∈ fast Q B m, wordMass 0 w := by
  let A := cylinders (digitWords N m)
  let T := cylinders (digitWords B m)
  let F := cylinders (fast Q B m)
  let S := stoppedRegion Q N
  have ha : A ⊆ I := cylinders_sub (Subset.rfl)
  have ht : T ⊆ I := cylinders_sub (Subset.rfl)
  have hf : F ⊆ I := cylinders_sub (filter_subset ..)
  have hs : S ⊆ I := stop_sub Q N
  have hsub : S ∩ Set.Iic h ⊆ (A ∩ Set.Iic h) ∪ (I \ T) ∪ F := by
    rintro x ⟨hx,hh⟩
    by_cases hT : x ∈ T
    · obtain ⟨v,hv,hxv⟩ := mem_cyl.mp hT
      by_cases hn : Q < K v
      · exact Or.inr (mem_cyl.mpr ⟨v,mem_filter.mpr ⟨hv,hn⟩,hxv⟩)
      · obtain ⟨w,hw,hxw⟩ := mem_stop.mp hx
        have hv' := (mem_digitWords _ _ _).mp hv
        have had : v ∈ admissibleWords Q := mem_admissibleWords.mpr
          ⟨fun b hb => (hv'.2 b hb).1,le_of_not_gt hn⟩
        have hp := to_stopped had (allowed_subset Q N hw) hxv hxw
        have hsafe := (max_le_iff w N).mp (mem_filter.mp hw).2
        have hmem := (mem_digitWords N m v).mpr
          ⟨hv'.1,fun b hb => ⟨(hv'.2 b hb).1,hsafe b (hp.mem hb)⟩⟩
        exact Or.inl (Or.inl ⟨mem_cyl.mpr ⟨v,hmem,hxv⟩,hh⟩)
    · exact Or.inl (Or.inr ⟨hs hx,hT⟩)
  have hfinite : volume ((A ∩ Set.Iic h) ∪ (I \ T) ∪ F) ≠ ⊤ := unit_finite (Set.union_subset
    (Set.union_subset (Set.inter_subset_left.trans ha) (Set.diff_subset (s:=I))) hf)
  have hu := (measureReal_mono (μ:=volume) hsub hfinite).trans
    ((measureReal_union_le ..).trans (add_le_add_right (measureReal_union_le ..) _))
  have hmeas : MeasurableSet T := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc
  have hdiff : volume.real (I \ T) = 1-volume.real T := by
    rw [measureReal_diff ht hmeas (unit_finite (fun _ hx => hx))]
    simp [I]
  rw [hdiff] at hu
  simpa only [A,T,F,S,clipped,volume_cylinders (show fast Q B m ⊆ digitWords B m from filter_subset ..)] using hu

end
end Dedekind.StoppedMaximum
