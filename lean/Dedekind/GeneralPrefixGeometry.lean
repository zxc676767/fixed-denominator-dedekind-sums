import Dedekind.GeneralFoldedLimit
import Dedekind.SevenTwoEndMaximum
import Dedekind.StoppedMaximumGeometry

/-! # Reading fixed-time maxima from denominator-stopped prefixes -/

open Finset MeasureTheory
open scoped Classical

namespace Dedekind.GeneralPrefix
open Continuant
open StoppedMaximum (cylinders)
open SevenFoldedCorrelation (stoppedIn endsProbability)
open SevenTwoEndMaximum (endsCDF)
open ReversedMaximum (height)

noncomputable section

/-- Stops that have already read a length-m prefix bounded by N. -/
def selected (Q N m : ℕ) : Finset (List ℕ) :=
  (admissibleWords Q).filter fun w => ∃ v ∈ kept N m Q, v <+: w

theorem selected_sub (Q N m : ℕ) : selected Q N m ⊆ admissibleWords Q := filter_subset ..

private theorem kept_admissible {Q N m : ℕ} {v : List ℕ} (h : v∈kept N m Q) :
    v∈admissibleWords Q := mem_admissibleWords.mpr
  ⟨fun b hb => (((mem_digitWords _ _ _).mp (mem_filter.mp h).1).2 b hb).1,(mem_filter.mp h).2⟩

/-- This is an exact identity of real sets, including cylinder endpoints. -/
theorem selected_region {Q : ℕ} (hQ : 1≤Q) (N m : ℕ) :
    (⋃ w∈selected Q N m, realStoppedCell Q w) = cylinders (kept N m Q) := by
  ext x
  simp only [cylinders,Set.mem_iUnion]
  constructor
  · rintro ⟨w,hw,hx⟩
    obtain ⟨v,hv,hp⟩ := (mem_filter.mp hw).2
    exact ⟨v,hv,realWordCell_subset_of_prefix hp (mem_admissibleWords.mp (mem_filter.mp hw).1).1 hx.1⟩
  · rintro ⟨v,hv,hx⟩
    have had := kept_admissible hv
    have hunit : x∈Set.Ioc (0:ℝ) 1 :=
      realWordCell_subset_of_prefix (w:=[]) List.nil_prefix (mem_admissibleWords.mp had).1 hx
    rw [← realStoppedWords_cover Q hQ] at hunit
    simp only [Set.mem_iUnion] at hunit
    obtain ⟨w,hw,hs⟩ := hunit
    refine ⟨w,mem_filter.mpr ⟨hw,v,hv,?_⟩,hs⟩
    by_contra hnot
    have hp : w <+: v := by
      by_contra hn
      exact Set.disjoint_left.mp (realWordCell_disjoint_of_incomparable
        (mem_admissibleWords.mp hw).1 (mem_admissibleWords.mp had).1 hn hnot) hs.1 hx
    obtain ⟨u,rfl⟩ := hp
    cases u with
    | nil => exact hnot (by simp)
    | cons b t =>
      have hpre : w++[b] <+: w++b::t := ⟨t, by simp⟩
      have hchild : w++[b] ∈ admissibleChildren Q w :=
        mem_filter.mpr ⟨mem_admissibleWords_of_prefix hpre had,b,rfl⟩
      exact hs.2 (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
        ⟨hchild,realWordCell_subset_of_prefix hpre (mem_admissibleWords.mp had).1 hx⟩⟩)

private theorem take_at_prefix {m : ℕ} {v d : List ℕ} (hp : v <+: d) (hl : v.length=m) :
    d.take m=v := by obtain ⟨t,rfl⟩ := hp; simp [← hl]

private theorem selected_height {d : List ℕ} {Q N m : ℕ}
    (h : stoppedIn Q (selected Q N m) d) : height d m≤N := by
  obtain ⟨w,hw,hp,_⟩ := h
  obtain ⟨v,hv,hvw⟩ := (mem_filter.mp hw).2
  obtain ⟨hl,hb⟩ := (mem_digitWords _ _ _).mp (mem_filter.mp hv).1
  rw [height,take_at_prefix (hvw.trans hp) hl]
  exact (SevenEntire.max_le_iff _ _).mpr (fun b h => (hb b h).2)

private theorem selected_of_height {d : List ℕ} {Q m B N : ℕ}
    (hg : stoppedIn Q (selected Q B m) d) (h : height d m≤N) :
    stoppedIn Q (selected Q N m) d := by
  obtain ⟨w,hw,hp,hs⟩ := hg
  obtain ⟨v,hv,hvw⟩ := (mem_filter.mp hw).2
  obtain ⟨hl,hb⟩ := (mem_digitWords _ _ _).mp (mem_filter.mp hv).1
  rw [height,take_at_prefix (hvw.trans hp) hl] at h
  exact ⟨w,mem_filter.mpr ⟨(mem_filter.mp hw).1,v,mem_filter.mpr
    ⟨(mem_digitWords _ _ _).mpr ⟨hl,fun b h' => ⟨(hb b h').1,(SevenEntire.max_le_iff _ _).mp h b h'⟩⟩,
      (mem_filter.mp hv).2⟩,hvw⟩,hp,hs⟩

def prefixMass (q Q m N T : ℕ) : ℝ := PricingMedian.sampleMass (units q) fun a =>
  stoppedIn Q (selected Q N m) (digits a q) ∧
    stoppedIn Q (selected Q T m) (digits a q).reverse

theorem prefixMass_eq (q Q m N T : ℕ) [NeZero q] :
    prefixMass q Q m N T = endsProbability q Q (selected Q N m) (selected Q T m) := by
  let p := fun a => stoppedIn Q (selected Q N m) (digits a q) ∧
    stoppedIn Q (selected Q T m) (digits a q).reverse
  let f := fun a : ℕ => if p a then (1:ℝ) else 0
  have hc {ι : Type} (D : Finset ι) (P : ι → Prop) [DecidablePred P] :
      ((D.filter P).card:ℝ) = ∑ a∈D, if P a then 1 else 0 := by rw [← Finset.sum_filter]; simp
  unfold prefixMass PricingMedian.sampleMass endsProbability
  rw [units_card_eq_totient]
  apply congrArg (fun z : ℝ => z/q.totient)
  rw [hc,hc]
  calc
    _ = ∑ a∈units q, f a := by
      apply sum_congr rfl
      intro a _
      by_cases h : stoppedIn Q (selected Q N m) (digits a q) ∧
          stoppedIn Q (selected Q T m) (digits a q).reverse <;>
        simp only [f,p,h,if_false]
    _ = ∑ u : (ZMod q)ˣ, f u.val.val :=
      ((reducedUnitEquiv q).symm.sum_comp (fun a => f a.val) |>.trans (Finset.sum_coe_sort _ f)).symm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      by_cases h : stoppedIn Q (selected Q N m) (digits u.val.val q) ∧
          stoppedIn Q (selected Q T m) (digits u.val.val q).reverse <;>
        simp only [f,p,h,if_false]

/-- Only the failed auxiliary event on at least one of the two actual
ends can escape the stopped approximation to the fixed-time CDF. -/
theorem finite_window_bounds {q : ℕ} (hq : 0<q) (Q m B : ℕ)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    prefixMass q Q m ⌊x⌋₊ ⌊y⌋₊ ≤ endsCDF q m x y ∧
    endsCDF q m x y ≤ prefixMass q Q m ⌊x⌋₊ ⌊y⌋₊ + 1 - prefixMass q Q m B B := by
  let D := units q
  let P := D.filter fun a => stoppedIn Q (selected Q ⌊x⌋₊ m) (digits a q) ∧
    stoppedIn Q (selected Q ⌊y⌋₊ m) (digits a q).reverse
  let G := D.filter fun a => stoppedIn Q (selected Q B m) (digits a q) ∧
    stoppedIn Q (selected Q B m) (digits a q).reverse
  let A := D.filter fun a => (height (digits a q) m:ℝ)≤x ∧ (height (digits a q).reverse m:ℝ)≤y
  have hDA : A∪G ⊆ D := union_subset (filter_subset ..) (filter_subset ..)
  have hPA : P ⊆ A := by
    intro a ha
    obtain ⟨hu,hl,hr⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,(Nat.cast_le.mpr (selected_height hl)).trans (Nat.floor_le hx),
      (Nat.cast_le.mpr (selected_height hr)).trans (Nat.floor_le hy)⟩
  have hi : A∩G ⊆ P := by
    intro a ha
    obtain ⟨hu,hl,hr⟩ := mem_filter.mp (mem_inter.mp ha).1
    obtain ⟨_,hl',hr'⟩ := mem_filter.mp (mem_inter.mp ha).2
    exact mem_filter.mpr ⟨hu,selected_of_height hl' (Nat.le_floor hl),selected_of_height hr' (Nat.le_floor hr)⟩
  have hh : A.card+G.card ≤ D.card+P.card := by
    rw [← card_union_add_card_inter A G]
    exact Nat.add_le_add (card_le_card hDA) (card_le_card hi)
  have hD : 0<(D.card:ℝ) := by
    rw [show D=units q from rfl,units_card_eq_totient]
    exact Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hhr : (A.card:ℝ)+G.card ≤ D.card+P.card := by exact_mod_cast hh
  have as_set (s : Finset ℕ) (pred : ℕ → Prop) (hs : ∀ a, a∈s ↔ a∈D ∧ pred a) :
      PricingMedian.sampleMass D pred = (s.card:ℝ)/D.card := by
    unfold PricingMedian.sampleMass
    apply congrArg (fun t : Finset ℕ => (t.card:ℝ)/D.card)
    ext a
    exact mem_filter.trans (hs a).symm
  unfold prefixMass endsCDF
  rw [as_set P _ (fun _ => mem_filter), as_set A _ (fun _ => mem_filter), as_set G _ (fun _ => mem_filter)]
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hPA) hD.le,?_⟩
  field_simp [hD]
  linarith

end
end Dedekind.GeneralPrefix
