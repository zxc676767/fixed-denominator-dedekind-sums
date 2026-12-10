import Dedekind.SevenFoldedCorrelation
import Dedekind.ReducedGridRayAsymptotic
import Dedekind.Median

/-! # A missed maximum between the two true stopped ends is an omitted ray event -/

open Finset Filter
open scoped Classical Topology

namespace Dedekind.SevenEntire
open Continuant
open SevenFoldedCorrelation (stoppedIn endsProbability)

noncomputable section

def allowed (Q N : ℕ) := (admissibleWords Q).filter fun w => digitMax w ≤ N

theorem allowed_subset (Q N : ℕ) : allowed Q N ⊆ admissibleWords Q := filter_subset ..

theorem max_le_iff (w : List ℕ) (N : ℕ) : digitMax w ≤ N ↔ ∀ b ∈ w, b ≤ N := by
  induction w with
  | nil => simp [digitMax]
  | cons a w h => simp [digitMax,h]

private theorem has_stopped {Q : ℕ} (hQ : 1 ≤ Q) (d : List ℕ) :
    stoppedIn Q (admissibleWords Q) d := by
  let P := (admissibleWords Q).filter fun w => w <+: d
  have hn : P.Nonempty := ⟨[],mem_filter.mpr ⟨mem_admissibleWords.mpr
    ⟨by simp,by simpa [K,word] using hQ⟩,List.nil_prefix⟩⟩
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image P List.length hn
  obtain ⟨ha,hp⟩ := mem_filter.mp hw
  refine ⟨w,ha,hp,?_⟩
  intro v hv hpre
  have hl := hmax v (mem_filter.mpr ⟨(mem_filter.mp hv).1,hpre⟩)
  have hh := admissibleChildren_length Q w v hv
  omega

private theorem maximum_at_stops {Q N : ℕ} (hQ : 1 ≤ Q) (d : List ℕ) (h : digitMax d ≤ N) :
    stoppedIn Q (allowed Q N) d ∧ stoppedIn Q (allowed Q N) d.reverse := by
  have sub (v : List ℕ) (hv : ∀ b ∈ v, b ≤ N) : stoppedIn Q (allowed Q N) v := by
    obtain ⟨w,hw,hp,hn⟩ := has_stopped hQ v
    exact ⟨w,mem_filter.mpr ⟨hw,(max_le_iff w N).mpr (fun b hb => hv b (hp.mem hb))⟩,hp,hn⟩
  exact ⟨sub _ ((max_le_iff d N).mp h),sub _ (fun b hb => (max_le_iff d N).mp h b (by simpa using hb))⟩

private theorem safe_admissible_prefix {Q N : ℕ} {d v : List ℕ}
    (hs : stoppedIn Q (allowed Q N) d) (had : v ∈ admissibleWords Q) (hp : v <+: d) :
    digitMax v ≤ N := by
  obtain ⟨w,hw,hwpre,hn⟩ := hs
  have safe := (max_le_iff w N).mp (mem_filter.mp hw).2
  rcases List.prefix_or_prefix_of_prefix hp hwpre with h | ⟨u,he⟩
  · exact (max_le_iff v N).mpr (fun b hb => safe b (h.mem hb))
  · cases u with
    | nil => simpa [← he] using (mem_filter.mp hw).2
    | cons a u =>
      have ha : w++[a] <+: v := ⟨u, by simpa using he⟩
      have hchild : w++[a] ∈ admissibleChildren Q w :=
        mem_filter.mpr ⟨mem_admissibleWords_of_prefix ha had,a,rfl⟩
      exact (hn _ hchild (ha.trans hp)).elim

theorem missed_maximum_mem_omitted {q Q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ units q) {y : ℝ}
    (hy : 0 ≤ y) (hbad : ¬(digitMax (digits a q) : ℝ) ≤ y)
    (hl : stoppedIn Q (allowed Q ⌊y⌋₊) (digits a q))
    (hr : stoppedIn Q (allowed Q ⌊y⌋₊) (digits a q).reverse) : a ∈ omittedTail q Q ⌈y⌉₊ := by
  obtain ⟨haq,hcop⟩ := mem_filter.mp ha
  have ha₀ : 0 < a := by
    by_contra! hn
    obtain rfl : a=0 := by omega
    simp at hcop
    omega
  have hpos := (digits_canonical ha₀ (mem_range.mp haq)).1
  have hall : ¬∀ b ∈ digits a q, b ≤ ⌊y⌋₊ := by
    intro h
    exact hbad ((Nat.cast_le.mpr ((max_le_iff _ _).mpr h)).trans (Nat.floor_le hy))
  push_neg at hall
  obtain ⟨b,hb,hbig⟩ := hall
  obtain ⟨xs,ys,he⟩ := List.append_of_mem hb
  have hleft : xs++[b] <+: digits a q := ⟨ys, by simpa using he.symm⟩
  have hright : (b::ys).reverse <+: (digits a q).reverse := by
    rw [he,List.reverse_append]
    exact List.prefix_append _ _
  have hK (d v : List ℕ) (hs : stoppedIn Q (allowed Q ⌊y⌋₊) d)
      (hp : v <+: d) (hpositive : ∀ c ∈ d, 0 < c) (hbv : b ∈ v) : Q < K v := by
    by_contra! hn
    have had := mem_admissibleWords.mpr ⟨fun c hc => hpositive c (hp.mem hc),hn⟩
    exact (not_le_of_gt hbig) ((max_le_iff _ _).mp (safe_admissible_prefix hs had hp) b hbv)
  apply mem_filter.mpr
  refine ⟨ha,b,xs,ys,he, Nat.ceil_le.mpr ?_,hK _ _ hl hleft hpos (by simp),?_⟩
  · by_contra! hh
    exact (not_le_of_gt hbig) (Nat.le_floor hh.le)
  · simpa only [reverse_K] using hK _ _ hr hright
      (fun c hc => hpos c (by simpa using hc)) (by simp)

private theorem mass_sum (D : Finset ℕ) (p : ℕ → Prop) :
    PricingMedian.sampleMass D p = (∑ a ∈ D, if p a then (1 : ℝ) else 0)/D.card := by
  unfold PricingMedian.sampleMass
  rw [← Finset.sum_filter]
  simp

private theorem mass_set (D S : Finset ℕ) (p : ℕ → Prop) (h : ∀ a, a∈S ↔ a∈D ∧ p a) :
    PricingMedian.sampleMass D p = (S.card : ℝ)/D.card := by
  unfold PricingMedian.sampleMass
  apply congrArg (fun z : Finset ℕ => (z.card : ℝ)/D.card)
  ext a
  exact mem_filter.trans (h a).symm

private theorem end_mass (q Q : ℕ) [NeZero q] (s : Finset (List ℕ)) :
    endsProbability q Q s s = PricingMedian.sampleMass (units q) (fun a =>
      stoppedIn Q s (digits a q) ∧ stoppedIn Q s (digits a q).reverse) := by
  let p := fun a => stoppedIn Q s (digits a q) ∧ stoppedIn Q s (digits a q).reverse
  let f := fun a : ℕ => if p a then (1 : ℝ) else 0
  have hsum : ∑ u : (ZMod q)ˣ, f u.val.val = ∑ a ∈ units q, f a :=
    ((reducedUnitEquiv q).symm.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ f)
  have count {ι : Type} (t : Finset ι) (P : ι → Prop) [DecidablePred P] :
      ((t.filter P).card : ℝ) = ∑ i ∈ t, if P i then 1 else 0 := by rw [← Finset.sum_filter]; simp
  rw [mass_sum]
  unfold endsProbability
  rw [units_card_eq_totient]
  apply congrArg (fun z : ℝ => z/q.totient)
  calc
    _ = ∑ u : (ZMod q)ˣ, if p u.val.val then (1:ℝ) else 0 := count univ _
    _ = ∑ u : (ZMod q)ˣ, f u.val.val := by
      apply sum_congr rfl
      intro u _
      by_cases h : p u.val.val <;> simp only [f,h,if_true,if_false]
    _ = ∑ a ∈ units q, f a := hsum
    _ = _ := by
      apply sum_congr rfl
      intro a _
      by_cases h : stoppedIn Q s (digits a q) ∧ stoppedIn Q s (digits a q).reverse <;>
        simp only [f,p,h,if_false]

def whole (q : ℕ) (y : ℝ) : ℝ :=
  PricingMedian.sampleMass (units q) (fun a => (digitMax (digits a q) : ℝ) ≤ y)

/-- At a positive threshold, the loss caused by testing just the two
endpoint words is bounded by the actual omitted-tail probability. -/
theorem finite_sandwich {q Q : ℕ} [NeZero q] (hq : 2 ≤ q) (hQ : 1 ≤ Q) {y : ℝ} (hy : 0 ≤ y) :
    let s := allowed Q ⌊y⌋₊
    let p := endsProbability q Q s s
    p-((omittedTail q Q ⌈y⌉₊).card : ℝ)/(units q).card ≤ whole q y ∧ whole q y ≤ p := by
  let F := (units q).filter fun a => (digitMax (digits a q) : ℝ) ≤ y
  let S := allowed Q ⌊y⌋₊
  let E := (units q).filter fun a => stoppedIn Q S (digits a q) ∧ stoppedIn Q S (digits a q).reverse
  have hFE : F ⊆ E := by
    intro a ha
    obtain ⟨hu,hm⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,maximum_at_stops hQ _ (Nat.le_floor hm)⟩
  have hEF : E ⊆ F ∪ omittedTail q Q ⌈y⌉₊ := by
    intro a ha
    obtain ⟨hu,hl,hr⟩ := mem_filter.mp ha
    by_cases hm : (digitMax (digits a q) : ℝ) ≤ y
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hm⟩)
    · exact mem_union_right _ (missed_maximum_mem_omitted hq hu hy hm hl hr)
  let Z := ((units q).card : ℝ)
  have hZ : 0 ≤ Z := Nat.cast_nonneg _
  have hE : PricingMedian.sampleMass (units q) (fun a => stoppedIn Q S (digits a q) ∧
      stoppedIn Q S (digits a q).reverse) = (E.card : ℝ)/Z := mass_set _ _ _ (fun _ => mem_filter)
  have hF : whole q y = (F.card : ℝ)/Z := mass_set _ _ _ (fun _ => mem_filter)
  dsimp only
  change endsProbability q Q S S - _ ≤ whole q y ∧ whole q y ≤ endsProbability q Q S S
  rw [end_mass,hE,hF]
  refine ⟨sub_le_iff_le_add.mpr ?_,div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hFE) hZ⟩
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by
    exact_mod_cast (card_le_card hEF).trans (card_union_le F (omittedTail q Q ⌈y⌉₊))) hZ

end
end Dedekind.SevenEntire
