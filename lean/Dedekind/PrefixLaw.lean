import Dedekind.PrefixMaximum

/-! # The prefix limit as an empirical CDF of Euclidean partial quotients -/

open Filter Finset
open scoped Topology Classical

namespace Dedekind
namespace FixedDenominator

noncomputable section

private theorem digitMax_le_iff (w : List ℕ) (N : ℕ) : digitMax w ≤ N ↔ ∀ b ∈ w, b ≤ N := by
  induction w with
  | nil => simp [digitMax]
  | cons b w ih => simp [digitMax,ih]

private theorem mass_unit_mono (q : ℕ) {P Q : ℕ → Prop}
    (h : ∀ a ∈ units q, P a → Q a) :
    PricingMedian.sampleMass (units q) P ≤ PricingMedian.sampleMass (units q) Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show (units q).filter P ⊆ (units q).filter Q from fun a ha =>
    mem_filter.mpr ⟨(mem_filter.mp ha).1,h a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩)

private theorem mass_card_set (D S : Finset ℕ) (P : ℕ → Prop)
    (h : ∀ a, a ∈ S ↔ a ∈ D ∧ P a) :
    PricingMedian.sampleMass D P = (S.card:ℝ)/D.card := by
  unfold PricingMedian.sampleMass
  apply congrArg (fun s : Finset ℕ => (s.card:ℝ)/D.card)
  ext a
  exact Finset.mem_filter.trans (h a).symm

private theorem full_positive {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ units q) :
    ∀ b ∈ digits a q, 0 < b := by
  obtain ⟨hlt,hc⟩ := mem_filter.mp ha
  have ha0 : 0 < a := by
    by_contra! hz
    obtain rfl : a=0 := by omega
    simp at hc
    omega
  exact (digits_canonical ha0 (mem_range.mp hlt)).1

/-- Once the initial m digits exist, membership in the bounded word family
is precisely the threshold test for their maximum. -/
theorem prefixSurvival_as_cdf {q : ℕ} (hq : 2 ≤ q) (m N : ℕ) :
    prefixSurvival q m N = PricingMedian.sampleMass (units q) (fun a =>
      m ≤ (digits a q).length ∧ digitMax ((digits a q).take m) ≤ N) := by
  apply le_antisymm
  · apply mass_unit_mono
    intro a _ h
    obtain ⟨hlen,hb⟩ := (mem_digitWords _ _ _).mp h
    rw [List.length_take] at hlen
    exact ⟨by omega,(digitMax_le_iff _ _).mpr (fun b h => (hb b h).2)⟩
  · apply mass_unit_mono
    intro a ha h
    exact (mem_digitWords _ _ _).mpr ⟨by simp [List.length_take,h.1],
      fun b hb => ⟨full_positive hq ha b (List.mem_of_mem_take hb),(digitMax_le_iff _ _).mp h.2 b hb⟩⟩

private theorem rare_short (c : ℝ) (hc : 0<c) (hsmall : 4*c*Real.log 3<1) :
    Tendsto (fun q : ℕ => PricingMedian.sampleMass (units q)
      (fun a => (digits a q).length < ⌊c*Real.log (q:ℝ)⌋₊)) atTop (𝓝 0) := by
  let m := fun q : ℕ => ⌊c*Real.log (q:ℝ)⌋₊
  let B := fun q : ℕ => (m q+1)^2
  obtain ⟨hα,hh,hm,_,hT⟩ := prefix_scale c c hc hsmall hc
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono (f := m) (fun q => by dsimp [B]; nlinarith) hm
  have hd : Tendsto (fun q => (m q:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun q => (m q:ℝ)) (fun _ => by linarith) (tendsto_natCast_atTop_atTop.comp hm)
  have hr : Tendsto (fun q => (m q:ℝ)/((B q:ℝ)+1)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hd)
    intro q
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [B]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (m q)]
  have hv : Tendsto (fun q => prefixSurvival q (m q) (B q)) atTop (𝓝 1) := by
    simpa using prefix_maximum_of_scale hα hh B m hB hr hT
  apply squeeze_zero' (Eventually.of_forall (fun q => by unfold PricingMedian.sampleMass; positivity))
    _ (show Tendsto (fun q => 1-prefixSurvival q (m q) (B q)) atTop (𝓝 0) by simpa using hv.const_sub 1)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq
  rw [prefixSurvival_as_cdf hq]
  let D := units q
  let S := D.filter fun a => (digits a q).length < m q
  let T := D.filter fun a => m q ≤ (digits a q).length ∧ digitMax ((digits a q).take (m q)) ≤ B q
  have hs : Disjoint S T := Finset.disjoint_left.mpr fun a ha hb =>
    (not_le_of_gt (mem_filter.mp ha).2) (mem_filter.mp hb).2.1
  have hu : S ∪ T ⊆ D := by
    intro a h
    rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
  have hcard := card_le_card hu
  rw [card_union_of_disjoint hs] at hcard
  have hpos : (0:ℝ) < D.card := by rw [show D=units q from rfl,units_card_eq_totient]; exact_mod_cast Nat.totient_pos.mpr (by omega : 0<q)
  rw [mass_card_set D S (fun a => (digits a q).length < m q) (fun _ => mem_filter),
    mass_card_set D T (fun a => m q ≤ (digits a q).length ∧ digitMax ((digits a q).take (m q)) ≤ B q)
      (fun _ => mem_filter)]
  have hh : (S.card:ℝ)+T.card ≤ D.card := by exact_mod_cast hcard
  field_simp [hpos]
  linarith

/-- Standard empirical maximum, with the usual list convention if Euclid
terminates before the prescribed prefix length. -/
theorem prefix_maximum_cdf (c x : ℝ) (hc : 0<c) (hsmall : 4*c*Real.log 3<1) (hx : 0<x) :
    Tendsto (fun q : ℕ => PricingMedian.sampleMass (units q) (fun a =>
      (digitMax ((digits a q).take ⌊c*Real.log (q:ℝ)⌋₊):ℝ) ≤ x*Real.log (q:ℝ)))
      atTop (𝓝 (Real.exp (-(c/x)/Real.log 2))) := by
  let m := fun q : ℕ => ⌊c*Real.log (q:ℝ)⌋₊
  let N := fun q : ℕ => ⌊x*Real.log (q:ℝ)⌋₊
  let aMass := fun q => prefixSurvival q (m q) (N q)
  let shortMass := fun q => PricingMedian.sampleMass (units q) (fun a => (digits a q).length < m q)
  have ha : Tendsto aMass atTop (𝓝 (Real.exp (-(c/x)/Real.log 2))) :=
    fixed_denominator_prefix_maximum c x hc hsmall hx
  have hs : Tendsto shortMass atTop (𝓝 0) := rare_short c hc hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha (by simpa using ha.add hs)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq
    dsimp only [aMass]
    rw [prefixSurvival_as_cdf hq]
    apply mass_unit_mono
    intro a _ h
    exact (Nat.le_floor_iff (mul_nonneg hx.le (Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))))).mp h.2
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq
    dsimp only [aMass, shortMass]
    rw [prefixSurvival_as_cdf hq]
    let D := units q
    let P := fun a => (digitMax ((digits a q).take (m q)):ℝ) ≤ x*Real.log (q:ℝ)
    let S := D.filter fun a => m q ≤ (digits a q).length ∧ digitMax ((digits a q).take (m q)) ≤ N q
    let T := D.filter fun a => (digits a q).length < m q
    have sub : D.filter P ⊆ S ∪ T := by
      intro a h
      obtain ⟨hu,hp⟩ := mem_filter.mp h
      by_cases hl : m q ≤ (digits a q).length
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hu,hl,Nat.le_floor hp⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu, lt_of_not_ge hl⟩))
    rw [mass_card_set D (D.filter P) P (fun _ => mem_filter),
      mass_card_set D S (fun a => m q ≤ (digits a q).length ∧ digitMax ((digits a q).take (m q)) ≤ N q)
        (fun _ => mem_filter),
      mass_card_set D T (fun a => (digits a q).length < m q) (fun _ => mem_filter)]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card sub).trans (card_union_le S T))
      (Nat.cast_nonneg _)

/-- One consequence for the maximum of the entire expansion, without any
hypothesis on the prime factors of the denominator. -/
theorem entire_maximum_upper {c x η : ℝ} (hc : 0<c) (hsmall : 4*c*Real.log 3<1)
    (hx : 0<x) (hη : 0<η) :
    ∀ᶠ q : ℕ in atTop, PricingMedian.sampleMass (units q) (fun a =>
      (digitMax (digits a q):ℝ) ≤ x*Real.log (q:ℝ)) < Real.exp (-(c/x)/Real.log 2)+η := by
  have h := (tendsto_order.mp (prefix_maximum_cdf c x hc hsmall hx)).2 _ (lt_add_of_pos_right _ hη)
  filter_upwards [h] with q hq
  apply lt_of_le_of_lt _ hq
  apply mass_unit_mono
  intro a _ ha
  have hm : digitMax ((digits a q).take ⌊c*Real.log (q:ℝ)⌋₊) ≤ digitMax (digits a q) := by
    apply (digitMax_le_iff _ _).mpr
    intro b hb
    exact (digitMax_le_iff _ _).mp le_rfl b (List.mem_of_mem_take hb)
  exact le_trans (by exact_mod_cast hm) ha

end
end FixedDenominator
end Dedekind
