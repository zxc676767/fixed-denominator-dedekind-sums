import Dedekind.PrefixWeights
import Dedekind.ReducedGridWordTransfer
import Dedekind.GaussContinuantTail
import Dedekind.FixedDenominatorLaws
import Dedekind.PrefixScale

/-! # Maximum digit in a growing initial segment of a fixed-denominator rational -/

open Filter Finset
open scoped Topology BigOperators Classical

namespace Dedekind

open Continuant

noncomputable section

/-- Only numerators possessing all m positions can satisfy this event. -/
def prefixSurvival (q m N : ℕ) : ℝ := PricingMedian.sampleMass (units q)
  (fun a => (digits a q).take m ∈ digitWords N m)

private theorem prefix_eq_family (q m N : ℕ) :
    prefixSurvival q m N = wordFamilyMass q (digitWords N m) := by
  unfold prefixSurvival PricingMedian.sampleMass wordFamilyMass
  apply congrArg (fun s : Finset ℕ => (s.card:ℝ)/(units q).card)
  ext a
  simp only [mem_filter,mem_biUnion]
  constructor
  · rintro ⟨ha,hw⟩
    exact ⟨_,hw,mem_filter.mpr ⟨ha,List.take_prefix _ _⟩⟩
  · rintro ⟨w,hw,ha⟩
    obtain ⟨hu,v,hv⟩ := mem_filter.mp ha
    have hl := ((mem_digitWords _ _ _).mp hw).1
    exact ⟨hu,by simpa [←hv,←hl] using hw⟩

def kept (N m Q : ℕ) : Finset (List ℕ) := (digitWords N m).filter (K · ≤ Q)

private theorem short_word_mass (N m : ℕ) :
    ∑ w ∈ digitWords N m, wordLengthMass w = Gauss.digitPGF N 0 m 0 := by
  simpa only [wordMass_zero,wordLengthMass] using sum_wordMass N m (show (0:ℝ) ∈ Gauss.unitInterval by simp [Gauss.unitInterval])

private theorem lost_length (N m : ℕ) {R : ℝ} (hR : 0 < R) :
    |(∑ w ∈ kept N m ⌊R⌋₊, wordLengthMass w)-Gauss.digitPGF N 0 m 0| ≤ 3^m/Real.sqrt R := by
  let T := (digitWords N m).filter fun w => ¬ K w ≤ ⌊R⌋₊
  have hfull : (∑ w ∈ kept N m ⌊R⌋₊, wordLengthMass w)+(∑ w ∈ T, wordLengthMass w) =
      Gauss.digitPGF N 0 m 0 := by
    rw [← short_word_mass]
    exact Finset.sum_filter_add_sum_filter_not (digitWords N m) (K · ≤ ⌊R⌋₊) wordLengthMass
  have hw (w : List ℕ) (h : w ∈ T) := (mem_digitWords N m w).mp (mem_filter.mp h).1
  have hpos (w : List ℕ) (h : w ∈ T) (b : ℕ) (hb : b ∈ w) := ((hw w h).2 b hb).1
  have hsame : (∑ w ∈ T, wordLengthMass w) =
      ∑ w ∈ T, 1/((K w:ℝ)*((K w:ℝ)+word w 0 1)) :=
    sum_congr rfl (fun w h => wordEndpoints_length w (hpos w h))
  have hsum : 0 ≤ ∑ w ∈ T, wordLengthMass w := by rw [hsame]; exact sum_nonneg (fun _ _ => by positivity)
  rw [← hfull,sub_add_cancel_left,abs_neg,abs_of_nonneg hsum,hsame]
  apply Gauss.continuant_tail T m R hR (fun w h => (hw w h).1) hpos
  intro w h
  exact lt_of_not_ge (fun hh => (mem_filter.mp h).2 (Nat.le_floor hh))

private theorem point_survival_limit (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) {t : ℝ}
    (hm : Tendsto (fun q => (m q:ℝ)/((N q:ℝ)+1)) atTop (𝓝 t)) :
    Tendsto (fun q => Gauss.digitPGF (N q) 0 (m q) 0) atTop (𝓝 (Real.exp (-t/Real.log 2))) := by
  have hz : (0:ℝ) ∈ Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hd : Tendsto (fun q : ℕ => (N q:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun q => (N q:ℝ)) (fun _ => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have h := Gauss.gauss_maximum_survival N m hN hm
  have he : Tendsto (fun q => Gauss.digitPGF (N q) 0 (m q) 0-Gauss.gaussMean (Gauss.digitPGF (N q) 0 (m q)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun q => (125:ℝ)/((N q:ℝ)+1)) _ (tendsto_const_nhds.div_atTop hd)
    filter_upwards [hN.eventually_ge_atTop 4] with q hq
    simpa using Gauss.iterate_sub_gaussMean_le (show 0 ≤ (125:ℝ)/((N q:ℝ)+1) by positivity)
      (Gauss.digitPGF_lip hq hz (m q)) 0 hz
  simpa using he.add h

theorem kept_limit {α t : ℝ} (hα : 0 ≤ α) (hhalf : α < 1/2) (N m : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hm : Tendsto (fun q => (m q:ℝ)/((N q:ℝ)+1)) atTop (𝓝 t))
    (htail : Tendsto (fun q => (3:ℝ)^(m q)/Real.sqrt ((q:ℝ)^α)) atTop (𝓝 0)) :
    Tendsto (fun q => wordFamilyMass q (kept (N q) (m q) ⌊(q:ℝ)^α⌋₊)) atTop
      (𝓝 (Real.exp (-t/Real.log 2))) := by
  let s := fun q => kept (N q) (m q) ⌊(q:ℝ)^α⌋₊
  have hg := fixedLength_power_wordFamily_tendsto hα hhalf s m
    (Eventually.of_forall (fun q w h => ((mem_digitWords _ _ _).mp (mem_filter.mp h).1).1))
    (Eventually.of_forall (fun q w h => ⟨fun b hb =>
      (((mem_digitWords _ _ _).mp (mem_filter.mp h).1).2 b hb).1,(mem_filter.mp h).2⟩))
  have hd : Tendsto (fun q => (∑ w ∈ s q, wordLengthMass w)-Gauss.digitPGF (N q) 0 (m q) 0) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ htail
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    exact lost_length _ _ (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < q by omega)) α)
  have h := (hg.add hd).add (point_survival_limit N m hN hm)
  simpa [s,sub_add_sub_cancel] using h

private theorem family_bounds (q m N B Q : ℕ) (hq : 2 ≤ q) :
    wordFamilyMass q (kept N m Q) ≤ prefixSurvival q m N ∧
    prefixSurvival q m N ≤ 1+wordFamilyMass q (kept N m Q)-wordFamilyMass q (kept B m Q) := by
  let A := (digitWords N m).biUnion (wordSample q)
  let S := (kept N m Q).biUnion (wordSample q)
  let T := (kept B m Q).biUnion (wordSample q)
  have sub : S ⊆ A := by
    intro a ha
    obtain ⟨w,hw,h⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨w,(mem_filter.mp hw).1,h⟩
  have hi : A ∩ T ⊆ S := by
    intro a h
    obtain ⟨w,hw,hwa⟩ := mem_biUnion.mp (mem_inter.mp h).1
    obtain ⟨v,hv,hva⟩ := mem_biUnion.mp (mem_inter.mp h).2
    have hwl := ((mem_digitWords _ _ _).mp hw).1
    have hvl := ((mem_digitWords _ _ _).mp (mem_filter.mp hv).1).1
    obtain ⟨t,ht⟩ := (mem_filter.mp hwa).2
    obtain ⟨u,hu⟩ := (mem_filter.mp hva).2
    have hwv : w = v := calc
      w = (digits a q).take m := by rw [←ht,←hwl]; simp
      _ = v := by rw [←hu,←hvl]; simp
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,hwv ▸ (mem_filter.mp hv).2⟩,hwa⟩
  have hu : A ∪ T ⊆ units q := by
    intro a ha
    rcases mem_union.mp ha with h|h
    all_goals obtain ⟨_,_,h'⟩ := mem_biUnion.mp h; exact (mem_filter.mp h').1
  have hh : A.card+T.card ≤ (units q).card+S.card := by
    rw [← card_union_add_card_inter A T]
    exact Nat.add_le_add (card_le_card hu) (card_le_card hi)
  have hpos : (0:ℝ) < (units q).card := by
    rw [units_card_eq_totient]
    exact Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  rw [prefix_eq_family]
  change (S.card:ℝ)/(units q).card ≤ (A.card:ℝ)/(units q).card ∧
    (A.card:ℝ)/(units q).card ≤ 1+(S.card:ℝ)/(units q).card-(T.card:ℝ)/(units q).card
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) hpos.le,?_⟩
  have hh' : (A.card:ℝ)+T.card ≤ (units q).card+S.card := by exact_mod_cast hh
  field_simp [hpos]
  linarith

/-- Transfer a one-sided maximum at growing time to actual uniform reduced
numerators; the only size hypotheses involve deterministic sequences. -/
theorem prefix_maximum_of_scale {α t : ℝ} (hα : 0 ≤ α) (hhalf : α < 1/2) (N m : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hm : Tendsto (fun q => (m q:ℝ)/((N q:ℝ)+1)) atTop (𝓝 t))
    (htail : Tendsto (fun q => (3:ℝ)^(m q)/Real.sqrt ((q:ℝ)^α)) atTop (𝓝 0)) :
    Tendsto (fun q => prefixSurvival q (m q) (N q)) atTop (𝓝 (Real.exp (-t/Real.log 2))) := by
  let B := fun q => (N q+1)^2
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono (f := N) (fun q => by dsimp [B]; nlinarith) hN
  have hd : Tendsto (fun q : ℕ => (N q:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun q => (N q:ℝ)) (fun _ => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have hmb : Tendsto (fun q => (m q:ℝ)/((B q:ℝ)+1)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ (hm.div_atTop hd)
    intro q
    rw [div_div]
    dsimp [B]
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
  have hk := kept_limit hα hhalf N m hN hm htail
  have hb := kept_limit hα hhalf B m hB hmb htail
  have hu := (tendsto_const_nhds (x := (1:ℝ)) |>.add hk).sub hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hk (by simpa using hu)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq
    exact (family_bounds q (m q) (N q) (B q) _ hq).1
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq
    exact (family_bounds q (m q) (N q) (B q) _ hq).2

/-- Unconditional logarithmic-scale maximum in a positive proportion of the
initial digit positions. Every denominator tends to infinity independently
of its prime factorization. -/
theorem fixed_denominator_prefix_maximum (c x : ℝ) (hc : 0<c)
    (hsmall : 4*c*Real.log 3<1) (hx : 0<x) :
    Tendsto (fun q : ℕ => prefixSurvival q ⌊c*Real.log (q:ℝ)⌋₊ ⌊x*Real.log (q:ℝ)⌋₊)
      atTop (𝓝 (Real.exp (-(c/x)/Real.log 2))) := by
  obtain ⟨hα,hh,hN,hm,hT⟩ := prefix_scale c x hc hsmall hx
  exact prefix_maximum_of_scale hα hh _ _ hN hm hT

end
end Dedekind
