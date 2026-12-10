import Dedekind.GaussAlternatingReal
import Dedekind.ExceedanceSplit

/-! # First alternating crossings and domination on the reduced rational grid -/

open Finset Filter MeasureTheory Set
open scoped Classical ENNReal

namespace Dedekind.GaussAlternating
open Continuant
noncomputable section

def crossings (Q B : ℕ) (t : ℝ) : Finset (List ℕ) := (admissibleWords Q).filter fun w =>
  t < |signed B w| ∧ ∀ v, v <+: w → v≠w → |signed B v|≤t

theorem first_crossing {Q B : ℕ} {t : ℝ} {v : List ℕ}
    (hv : v∈admissibleWords Q) (hh : t < |signed B v|) :
    ∃ w∈crossings Q B t, w <+: v := by
  let S := (admissibleWords Q).filter fun w => w <+: v ∧ t < |signed B w|
  have hn : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,List.prefix_refl _,hh⟩⟩
  obtain ⟨w,hw,hmin⟩ := exists_min_image S List.length hn
  obtain ⟨ha,hp,hbig⟩ := mem_filter.mp hw
  refine ⟨w,mem_filter.mpr ⟨ha,hbig,?_⟩,hp⟩
  intro z hz hne
  by_contra! h
  have hh' := hmin z (mem_filter.mpr ⟨mem_admissibleWords_of_prefix hz ha,hz.trans hp,h⟩)
  exact hne (hz.eq_of_length (le_antisymm hz.length_le hh'))

theorem crossing_mass {Q B m : ℕ} {t : ℝ} (ht : 0≤t)
    (hlen : ∀ w∈admissibleWords Q, w.length ≤ m) :
    (∑ w∈crossings Q B t, wordMass 0 w)*t^2 ≤ 60000000*(m:ℝ)*B := by
  let S := crossings Q B t
  let U := ⋃ w∈S, realWordCell w
  have had (w : List ℕ) (hw : w∈S) : w∈admissibleWords Q := (mem_filter.mp hw).1
  have hp (w : List ℕ) (hw : w∈S) : ∀ b∈w, 0<b := (mem_admissibleWords.mp (had w hw)).1
  have hn {w z : List ℕ} (hw : w∈S) (hz : z∈S) (hne : w≠z) : ¬w <+: z := by
    intro h
    exact (not_le_of_gt (mem_filter.mp hw).2.1) ((mem_filter.mp hz).2.2 w h hne)
  have hd : (S : Set (List ℕ)).PairwiseDisjoint realWordCell := by
    intro w hw z hz hne
    exact realWordCell_disjoint_of_incomparable (hp w hw) (hp z hz) (hn hw hz hne) (hn hz hw hne.symm)
  have hvol : volume.real U = ∑ w∈S, wordMass 0 w := by
    rw [show U=⋃ w∈S,realWordCell w from rfl,measureReal_biUnion_finset hd
      (fun _ _ => measurableSet_Ioc) (fun _ _ => by simp [realWordCell,Real.volume_Ioc])]
    exact sum_congr rfl (fun w hw => by simpa only [wordLengthMass,wordMass_zero] using realWordCell_volume w (hp w hw))
  have hsub : U ⊆ Ioc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨w,hw,hx⟩ := (show ∃ w∈S, x∈realWordCell w by simpa [U] using hx)
    exact realWordCell_subset_of_prefix (w:=[]) List.nil_prefix (hp w hw) hx
  have hf : volume U ≠ ⊤ := measure_ne_top_of_subset hsub (by simp)
  have hm : MeasurableSet U := Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc)
  have hR : ∀ᵐ x : ℝ ∂volume, Irrational x := by
    apply ae_iff.mpr
    simpa only [Irrational,not_not] using (Set.countable_range ((↑):ℚ→ℝ)).measure_zero volume
  let P := fun x => ENNReal.ofReal ((pathMax B 0 (Levy.forwardPrefix m x))^2)
  have hlo : ∫⁻ x in Ioo (0:ℝ) 1, U.indicator (fun _ => ENNReal.ofReal (t^2)) x ≤
      ∫⁻ x in Ioo (0:ℝ) 1, P x := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo),
      ae_restrict_of_ae hR] with x hx hir
    by_cases hU : x∈U
    · rw [Set.indicator_of_mem hU]
      obtain ⟨w,hw,hwx⟩ := (show ∃ w∈S, x∈realWordCell w by simpa [U] using hU)
      let v := Levy.forwardPrefix m x
      obtain ⟨hl,hpos,hx₁,hx₂⟩ := Levy.forwardPrefix_data m hx.1 hx.2 hir
      have hwv : w <+: v := by
        by_contra h
        have hother : ¬v <+: w := by
          intro hpre
          have he : v=w := hpre.eq_of_length (le_antisymm hpre.length_le (hl.symm ▸ hlen w (had w hw)))
          exact h (he ▸ List.prefix_refl _)
        exact Set.disjoint_left.mp (realWordCell_disjoint_of_incomparable (hp w hw) hpos h hother) hwx
          ⟨hx₁,hx₂.le⟩
      have hz := (pathMax_le_iff B v 0 _).mp le_rfl _ hwv.length_le
      obtain ⟨a,he⟩ := hwv
      have he' : v.take w.length=w := by rw [←he]; simp
      rw [he',zero_add] at hz
      have hbig := (mem_filter.mp hw).2.1.le.trans hz
      apply ENNReal.ofReal_le_ofReal
      change t^2 ≤ (pathMax B 0 v)^2
      gcongr
    · simp [Set.indicator_of_notMem hU]
  have hmeasure : volume.restrict (Ioo (0:ℝ) 1) U = volume U := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_apply hm,Set.inter_eq_left.mpr hsub]
  rw [lintegral_indicator_const hm, hmeasure] at hlo
  have hupper := hlo.trans (forward_maximal_second B m)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg t),ENNReal.toReal_ofReal (by positivity)] at hreal
  change t^2*volume.real U≤_ at hreal
  simpa only [hvol,mul_comm (t^2)] using hreal

def crossingSample (q B : ℕ) (t : ℝ) : Finset ℕ :=
  (crossings q.sqrt B t).biUnion (wordSample q)

theorem crossingSample_sub (q B : ℕ) (t : ℝ) : crossingSample q B t ⊆ units q := by
  intro a ha
  obtain ⟨_,_,h⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp h).1

theorem crossing_sample_bound {q m : ℕ} (hq : 2≤q) (B : ℕ) {t : ℝ} (ht : 0≤t)
    (hlen : ∀ w∈admissibleWords q.sqrt, w.length ≤ m) :
    ((crossingSample q B t).card:ℝ)/(units q).card*t^2 ≤
      (1+6*(4:ℝ)^q.primeFactors.card)*(60000000*(m:ℝ)*B) := by
  let F := crossings q.sqrt B t
  let D := ((units q).card:ℝ)
  let C := 1+6*(4:ℝ)^q.primeFactors.card
  have hc : ((crossingSample q B t).card:ℝ) ≤ ∑ w∈F, ((wordSample q w).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s:=F) (t:=wordSample q)
  have hμ : ((crossingSample q B t).card:ℝ)/D ≤ C*∑ w∈F,wordMass 0 w := by
    calc
      _ ≤ (∑ w∈F,((wordSample q w).card:ℝ))/D := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
      _ = _ := Finset.sum_div ..
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro w hw
        obtain ⟨hp,hK⟩ := mem_admissibleWords.mp (mem_filter.mp hw).1
        exact ExceedanceTree.cylinder_grid_domination hq hp hK
  refine (mul_le_mul_of_nonneg_right hμ (sq_nonneg t)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (crossing_mass ht hlen) (by dsimp [C]; positivity)

end
end Dedekind.GaussAlternating
