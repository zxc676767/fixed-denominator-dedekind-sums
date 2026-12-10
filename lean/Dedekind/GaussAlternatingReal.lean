import Dedekind.GaussAlternatingMaximum
import Dedekind.LevyReal

/-! # Small alternating jumps for the actual forward continued-fraction map -/

open Filter Finset MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace Dedekind.GaussAlternating
noncomputable section

abbrev PositiveWord (m : ℕ) := {w : List ℕ // w.length=m ∧ ∀ b∈w, 0<b}

/-- All cylinders at once, with an arbitrary initial Gauss branch parameter. -/
theorem countable_second (B m : ℕ) {r : ℝ} (hr : r∈Gauss.unitInterval) :
    let f := fun w : PositiveWord m => wordMass r w.val*(pathMax B 0 w.val)^2
    Summable f ∧ (∑' w, f w) ≤ 60000000*(m:ℝ)*B := by
  let e : PositiveWord m ↪ List ℕ := Function.Embedding.subtype _
  let f := fun w : PositiveWord m => wordMass r w.val*(pathMax B 0 w.val)^2
  have hfin (s : Finset (PositiveWord m)) : ∑ w∈s, f w ≤ 60000000*(m:ℝ)*B := by
    have hh (w : List ℕ) (hw : w∈s.map e) : w.length=m ∧ ∀ b∈w, 0<b := by
      obtain ⟨z,_,rfl⟩ := mem_map.mp hw
      exact z.property
    calc
      _ = ∑ w∈s.map e, wordMass r w*(pathMax B 0 w)^2 := (sum_map s e _).symm
      _ ≤ _ := maximal_second B m hr _ (fun w h => (hh w h).1) (fun w h => (hh w h).2)
  have hn (w : PositiveWord m) : 0≤f w := mul_nonneg (Levy.positive_wordMass hr _ w.property.2) (sq_nonneg _)
  have hs := summable_of_sum_le hn hfin
  exact ⟨hs,hs.tsum_le_of_sum_le hfin⟩

/-- Markov's inequality on any finite collection of exceptional Gaussian
cylinders. The exceptional prefix may depend on the word. -/
theorem finite_maximal_tail (B m : ℕ) {r t : ℝ} (hr : r∈Gauss.unitInterval) (ht : 0≤t)
    (S : Finset (List ℕ)) (hl : ∀ w∈S, w.length=m) (hp : ∀ w∈S, ∀ b∈w, 0<b)
    (hbad : ∀ w∈S, ∃ j ≤ m, t≤|signed B (w.take j)|) :
    (∑ w∈S, wordMass r w)*t^2 ≤ 60000000*(m:ℝ)*B := by
  rw [sum_mul]
  refine le_trans (sum_le_sum fun w hw => ?_) (maximal_second B m hr S hl hp)
  apply mul_le_mul_of_nonneg_left _ (Levy.positive_wordMass hr _ (hp w hw))
  obtain ⟨j,hj,hh⟩ := hbad w hw
  have h := (pathMax_le_iff B w 0 _).mp le_rfl j ((hl w hw).symm ▸ hj)
  rw [zero_add] at h
  have := hh.trans h
  gcongr

/-- Lebesgue expectation on the unit interval for the forward Euclidean
algorithm itself. Rational inputs have measure zero. -/
theorem forward_maximal_second (B m : ℕ) :
    (∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal ((pathMax B 0 (Levy.forwardPrefix m x))^2)) ≤
      ENNReal.ofReal (60000000*(m:ℝ)*B) := by
  let I := Ioo (0:ℝ) 1
  let P := PositiveWord m
  let D := fun w : P => realWordCell w.val
  let A := fun w : P => ENNReal.ofReal ((pathMax B 0 w.val)^2)
  let F := fun w : P => (D w).indicator (fun _ => A w)
  have hmeas (w : P) : MeasurableSet (D w) := measurableSet_Ioc
  have hm (w : P) : Measurable (F w) := measurable_const.indicator (hmeas w)
  have h0 : (0:ℝ)∈Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hn (w : P) : 0≤wordMass 0 w.val := Levy.positive_wordMass h0 _ w.property.2
  have hw (w : P) : volume (D w) = ENNReal.ofReal (wordMass 0 w.val) := by
    have hf : volume (D w) ≠ ⊤ := by simp [D,realWordCell, Real.volume_Ioc]
    have hh : (volume (D w)).toReal = wordMass 0 w.val := by
      simpa only [wordLengthMass,wordMass_zero] using realWordCell_volume w.val w.property.2
    rw [←hh,ENNReal.ofReal_toReal hf]
  have hc (w : P) : ∫⁻ z, F w z ∂volume =
      ENNReal.ofReal (wordMass 0 w.val*(pathMax B 0 w.val)^2) := by
    rw [show (∫⁻ z, F w z ∂volume) = A w*volume (D w) from lintegral_indicator_const (hmeas w) (A w),
      hw,ENNReal.ofReal_mul (hn w),mul_comm]
  have hR : ∀ᵐ x : ℝ ∂volume, Irrational x := by
    apply ae_iff.mpr
    simpa only [Irrational,not_not] using (Set.countable_range ((↑):ℚ→ℝ)).measure_zero volume
  have hpoint : ∀ᵐ x ∂volume.restrict I, ENNReal.ofReal ((pathMax B 0 (Levy.forwardPrefix m x))^2)
      ≤ ∑' w : P, F w x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Ioo),
      ae_restrict_of_ae hR] with x hx hir
    obtain ⟨hl,hp,hlx,hux⟩ := Levy.forwardPrefix_data m hx.1 hx.2 hir
    let w : P := ⟨Levy.forwardPrefix m x,hl,hp⟩
    have hd : x∈D w := ⟨hlx,hux.le⟩
    have h := ENNReal.le_tsum (f:=fun w : P => F w x) w
    simpa only [F,Set.indicator_of_mem hd,A,w] using h
  obtain ⟨hs,hsum⟩ := countable_second B m h0
  calc
    _ ≤ ∫⁻ x in I, ∑' w : P, F w x := lintegral_mono_ae hpoint
    _ ≤ ∫⁻ x, ∑' w : P, F w x ∂volume := setLIntegral_le_lintegral _ _
    _ = ∑' w : P, ENNReal.ofReal (wordMass 0 w.val*(pathMax B 0 w.val)^2) := by
      rw [lintegral_tsum (fun i => (hm i).aemeasurable)]; exact tsum_congr hc
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun w : P => mul_nonneg (hn w) (sq_nonneg _)) hs).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

end
end Dedekind.GaussAlternating
