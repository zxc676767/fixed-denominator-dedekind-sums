import Dedekind.LevyCountFixed

/-! # Integrating bounded count tests on finite partitions of the real interval -/

open Finset MeasureTheory
open scoped Classical
namespace Dedekind.StoppedPGF
noncomputable section

abbrev Family := List ℕ → Set ℝ
abbrev unitCell := Set.Ioc (0:ℝ) 1

def density (D : Finset (List ℕ)) (C : Family) (N : ℕ) (z x : ℝ) : ℝ :=
  ∑ w ∈ D, (C w).indicator (fun _ => mark N z w) x

theorem density_of_mem {D : Finset (List ℕ)} {C : Family} (N : ℕ) (z : ℝ)
    (hd : (D : Set (List ℕ)).PairwiseDisjoint C) {w : List ℕ} (hw : w ∈ D)
    {x : ℝ} (hx : x∈C w) : density D C N z x = mark N z w := by
  classical
  rw [density, sum_eq_single_of_mem w hw, Set.indicator_of_mem hx]
  intro v hv hvw
  exact Set.indicator_of_notMem (fun hxv => Set.disjoint_left.mp (hd hv hw hvw) hxv hx) _

theorem density_of_none {D : Finset (List ℕ)} {C : Family} (N : ℕ) (z : ℝ) {x : ℝ}
    (h : ∀ w ∈ D, x∉C w) : density D C N z x = 0 :=
  sum_eq_zero fun w hw => Set.indicator_of_notMem (h w hw) _

theorem density_range {D : Finset (List ℕ)} {C : Family} (N : ℕ) {z : ℝ}
    (hz : z ∈ Gauss.unitInterval) (hd : (D:Set (List ℕ)).PairwiseDisjoint C) (x : ℝ) :
    density D C N z x ∈ Gauss.unitInterval := by
  by_cases h : ∃ w∈D, x∈C w
  · obtain ⟨w,hw,hx⟩ := h
    rw [density_of_mem N z hd hw hx]
    exact mark_range N hz w
  · push_neg at h
    rw [density_of_none N z h]
    simp [Gauss.unitInterval]

theorem density_integrable (μ : Measure ℝ) {D : Finset (List ℕ)} {C : Family} (N : ℕ) (z : ℝ)
    (hm : ∀ w ∈ D, MeasurableSet (C w)) (hf : ∀ w ∈ D, μ (C w) ≠ ⊤) :
    Integrable (density D C N z) μ :=
  integrable_finset_sum _ fun w hw => (integrable_indicator_iff (hm w hw)).2 (integrableOn_const (hf w hw))

theorem density_integral (μ : Measure ℝ) {D : Finset (List ℕ)} {C : Family} (N : ℕ) (z : ℝ)
    (hm : ∀ w ∈ D, MeasurableSet (C w)) (hf : ∀ w ∈ D, μ (C w) ≠ ⊤) :
    (∫ x, density D C N z x ∂μ) = ∑ w∈D, mark N z w*μ.real (C w) := by
  unfold density
  rw [integral_finset_sum _ (fun w hw => (integrable_indicator_iff (hm w hw)).2 (integrableOn_const (hf w hw)))]
  apply sum_congr rfl
  intro w hw
  rw [integral_indicator_const (mark N z w) (hm w hw),smul_eq_mul,mul_comm]

def intervalMeasure (h : ℝ) : Measure ℝ := volume.restrict (Set.Iic h)

theorem finite_cell (h : ℝ) {s : Set ℝ} (hs : s⊆unitCell) : intervalMeasure h s ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ne_top_of_subset hs (by simp : volume unitCell ≠ ⊤))
    (Measure.restrict_le_self s)

theorem word_subset_unit {w : List ℕ} (hw : ∀ b∈w,0<b) : realWordCell w ⊆ unitCell := by
  intro x hx
  have hr := wordEndpoints_bounds w hw
  exact ⟨hr.1.trans_lt hx.1,hx.2.trans hr.2.2⟩

theorem stopped_measurable (Q : ℕ) (w : List ℕ) : MeasurableSet (realStoppedCell Q w) :=
  measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc)

theorem stopped_subset_unit {Q : ℕ} {w : List ℕ} (hw : w∈admissibleWords Q) :
    realStoppedCell Q w ⊆ unitCell :=
  Set.diff_subset.trans (word_subset_unit (mem_admissibleWords.mp hw).1)

theorem fixed_disjoint (B m : ℕ) : (digitWords B m : Set (List ℕ)).PairwiseDisjoint realWordCell :=
  realWordCells_fixed_disjoint _ (fun _ hw => ((mem_digitWords _ _ _).mp hw).1)
    (fun _ hw b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)

theorem fixed_integral (h : ℝ) (B N m : ℕ) (z : ℝ) :
    (∫ x, density (digitWords B m) realWordCell N z x ∂intervalMeasure h) = fixed h 1 B N m z := by
  rw [density_integral (D:=digitWords B m) (C:=realWordCell) _ _ _ (fun _ _ => measurableSet_Ioc)
    (fun _ hw => finite_cell h (word_subset_unit (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)))]
  simp [fixed,intervalMeasure,measureReal_restrict_apply' measurableSet_Iic]

theorem side_integral (h : ℝ) (Q N : ℕ) (z : ℝ) :
    (∫ x, density (admissibleWords Q) (realStoppedCell Q) N z x ∂intervalMeasure h) = side h 1 Q N z := by
  rw [density_integral _ _ _ (fun w _ => stopped_measurable Q w)
    (fun w hw => finite_cell h (stopped_subset_unit hw))]
  simp [side,mark,intervalMeasure,measureReal_restrict_apply' measurableSet_Iic]

theorem fixed_scaled (h γ : ℝ) (B N m : ℕ) (z : ℝ) :
    fixed h γ B N m z = γ*fixed h 1 B N m z := by
  unfold fixed
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem side_scaled (h γ : ℝ) (Q N : ℕ) (z : ℝ) :
    side h γ Q N z = γ*side h 1 Q N z := by
  unfold side
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end Dedekind.StoppedPGF
