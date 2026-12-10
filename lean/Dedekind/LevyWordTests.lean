import Dedekind.LevyCountCells

/-! # Fixed and denominator-stopped dictionaries for any bounded decreasing prefix test -/

open Finset MeasureTheory
open scoped Classical
namespace Dedekind.WordTest
open Continuant StoppedMaximum
open StoppedPGF (Family unitCell intervalMeasure finite_cell word_subset_unit stopped_measurable stopped_subset_unit fixed_disjoint)
noncomputable section

def fixed (h γ : ℝ) (B m : ℕ) (φ : List ℕ → ℝ) : ℝ :=
  ∑ w∈digitWords B m, φ w*(γ*volume.real (realWordCell w ∩ Set.Iic h))

def side (h γ : ℝ) (Q : ℕ) (φ : List ℕ → ℝ) : ℝ :=
  ∑ w∈admissibleWords Q, φ w*(γ*volume.real (realStoppedCell Q w ∩ Set.Iic h))

def density (D : Finset (List ℕ)) (C : Family) (φ : List ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ w ∈ D, (C w).indicator (fun _ => φ w) x

theorem density_of_mem {D : Finset (List ℕ)} {C : Family} (φ : List ℕ → ℝ)
    (hd : (D : Set (List ℕ)).PairwiseDisjoint C) {w : List ℕ} (hw : w ∈ D)
    {x : ℝ} (hx : x∈C w) : density D C φ x = φ w := by
  classical
  rw [density, sum_eq_single_of_mem w hw, Set.indicator_of_mem hx]
  intro v hv hvw
  exact Set.indicator_of_notMem (fun hxv => Set.disjoint_left.mp (hd hv hw hvw) hxv hx) _

theorem density_of_none {D : Finset (List ℕ)} {C : Family} (φ : List ℕ → ℝ) {x : ℝ}
    (h : ∀ w ∈ D, x∉C w) : density D C φ x = 0 :=
  sum_eq_zero fun w hw => Set.indicator_of_notMem (h w hw) _

theorem density_range {D : Finset (List ℕ)} {C : Family} (φ : List ℕ → ℝ)
    (hz : ∀ w, φ w ∈ Gauss.unitInterval) (hd : (D:Set (List ℕ)).PairwiseDisjoint C) (x : ℝ) :
    density D C φ x ∈ Gauss.unitInterval := by
  by_cases h : ∃ w∈D, x∈C w
  · obtain ⟨w,hw,hx⟩ := h
    rw [density_of_mem φ hd hw hx]
    exact hz w
  · push_neg at h
    rw [density_of_none φ h]
    simp [Gauss.unitInterval]

theorem density_integrable (μ : Measure ℝ) {D : Finset (List ℕ)} {C : Family} (φ : List ℕ → ℝ)
    (hm : ∀ w ∈ D, MeasurableSet (C w)) (hf : ∀ w ∈ D, μ (C w) ≠ ⊤) :
    Integrable (density D C φ) μ :=
  integrable_finset_sum _ fun w hw => (integrable_indicator_iff (hm w hw)).2 (integrableOn_const (hf w hw))

theorem density_integral (μ : Measure ℝ) {D : Finset (List ℕ)} {C : Family} (φ : List ℕ → ℝ)
    (hm : ∀ w ∈ D, MeasurableSet (C w)) (hf : ∀ w ∈ D, μ (C w) ≠ ⊤) :
    (∫ x, density D C φ x ∂μ) = ∑ w∈D, φ w*μ.real (C w) := by
  unfold density
  rw [integral_finset_sum _ (fun w hw => (integrable_indicator_iff (hm w hw)).2 (integrableOn_const (hf w hw)))]
  apply sum_congr rfl
  intro w hw
  rw [integral_indicator_const (φ w) (hm w hw),smul_eq_mul,mul_comm]

theorem fixed_integral (h : ℝ) (B m : ℕ) (φ : List ℕ → ℝ) :
    (∫ x, density (digitWords B m) realWordCell φ x ∂intervalMeasure h) = fixed h 1 B m φ := by
  rw [density_integral (D:=digitWords B m) (C:=realWordCell) _ _ (fun _ _ => measurableSet_Ioc)
    (fun _ hw => finite_cell h (word_subset_unit (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)))]
  simp [fixed,intervalMeasure,measureReal_restrict_apply' measurableSet_Iic]

theorem side_integral (h : ℝ) (Q : ℕ) (φ : List ℕ → ℝ) :
    (∫ x, density (admissibleWords Q) (realStoppedCell Q) φ x ∂intervalMeasure h) = side h 1 Q φ := by
  rw [density_integral _ _ (fun w _ => stopped_measurable Q w)
    (fun w hw => finite_cell h (stopped_subset_unit hw))]
  simp [side,intervalMeasure,measureReal_restrict_apply' measurableSet_Iic]

theorem fixed_scaled (h γ : ℝ) (B m : ℕ) (φ : List ℕ → ℝ) :
    fixed h γ B m φ = γ*fixed h 1 B m φ := by
  unfold fixed
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem side_scaled (h γ : ℝ) (Q : ℕ) (φ : List ℕ → ℝ) :
    side h γ Q φ = γ*side h 1 Q φ := by
  unfold side
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring


private def oneOn (A : Set ℝ) : ℝ → ℝ := A.indicator (fun _ => 1)

private theorem oneOn_nonneg (A : Set ℝ) (x : ℝ) : 0 ≤ oneOn A x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem oneOn_integrable (h : ℝ) {A : Set ℝ} (ha : MeasurableSet A) (hu : A⊆unitCell) :
    Integrable (oneOn A) (intervalMeasure h) :=
  (integrable_indicator_iff ha).mpr (integrableOn_const (finite_cell h hu))

private theorem oneOn_integral_le (h : ℝ) {A : Set ℝ} (ha : MeasurableSet A) (hu : A⊆unitCell) :
    (∫ x, oneOn A x ∂intervalMeasure h) ≤ volume.real A := by
  rw [oneOn,integral_indicator_const 1 ha,smul_eq_mul,mul_one,intervalMeasure,
    measureReal_restrict_apply' measurableSet_Iic]
  exact measureReal_mono Set.inter_subset_left (measure_ne_top_of_subset hu (by simp))

private theorem comparable {v w : List ℕ} (hv : ∀ b∈v, 0<b) (hw : ∀ b∈w,0<b)
    {x : ℝ} (hxv : x∈realWordCell v) (hxw : x∈realWordCell w) : v <+: w ∨ w <+: v := by
  by_contra! ha
  exact Set.disjoint_left.mp (realWordCell_disjoint_of_incomparable hv hw ha.1 ha.2) hxv hxw

private theorem prefix_stopped {v w : List ℕ} {Q : ℕ} (hv : v∈admissibleWords Q)
    (hw : w∈admissibleWords Q) {x : ℝ} (hxv : x∈realWordCell v) (hxw : x∈realStoppedCell Q w) :
    v <+: w := by
  rcases comparable (mem_admissibleWords.mp hv).1 (mem_admissibleWords.mp hw).1 hxv hxw.1 with h | ⟨u,he⟩
  · exact h
  · cases u with
    | nil => simp [←he]
    | cons b u =>
      have hp : w++[b] <+: v := ⟨u,by simpa using he⟩
      have hc : w++[b]∈admissibleChildren Q w := mem_filter.mpr
        ⟨mem_admissibleWords_of_prefix hp hv,b,rfl⟩
      have hm := realWordCell_subset_of_prefix hp (mem_admissibleWords.mp hv).1 hxv
      exact (hxw.2 (Set.mem_iUnion.mpr ⟨w++[b],Set.mem_iUnion.mpr ⟨hc,hm⟩⟩)).elim

private theorem lower_point {Q : ℕ} (hQ : 1 ≤ Q) (B m : ℕ) {φ : List ℕ → ℝ}
    (hz : ∀ w, φ w∈Gauss.unitInterval) (hpreφ : ∀ {v w : List ℕ}, v <+: w → φ w≤φ v) (x : ℝ) :
    density (digitWords B m) realWordCell φ x ≤ density (admissibleWords Q) (realStoppedCell Q) φ x +
      oneOn (cylinders (slow Q B m)) x := by
  have hd := fixed_disjoint B m
  have hs := realStoppedCells_disjoint (admissibleWords Q) Subset.rfl
  have hs0 := (density_range φ hz hs x).1
  have he0 := oneOn_nonneg (cylinders (slow Q B m)) x
  by_cases hh : ∃ v∈digitWords B m, x∈realWordCell v
  · obtain ⟨v,hv,hxv⟩ := hh
    rw [density_of_mem φ hd hv hxv]
    have hp : ∀ b∈v,0<b := fun b hb => ((mem_digitWords _ _ _).mp hv).2 b hb |>.1
    by_cases hk : K v ≤ Q
    · have hc : x∈cylinders (slow Q B m) :=
        Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hv,hk⟩,hxv⟩⟩
      rw [oneOn, Set.indicator_of_mem hc]
      linarith [(hz v).2]
    · have hui : x∈unitCell := word_subset_unit hp hxv
      change x∈Set.Ioc (0:ℝ) 1 at hui
      rw [←realStoppedWords_cover Q hQ] at hui
      obtain ⟨w,hh⟩ := Set.mem_iUnion.mp hui
      obtain ⟨hw,hxw⟩ := Set.mem_iUnion.mp hh
      have hpre := (comparable hp (mem_admissibleWords.mp hw).1 hxv hxw.1).resolve_left
        (fun pr => hk (mem_admissibleWords.mp (mem_admissibleWords_of_prefix pr hw)).2)
      exact (hpreφ hpre).trans (by
        rw [density_of_mem φ hs hw hxw]; linarith)
  · push_neg at hh
    rw [density_of_none φ hh]
    linarith

private theorem upper_point (Q B m : ℕ) {φ : List ℕ → ℝ} (hz : ∀ w, φ w∈Gauss.unitInterval) (hpreφ : ∀ {v w : List ℕ}, v <+: w → φ w≤φ v) (x : ℝ) :
    density (admissibleWords Q) (realStoppedCell Q) φ x ≤ density (digitWords B m) realWordCell φ x +
      oneOn (unitCell \ cylinders (digitWords B m)) x + oneOn (cylinders (fast Q B m)) x := by
  have hd := fixed_disjoint B m
  have hs := realStoppedCells_disjoint (admissibleWords Q) Subset.rfl
  have hd0 := (density_range φ hz hd x).1
  have hM := oneOn_nonneg (unitCell \ cylinders (digitWords B m)) x
  have hF := oneOn_nonneg (cylinders (fast Q B m)) x
  by_cases hh : ∃ w∈admissibleWords Q, x∈realStoppedCell Q w
  · obtain ⟨w,hw,hxw⟩ := hh
    rw [density_of_mem φ hs hw hxw]
    have hunit := stopped_subset_unit hw hxw
    have hmax := (hz w).2
    by_cases ht : x∈cylinders (digitWords B m)
    · obtain ⟨v,hv⟩ := Set.mem_iUnion.mp ht
      obtain ⟨hv,hxv⟩ := Set.mem_iUnion.mp hv
      have hp : ∀ b∈v,0<b := fun b hb => ((mem_digitWords _ _ _).mp hv).2 b hb |>.1
      by_cases hk : Q < K v
      · have hmem : x∈cylinders (fast Q B m) :=
          Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hv,hk⟩,hxv⟩⟩
        have hg : oneOn (cylinders (fast Q B m)) x = 1 := Set.indicator_of_mem hmem _
        rw [hg]
        linarith
      · have hpre := prefix_stopped (mem_admissibleWords.mpr ⟨hp,by omega⟩) hw hxv hxw
        rw [density_of_mem φ hd hv hxv]
        linarith [hpreφ hpre]
    · have he : x∈unitCell \ cylinders (digitWords B m) := ⟨hunit,ht⟩
      rw [oneOn,Set.indicator_of_mem he]
      linarith
  · push_neg at hh
    rw [density_of_none φ hh]
    linarith

private theorem meas_cyl (D : Finset (List ℕ)) : MeasurableSet (cylinders D) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

private theorem integrable_fixed (h : ℝ) (B m : ℕ) (φ : List ℕ → ℝ) :
    Integrable (density (digitWords B m) realWordCell φ) (intervalMeasure h) :=
  density_integrable _ _ (fun _ _ => measurableSet_Ioc)
    (fun _ hw => finite_cell h (word_subset_unit (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)))

private theorem integrable_side (h : ℝ) (Q : ℕ) (φ : List ℕ → ℝ) :
    Integrable (density (admissibleWords Q) (realStoppedCell Q) φ) (intervalMeasure h) :=
  density_integrable _ _ (fun w _ => stopped_measurable Q w)
    (fun _ hw => finite_cell h (stopped_subset_unit hw))

theorem lower_comparison (h : ℝ) {Q : ℕ} (hQ : 1≤Q) (B m : ℕ) {φ : List ℕ → ℝ}
    (hz : ∀ w, φ w∈Gauss.unitInterval) (hpreφ : ∀ {v w : List ℕ}, v <+: w → φ w≤φ v) :
    fixed h 1 B m φ-(∑ w∈slow Q B m,wordMass 0 w) ≤ side h 1 Q φ := by
  have hsub := cylinders_sub (s:=slow Q B m) (filter_subset ..)
  have haux := oneOn_integrable h (meas_cyl _) hsub
  have hu := integral_mono (integrable_fixed h B m φ) ((integrable_side h Q φ).add haux)
    (lower_point hQ B m hz hpreφ)
  rw [integral_add' (integrable_side h Q φ) haux,fixed_integral,side_integral] at hu
  have hh := oneOn_integral_le h (meas_cyl _) hsub
  rw [volume_cylinders (s:=slow Q B m) (filter_subset ..)] at hh
  linarith

theorem upper_comparison (h : ℝ) (Q B m : ℕ) {φ : List ℕ → ℝ} (hz : ∀ w, φ w∈Gauss.unitInterval) (hpreφ : ∀ {v w : List ℕ}, v <+: w → φ w≤φ v) :
    side h 1 Q φ ≤ fixed h 1 B m φ + (1-volume.real (cylinders (digitWords B m)))+
      ∑ w∈fast Q B m,wordMass 0 w := by
  have hD := cylinders_sub (s:=digitWords B m) Subset.rfl
  have hF := cylinders_sub (s:=fast Q B m) (filter_subset ..)
  have hM : unitCell \ cylinders (digitWords B m) ⊆ unitCell := Set.diff_subset
  have ha := oneOn_integrable h (measurableSet_Ioc.diff (meas_cyl _)) hM
  have hb := oneOn_integrable h (meas_cyl _) hF
  have hf := integrable_fixed h B m φ
  have hu := integral_mono (integrable_side h Q φ) ((hf.add ha).add hb) (upper_point Q B m hz hpreφ)
  rw [integral_add' (hf.add ha) hb,integral_add' hf ha,side_integral,fixed_integral] at hu
  have hm := oneOn_integral_le h (measurableSet_Ioc.diff (meas_cyl _)) hM
  have hh := oneOn_integral_le h (meas_cyl _) hF
  rw [measureReal_diff hD (meas_cyl _) (by simp : volume unitCell ≠ ⊤)] at hm
  have hunit : volume.real unitCell = 1 := by simp [unitCell]
  rw [hunit] at hm
  rw [volume_cylinders (s:=fast Q B m) (filter_subset ..)] at hh
  linarith


end
end Dedekind.WordTest
