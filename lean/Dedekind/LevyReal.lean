import Dedekind.LevyCylinder

/-! # Convergence in measure for the actual forward real Euclidean algorithm -/

open Filter Set MeasureTheory
open scoped Topology
namespace Dedekind.Levy

open Continuant
noncomputable section

/-- Iterate the forward continued-fraction algorithm, beginning with `⌊1/x⌋`. -/
def forwardPrefix : ℕ → ℝ → List ℕ
  | 0, _ => []
  | m+1, x => let b := ⌊1/x⌋₊
              b :: forwardPrefix m (1/x-(b:ℝ))

theorem forwardPrefix_data (m : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hi : Irrational x) :
    (forwardPrefix m x).length = m ∧ (∀ b ∈ forwardPrefix m x, 0 < b) ∧
      (wordEndpoints (forwardPrefix m x)).1 < x ∧ x < (wordEndpoints (forwardPrefix m x)).2 := by
  induction m generalizing x with
  | zero => simpa [forwardPrefix,wordEndpoints] using And.intro h0 h1
  | succ m ih =>
    let b := ⌊1/x⌋₊
    let y := 1/x-(b:ℝ)
    have hb : 0 < b := Nat.floor_pos.mpr ((one_le_div h0).mpr h1.le)
    have hbR : (0:ℝ) < b := Nat.cast_pos.mpr hb
    have hir : Irrational y := by
      change Irrational (1/x-(b:ℝ))
      rw [irrational_sub_natCast_iff,one_div,irrational_inv_iff]
      exact hi
    have hy0 : 0 < y := lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (by positivity))) hir.ne_zero.symm
    have hy1 : y < 1 := by
      have ht := Nat.lt_floor_add_one (1/x)
      dsimp [y,b]
      linarith
    obtain ⟨hl,hp,hlx,hux⟩ := ih hy0 hy1 hir
    let w := forwardPrefix m y
    have hr := wordEndpoints_bounds w hp
    have hxy : x = 1/((b:ℝ)+y) := by dsimp [y]; field_simp; ring
    change (b::w).length = m+1 ∧ (∀ k ∈ b::w, 0 < k) ∧
      (wordEndpoints (b::w)).1 < x ∧ x < (wordEndpoints (b::w)).2
    refine ⟨by simpa [w] using hl, ?_, ?_, ?_⟩
    · simpa using And.intro hb hp
    · rw [hxy]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith : (b:ℝ)+y < b+(wordEndpoints w).2)
    · rw [hxy]
      exact one_div_lt_one_div_of_lt (by linarith [hr.1])
        (by linarith : (b:ℝ)+(wordEndpoints w).1 < b+y)

/-- The normalized log denominator after `m` genuine forward Gauss digits. -/
def logDenominator (m : ℕ) (x : ℝ) : ℝ := Real.log (K (forwardPrefix m x))/(m:ℝ)

theorem logDenominator_tendstoInMeasure_center :
    TendstoInMeasure (volume.restrict (Ioo (0:ℝ) 1)) logDenominator atTop (fun _ => center) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hfinite (m : ℕ) : volume (deviationSet m center ε) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)
    apply measure_mono
    intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    have hr := wordEndpoints_bounds w.val w.property.2.1
    exact ⟨hr.1.trans_lt hw.1, hw.2.trans hr.2.2⟩
  have hlim : Tendsto (fun m => volume (deviationSet m center ε)) atTop (𝓝 0) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (deviationSet_volume_tendsto_center hε)
    simpa only [Function.comp_def,Real.toNNReal_zero, ENNReal.ofReal_zero, Measure.real,
      ENNReal.ofReal_toReal (hfinite _)] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le')
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Measure.restrict_apply' measurableSet_Ioo]
  let E := {x : ℝ | ε ≤ dist (logDenominator m x) center}
  let R := Set.range ((↑) : ℚ → ℝ)
  have hrat : volume R = 0 := (Set.countable_range _).measure_zero _
  have hsub : E ∩ Ioo 0 1 ⊆ deviationSet m center ε ∪ R := by
    rintro x ⟨he,hx⟩
    by_cases hr : Irrational x
    · left
      have h := forwardPrefix_data m hx.1 hx.2 hr
      have hpos : (0:ℝ) < m := by exact_mod_cast hm
      have he' : ε*m ≤ |Real.log (K (forwardPrefix m x))-m*center| := by
        change ε ≤ |Real.log (K (forwardPrefix m x))/(m:ℝ)-center| at he
        have hdiv (z : ℝ) : z/m-center = (z-m*center)/m := by field_simp
        rw [hdiv, abs_div, abs_of_pos hpos] at he
        exact (le_div_iff₀ hpos).mp he
      exact mem_iUnion.mpr ⟨⟨forwardPrefix m x,h.1,h.2.1,he'⟩,h.2.2.1,h.2.2.2.le⟩
    · exact Or.inr (not_not.mp hr)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hrat,add_zero]))

end
end Dedekind.Levy
