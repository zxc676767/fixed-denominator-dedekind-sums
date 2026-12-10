import Dedekind.BarkanExact
import Dedekind.Moment

/-! # Barkan's bound for the reduced numerator sample -/

open Filter
open scoped Topology

namespace Dedekind

/-- The uniform error holds at every point in the manuscript's numerator sample. -/
theorem normalized_alternating_bound_units {N a : ℕ} (hN : 2 ≤ N)
    (ha : a ∈ units N) :
    |normalizedSum a N - (alternating (digits a N) : ℝ)| ≤ 3 := by
  obtain ⟨hsmall, hcop⟩ := Finset.mem_filter.mp ha
  have hpos : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    have hone : N = 1 := by simpa [hz] using hcop
    omega
  exact normalized_alternating_bound hpos (Finset.mem_range.mp hsmall) hcop

/-- Discharges the Barkan--Hickerson--Knuth input of the existing moment theorem. -/
theorem alternationBound_proved : AlternationBound := by
  intro N a hN ha
  exact (normalized_alternating_bound_units hN ha).trans (by norm_num)

/-- Along arbitrary allowable numerator choices, the correction disappears at log scale. -/
theorem barkan_log_error_tendsto (q a : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (ha : ∀ᶠ n in atTop, a n ∈ units (q n)) :
    Tendsto (fun n => (normalizedSum (a n) (q n) -
      (alternating (digits (a n) (q n)) : ℝ)) / logN (q n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n => logN (q n)) atTop atTop := logN_tendsto.comp hq
  have hcap : Tendsto (fun n => 3 / logN (q n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero_norm' _ hcap
  filter_upwards [ha, hq.eventually_ge_atTop 2, hlog.eventually_gt_atTop 0] with n hn hq2 hp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (normalized_alternating_bound_units hq2 hn) hp.le

end Dedekind
