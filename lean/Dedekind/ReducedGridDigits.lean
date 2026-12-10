import Dedekind.ReducedGridLimit

/-! # Limiting frequencies for the first Euclidean quotient -/

open Filter Finset
open scoped Topology

namespace Dedekind

/-- The observed first-digit event among the actual reduced numerators. -/
def firstDigitSample (q k : ℕ) : Finset ℕ :=
  (units q).filter (fun a => (digits a q).head? = some k)

theorem firstQuotient_iff_bounds {a q k : ℕ} (ha : 0 < a) (hq : 0 < q) (hk : 0 < k) :
    q / a = k ↔ 1/((k : ℝ)+1) < (a : ℝ)/q ∧ (a : ℝ)/q ≤ 1/(k : ℝ) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_lt_div_iff₀ (by positivity) hq', div_le_div_iff₀ hq' hk']
  simp only [one_mul]
  have h₁ : (q : ℝ) < a*((k : ℝ)+1) ↔ q < (k+1)*a := by
    rw [mul_comm]
    exact_mod_cast Iff.rfl
  have h₂ : (a : ℝ)*k ≤ q ↔ k*a ≤ q := by
    rw [mul_comm]
    exact_mod_cast Iff.rfl
  rw [h₁, h₂, ← Nat.div_lt_iff_lt_mul ha, ← Nat.le_div_iff_mul_le ha]
  omega

theorem firstDigitSample_eq {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k) :
    firstDigitSample q k = gridInterval q (1/((k : ℝ)+1)) (1/(k : ℝ)) := by
  ext a
  simp only [firstDigitSample, gridInterval, mem_filter, and_congr_right_iff]
  intro hu
  have hc := (mem_filter.mp hu).2
  have ha : 0 < a := by
    by_contra! hz
    have he : a = 0 := by omega
    simp [he, Nat.coprime_zero_left] at hc
    omega
  rw [digits_step ha.ne']
  simpa using firstQuotient_iff_bounds ha (show 0 < q by omega) hk

/-- Convergence for a fixed interval, along the full sequence of denominators. -/
theorem gridIntervalMass_tendsto {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    Tendsto (fun q : ℕ => ((gridInterval q l r).card : ℝ)/(units q).card)
      atTop (𝓝 (r-l)) := by
  let s : ℕ → Finset Unit := fun _ => {()}
  have herr := gridUnionMass_error_tendsto s (fun _ _ => l) (fun _ _ => r)
    (ε := 1) (C := 1) (by norm_num) (by norm_num)
    (by filter_upwards with q; simp [s])
    (by filter_upwards with q; exact fun _ _ => ⟨hl, hlr, hr⟩)
    (by filter_upwards with q; simp [s, Set.PairwiseDisjoint])
  have hzero : Tendsto (fun q : ℕ => ((gridInterval q l r).card : ℝ)/(units q).card -
      (r-l)) atTop (𝓝 0) := by simpa [gridUnionMass, s] using herr
  simpa using hzero.add_const (r-l)

/-- For each fixed positive digit, its probability among reduced numerators
of denominator q tends to its Lebesgue probability 1/(k(k+1)). -/
theorem firstDigit_mass_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun q : ℕ => ((firstDigitSample q k).card : ℝ)/(units q).card)
      atTop (𝓝 (1 / ((k : ℝ)*((k : ℝ)+1)))) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 1/(k : ℝ)-1/((k : ℝ)+1) = 1/((k : ℝ)*((k : ℝ)+1)) := by
    field_simp
    ring
  rw [← he]
  apply (gridIntervalMass_tendsto (l := 1/((k : ℝ)+1)) (r := 1/(k : ℝ))
    (by positivity) (by apply one_div_le_one_div_of_le hk'; linarith)
    (by simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hk1))).congr'
  filter_upwards [eventually_ge_atTop 2] with q hq
  rw [firstDigitSample_eq hq hk]

end Dedekind
