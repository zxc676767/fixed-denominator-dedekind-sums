import Dedekind.ReducedGridRayLog

/-! # Omission probability for power cutoffs and logarithmic digit thresholds -/

open Filter
open scoped Topology

namespace Dedekind

/-- Use the actual integer inequalities for the denominator and digit cutoffs. -/
noncomputable def omittedMassAt (q : ℕ) (α x : ℝ) : ℝ :=
  ((omittedTail q ⌊(q : ℝ)^α⌋₊ ⌈x*Real.log (q : ℝ)⌉₊).card : ℝ)/(units q).card

/-- The fixed-depth limsup is at most 2(1-2α)/x, for every sequence of moduli. -/
theorem omittedMassAt_eventually_le {α x η : ℝ} (hα : 0 < α) (hhalf : α < 1/2)
    (hx : 0 < x) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, omittedMassAt q α x ≤ 2*(1-2*α)/x + η := by
  obtain ⟨C, hC, hbound⟩ := omittedTail_log_bound (half_pos hα)
  let Q (q : ℕ) := ⌊(q : ℝ)^α⌋₊
  let T (q : ℕ) := ⌈x*Real.log (q : ℝ)⌉₊
  let A : ℝ := 3+2*Real.log 2
  let rem (q : ℕ) := (2*A)/(T q : ℝ) + 2*(Real.log (T q : ℝ)/T q) +
    (2*C)*(q : ℝ)^(-(α/2))
  have hpLim : Tendsto (fun q : ℕ => (q : ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have htLim : Tendsto (fun q : ℕ => (T q : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun q : ℕ => Nat.le_ceil (x*Real.log (q : ℝ)))
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hx
  have hlogLim : Tendsto (fun q : ℕ => Real.log (T q : ℝ)/T q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp htLim
  have hpowLim : Tendsto (fun q : ℕ => (q : ℝ)^(-(α/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hα)).comp tendsto_natCast_atTop_atTop
  have hrem : Tendsto rem atTop (𝓝 0) := by
    simpa only [rem, mul_zero, add_zero] using
      ((htLim.const_div_atTop (2*A)).add (hlogLim.const_mul 2)).add (hpowLim.const_mul (2*C))
  filter_upwards [eventually_ge_atTop 2, hpLim.eventually_ge_atTop 2,
    htLim.eventually_ge_atTop 2, hrem.eventually_lt_const hη] with q hq hp2 ht2 her
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hp : (0 : ℝ) < (q : ℝ)^α := Real.rpow_pos_of_pos hq' _
  have hfloor : (Q q : ℝ) ≤ (q : ℝ)^α := Nat.floor_le hp.le
  have hhalfFloor : (q : ℝ)^α/2 ≤ (Q q : ℝ) := by
    have hl : (q : ℝ)^α < (Q q : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hQ' : (0 : ℝ) < Q q := by linarith
  have hQ : 0 < Q q := Nat.cast_pos.mp hQ'
  have hT : 2 ≤ T q := by exact_mod_cast ht2
  have hT' : (0 : ℝ) < T q := by linarith
  have hs : Q q * Q q ≤ q := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    calc
      _ ≤ (q : ℝ)^α*(q : ℝ)^α := mul_le_mul hfloor hfloor hQ'.le hp.le
      _ = (q : ℝ)^(α+α) := (Real.rpow_add hq' _ _).symm
      _ ≤ (q : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = _ := Real.rpow_one _
  have hlogQ := Real.log_le_log (div_pos hp (by norm_num)) hhalfFloor
  rw [Real.log_div hp.ne' (by norm_num), Real.log_rpow hq'] at hlogQ
  have hratio : Real.log (q : ℝ)/(T q : ℝ) ≤ 1/x := by
    apply (div_le_div_iff₀ hT' hx).mpr
    simpa [T, mul_comm] using Nat.le_ceil (x*Real.log (q : ℝ))
  have hmain : (2/(T q : ℝ))*(3+Real.log (q : ℝ)-2*Real.log (Q q : ℝ)+Real.log (T q : ℝ)) ≤
      2*(1-2*α)/x + (2*A)/(T q : ℝ) + 2*(Real.log (T q : ℝ)/T q) := calc
    _ ≤ (2/(T q : ℝ))*(A+(1-2*α)*Real.log (q : ℝ)+Real.log (T q : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [A]
      linarith
    _ = (2*(1-2*α))*(Real.log (q : ℝ)/T q) + (2*A)/(T q : ℝ) +
        2*(Real.log (T q : ℝ)/T q) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*(1-2*α) by linarith)
      rw [show 2*(1-2*α)*(1/x)=2*(1-2*α)/x by ring] at h
      linarith
  have herr : C*(q : ℝ)^(α/2)/Q q ≤ (2*C)*(q : ℝ)^(-(α/2)) := by
    apply (div_le_iff₀ hQ').mpr
    have he : (q : ℝ)^(-(α/2))*(q : ℝ)^α = (q : ℝ)^(α/2) := by
      rw [← Real.rpow_add hq', show -(α/2)+α=α/2 by ring]
    calc
      _ = ((2*C)*(q : ℝ)^(-(α/2))) * ((q : ℝ)^α/2) := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalfFloor (by positivity)
  have h := hbound q (Q q) (T q) hq hQ hT hs
  change ((omittedTail q (Q q) (T q)).card : ℝ)/(units q).card ≤ _
  dsimp only [rem] at her
  linarith

/-- First choose the endpoint depth sufficiently near one half, then let the
entire denominator tend to infinity. This also holds for every larger depth below one half. -/
theorem omittedMassAt_arbitrarily_small {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1/2 ∧ ∀ α : ℝ, α₀ ≤ α → α < 1/2 →
      ∀ᶠ q : ℕ in atTop, omittedMassAt q α x < η := by
  let s := min (1/4 : ℝ) (η*x/16)
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hsa : s ≤ 1/4 := min_le_left _ _
  have hsx : s ≤ η*x/16 := min_le_right _ _
  refine ⟨1/2-s, by linarith, by linarith, ?_⟩
  intro α hlo hhi
  have hα : 0 < α := by linarith
  have hrate : 2*(1-2*α)/x ≤ η/4 := (div_le_iff₀ hx).mpr (by linarith)
  filter_upwards [omittedMassAt_eventually_le hα hhi hx (half_pos hη)] with q hq
  linarith

end Dedekind
