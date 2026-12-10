import Dedekind.GeneralAlternatingMiddle

/-! # Deterministic small digits omitted by the deep cuts cost o(log q) -/

open Filter Real
open scoped Topology
namespace Dedekind.GeneralAlternating
open GeneralExceedance

theorem noise_limit : Tendsto (fun q : ℕ => middleNoise q/log (q:ℝ)) atTop (𝓝 0) := by
  let C : ℝ := 2/log 2+1
  have hC : 0≤C := by dsimp [C]; positivity
  have hX : Tendsto (fun q : ℕ => (size q:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp size_tendsto
  have hlim : Tendsto (fun q : ℕ => log (size q:ℝ)/sqrt (size q:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow,one_div] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<2⁻¹)).tendsto_div_nhds_zero.comp hX
  have hfin := hlim.const_mul (36*C)
  rw [mul_zero] at hfin
  apply squeeze_zero' _ _ hfin
  · filter_upwards [log_tendsto.eventually_ge_atTop 1] with q hq
    exact div_nonneg (by unfold middleNoise; positivity) (by linarith)
  filter_upwards [size_tendsto.eventually_ge_atTop 2,log_tendsto.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with q hsq hL hlog
  let X : ℝ := size q
  have hx : 2≤X := by dsimp [X]; exact_mod_cast hsq
  have hx' : 0<X := by linarith
  have hl : 0<log (q:ℝ) := by linarith
  have hroot := Real.sq_sqrt hx'.le
  have hrt : 1≤sqrt X := by nlinarith [Real.sqrt_nonneg X]
  have hJ : (splitDigit q:ℝ)≤2*sqrt X := by
    have hh : (((size q).sqrt:ℕ):ℝ)^2≤X := by dsimp [X]; exact_mod_cast Nat.sqrt_le' (size q)
    unfold splitDigit
    push_cast
    nlinarith [Real.sqrt_nonneg X,Nat.cast_nonneg (α:=ℝ) (size q).sqrt]
  have hcap : (innerCap q:ℝ)=2*X^8 := by simp [innerCap,X]
  have hlg : log (innerCap q:ℝ)=log 2+8*log X := by
    rw [hcap,Real.log_mul (by norm_num) (pow_ne_zero _ hx'.ne'),Real.log_pow]
    norm_num
  have hclock : (clock (innerCap q):ℝ)≤C*(9*log X) := by
    have hb := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
    have hcpos : 0 < innerCap q := by unfold innerCap; positivity
    apply (clock_bound hcpos (by rw [hlg]; change 1≤log X at hlog; linarith)).trans
    rw [hlg]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have hcap' : X/2≤log (q:ℝ) := by linarith [size_upper hL]
  have hsup := mul_le_mul hJ hclock (Nat.cast_nonneg (α:=ℝ) _) (by positivity)
  change middleNoise q/log (q:ℝ) ≤ 36*C*(log X/sqrt X)
  calc
    _ ≤ (2*sqrt X*(C*(9*log X)))/(X/2) := div_le_div₀
      (by have hh := Real.log_nonneg (show 1≤X by linarith); positivity) hsup (by positivity) hcap'
    _ = (2*sqrt X*(C*(9*log X)))/((sqrt X)^2/2) := by rw [hroot]
    _ = _ := by field_simp [(Real.sqrt_pos.mpr hx').ne']; ring

end Dedekind.GeneralAlternating
