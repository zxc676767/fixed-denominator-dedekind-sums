import Dedekind.ReducedGridRayTail

/-! # A logarithmic upper bound for omitted large digits -/

open Finset
open scoped BigOperators

namespace Dedekind

private theorem harmonic_real (n : ℕ) :
    ∑ u ∈ Ioc 0 n, (u : ℝ)⁻¹ = (harmonic n : ℝ) := by
  have hI : Ioc 0 n = Icc 1 n := by ext u; simp; omega
  simp [hI, harmonic_eq_sum_Icc]

/-- The height ceiling removes the logarithmic singularity at the small-denominator end. -/
theorem rayCap_sum_le {Q T U : ℕ} (hQ : 0 < Q) (hT : 0 < T) (hQU : Q ≤ U) :
    (∑ u ∈ Ioc 0 U, rayCap Q T u) ≤
      (3 + Real.log (U : ℝ) - Real.log ((Q : ℝ)/T)) / T := by
  let V := Q/T
  have hV : V ≤ U := (Nat.div_le_self _ _).trans hQU
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpre : (∑ u ∈ Ioc 0 V, rayCap Q T u) ≤ 2/(T : ℝ) := calc
    _ ≤ ∑ _u ∈ Ioc 0 V, 2/(Q : ℝ) := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = (V : ℝ)*(2/Q) := by simp
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hQr hTr).mpr
      have he : (V : ℝ)*T ≤ Q := by exact_mod_cast Nat.div_mul_le_self Q T
      linarith
  have hsum := Finset.sum_Ioc_consecutive (fun u : ℕ => (u : ℝ)⁻¹) (Nat.zero_le V) hV
  rw [harmonic_real, harmonic_real] at hsum
  have hH : Real.log ((Q : ℝ)/T) ≤ (harmonic V : ℝ) := by
    apply le_trans _ (log_add_one_le_harmonic V)
    apply Real.log_le_log (div_pos hQr hTr)
    apply (div_le_iff₀ hTr).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self V) |>.le
  have htail : (∑ u ∈ Ioc V U, rayCap Q T u) ≤
      (1 + Real.log (U : ℝ) - Real.log ((Q : ℝ)/T))/T := calc
    _ ≤ ∑ u ∈ Ioc V U, 1/((T : ℝ)*u) := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    _ = (∑ u ∈ Ioc V U, (u : ℝ)⁻¹)/T := by
      rw [Finset.sum_div]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [harmonic_le_one_add_log U]) hTr.le
  rw [← Finset.sum_Ioc_consecutive (rayCap Q T) (Nat.zero_le V) hV]
  apply (add_le_add hpre htail).trans
  ring_nf
  exact le_rfl

/-- A single finite estimate, valid for every modulus with Q² ≤ q. -/
theorem omittedTail_log_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q Q T : ℕ) (_ : 2 ≤ q) (_ : 0 < Q) (_ : 2 ≤ T) (_ : Q*Q ≤ q),
      ((omittedTail q Q T).card : ℝ)/(units q).card ≤
        (2/(T : ℝ))*(3 + Real.log (q : ℝ) - 2*Real.log (Q : ℝ) + Real.log (T : ℝ)) +
        C*(q : ℝ)^δ/Q := by
  obtain ⟨C, hC, h⟩ := omittedTail_mass_le hδ
  refine ⟨C, hC, ?_⟩
  intro q Q T hq hQ hT hs
  let U := q/Q
  have hQU : Q ≤ U := (Nat.le_div_iff_mul_le hQ).mpr hs
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQ' := Nat.cast_pos (α := ℝ).mpr hQ
  have hT' : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hU' : (0 : ℝ) < U := Nat.cast_pos.mpr (hQ.trans_le hQU)
  have hU : (U : ℝ) ≤ (q : ℝ)/Q := (le_div_iff₀ hQ').mpr (by
    exact_mod_cast Nat.div_mul_le_self q Q)
  have hlog := Real.log_le_log hU' hU
  rw [Real.log_div hq'.ne' hQ'.ne'] at hlog
  have hmain := rayCap_sum_le hQ (show 0 < T by omega) hQU
  rw [Real.log_div hQ'.ne' hT'.ne'] at hmain
  apply (h q Q T hq hQ hT).trans
  apply add_le_add
  · calc
      _ ≤ 2*((3+Real.log (U : ℝ)-(Real.log Q-Real.log T))/T) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ = (2/T)*(3+Real.log (U : ℝ)-(Real.log Q-Real.log T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · calc
      _ ≤ C*((q : ℝ)/Q)*(q : ℝ)^(δ-1) := by gcongr
      _ = _ := by rw [Real.rpow_sub hq', Real.rpow_one]; field_simp

end Dedekind
