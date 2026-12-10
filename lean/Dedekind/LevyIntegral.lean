import Dedekind.GaussInvariant
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The Lévy constant from the Gauss integral

Integrating monomials against the logarithm gives the alternating Basel
series. Keeping its geometric remainder positive avoids exchanging a
conditionally signed integral and an infinite sum.
-/

open Filter Finset MeasureTheory Real Set
open scoped Topology Interval BigOperators

namespace Dedekind.LevyIntegral

noncomputable section

private def coeff (n : ℕ) : ℝ := 1/((n:ℝ)+1)^2

private theorem monomial_int (n : ℕ) :
    ∫ x in (0:ℝ)..1, x^n * (-log x) = coeff n := by
  let k : ℝ := (n:ℝ)+1
  have hk : 0<k := by dsimp [k]; positivity
  let F := fun x : ℝ => x^n / k * (x/k - x*log x)
  have hcont : Continuous F := by
    exact ((continuous_id.pow n).div_const k).mul
      ((continuous_id.div_const k).sub continuous_mul_log)
  have hint : IntervalIntegrable (fun x : ℝ => x^n*(-log x)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg.continuousOn_mul
      (continuous_id.pow n).continuousOn
  have hder (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F (x^n*(-log x)) x := by
    have hp : HasDerivAt (fun y : ℝ => y^(n+1)) (k*x^n) x := by
      simpa [k] using hasDerivAt_pow (n+1) x
    have hd := (hp.div_const k).mul ((hasDerivAt_log hx.1.ne').const_sub (1/k))
    have hf : F = fun y : ℝ => y^(n+1)/k*(1/k-log y) := by
      funext y
      dsimp [F]
      rw [pow_succ]
      ring
    rw [hf]
    convert hd using 1
    field_simp [hk.ne',hx.1.ne']
    rw [pow_succ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hder hint]
  simp [F,coeff,k,div_eq_mul_inv,pow_two]

private def kernel (n : ℕ) (x : ℝ) : ℝ := x^n*(-log x)/(1+x)

private def remInt (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, kernel n x

private theorem kernel_int (n : ℕ) : IntervalIntegrable (kernel n) volume 0 1 := by
  have hc : ContinuousOn (fun x : ℝ => x^n/(1+x)) (uIcc 0 1) := by
    apply (continuous_id.pow n).continuousOn.div (continuous_const.add continuous_id).continuousOn
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    change 1+x ≠ 0
    linarith [hx.1]
  convert (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg.continuousOn_mul hc using 1
  funext x
  change x^n*(-log x)/(1+x) = (x^n/(1+x))*(-log x)
  ring

private theorem rem_nonneg (n : ℕ) : 0≤remInt n := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  exact div_nonneg (mul_nonneg (pow_nonneg hx.1 _) (neg_nonneg.mpr (log_nonpos hx.1 hx.2)))
    (by linarith [hx.1])

private theorem rem_pair (n : ℕ) : remInt n+remInt (n+1) = coeff n := by
  unfold remInt
  rw [← intervalIntegral.integral_add (kernel_int n) (kernel_int (n+1)), ← monomial_int n]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  change x^n*(-log x)/(1+x)+x^(n+1)*(-log x)/(1+x) = x^n*(-log x)
  rw [pow_succ]
  have hden : 1+x ≠ 0 := by linarith [hx.1]
  field_simp [hden]
  ring

private theorem twice_atTop : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by dsimp; omega) tendsto_id

private theorem rem_vanish : Tendsto remInt atTop (𝓝 0) := by
  have hpos : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hinv := (tendsto_inv_atTop_zero.comp hpos).pow 2
  apply squeeze_zero rem_nonneg (fun n => (le_add_of_nonneg_right (rem_nonneg (n+1))).trans_eq (rem_pair n))
  change Tendsto (fun n : ℕ => 1/((n:ℝ)+1)^2) atTop (𝓝 0)
  simpa [one_div] using hinv

private theorem even_coeff (n : ℕ) : coeff (2*n+1) = coeff n /4 := by
  unfold coeff
  push_cast
  field_simp
  ring

private theorem finite_identity (N : ℕ) :
    remInt 0-remInt (2*N) = (∑ k ∈ range (2*N), coeff k) - (∑ k ∈ range N, coeff k)/2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ (n := 2*N+1), Finset.sum_range_succ (n := 2*N),
      Finset.sum_range_succ (n := N)]
    linarith [rem_pair (2*N),rem_pair (2*N+1),even_coeff N]

/-- The logarithmic Gauss integral on the entire unit interval. -/
theorem integral_neg_log :
    (∫ x in (0:ℝ)..1, (-log x)/(1+x)) = π^2/12 := by
  have hz : HasSum coeff (π^2/6) := by
    change HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) _
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have h := hz.tendsto_sum_nat
  have hl := (tendsto_const_nhds (x:=remInt 0)).sub (rem_vanish.comp twice_atTop)
  have hr := (h.comp twice_atTop).sub (h.div_const 2)
  have heq := tendsto_nhds_unique (hl.congr (fun N => finite_identity N)) hr
  simpa [remInt,kernel] using (show remInt 0 = π^2/12 by linarith)

/-- Mean logarithmic growth per Gauss digit. -/
theorem gaussMean_neg_log :
    Gauss.gaussMean (fun x => -log x) = π^2 / (12*log 2) := by
  rw [Gauss.gaussMean,integral_neg_log]
  ring

end
end Dedekind.LevyIntegral
