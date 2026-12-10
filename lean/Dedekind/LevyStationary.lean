import Dedekind.LevyVariance

/-! # Stationarity for the unbounded logarithmic reward -/

open Filter Finset Set MeasureTheory
open scoped Topology Interval
namespace Dedekind.Levy

open Gauss
noncomputable section

private def partialReward (N : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ range N, weight n x*Real.log (den n x))/(1+x)

private theorem partialReward_cont (N : ℕ) : ContinuousOn (partialReward N) Gauss.unitInterval :=
  weighted_cont (continuousOn_finset_sum _ fun n _ =>
    (reward_lip_term n).continuousOn_unit (by unfold momentWeight; positivity))

private theorem partialReward_integral (N : ℕ) :
    (∫ x in (0:ℝ)..1, partialReward N x) =
      ∫ x in branch N 0..1, -Real.log x/(1+x) := by
  let c := branch N 0
  have hc : 0 < c := by dsimp [c,branch]; exact div_pos zero_lt_one (den_pos N le_rfl)
  have hc1 : c ≤ 1 := (branch_mem N (by norm_num : (0:ℝ)≤0)).2
  let f := fun x : ℝ => -Real.log (max c x)
  have hfc : Continuous f :=
    (Continuous.log (continuous_const.max continuous_id) (fun x => (hc.trans_le (le_max_left ..)).ne')).neg
  have hp := partial_integral N hfc.continuousOn
  change (∫ x in (0:ℝ)..1, ∑ n ∈ range N, weight n x*f (branch n x)/(1+x)) =
    ∫ x in c..1, f x/(1+x) at hp
  calc
    _ = ∫ x in (0:ℝ)..1, ∑ n ∈ range N, weight n x*f (branch n x)/(1+x) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro x hx
      rw [partialReward, Finset.sum_div]
      apply sum_congr rfl
      intro n hn
      have hn' := mem_range.mp hn
      have hd : den n x ≤ den N 0 := by
        simp only [den,add_zero]
        have hnR : (n:ℝ)+1 ≤ N := by exact_mod_cast hn'
        linarith [hx.2]
      have hy : c ≤ branch n x := one_div_le_one_div_of_le (den_pos n hx.1) hd
      simp only [f, max_eq_right hy]
      simp [branch]
    _ = _ := hp
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hc1]
      intro x hx
      simp [f,max_eq_right hx.1]

/-- The transfer operator preserves the integral of `-log x`, including
its singular endpoint. The branch partial sums are bounded by the actual
one-step reward, whose uniform bound was established independently. -/
theorem center_eq_gaussMean_log : center = gaussMean (fun x => -Real.log x) := by
  let B := |rewardMean 0|+smoothBound
  have hB (x : ℝ) (hx : x ∈ Gauss.unitInterval) : |rewardMean x| ≤ B :=
    rewardMean_lip.bounded smoothBound_nonneg x hx
  have h0 : (0:ℝ) ∈ Gauss.unitInterval := by simp [Gauss.unitInterval]
  have h1 : (1:ℝ) ∈ Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hI {x : ℝ} (h : x ∈ uIoc (0:ℝ) 1) : x ∈ Gauss.unitInterval := by
    rw [uIoc_of_le zero_le_one] at h
    exact ⟨h.1.le,h.2⟩
  have hlogpos (n : ℕ) (x : ℝ) (hx : x ∈ Gauss.unitInterval) : 0 ≤ Real.log (den n x) := by
    apply Real.log_nonneg
    unfold den
    linarith [hx.1, Nat.cast_nonneg (α:=ℝ) n]
  have hL : Tendsto (fun N => ∫ x in (0:ℝ)..1, partialReward N x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, rewardMean x/(1+x))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact .of_forall fun N => (intervalInt (partialReward_cont N) h0 h1).def'.aestronglyMeasurable
    · refine .of_forall fun N => .of_forall fun x hx => ?_
      have hx' := hI hx
      have hn (n : ℕ) : 0 ≤ weight n x*Real.log (den n x) :=
        mul_nonneg (weight_nonneg n hx'.1) (hlogpos n x hx')
      have hsum := (reward_summable hx').sum_le_tsum (range N) (fun n _ => hn n)
      rw [←rewardMean_eq] at hsum
      have hpartial : 0 ≤ ∑ n ∈ range N, weight n x*Real.log (den n x) := sum_nonneg (fun n _ => hn n)
      have hden : 1 ≤ 1+x := by linarith [hx'.1]
      have hp : 0 ≤ partialReward N x := div_nonneg hpartial (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
      exact (div_le_self hpartial hden).trans (hsum.trans ((le_abs_self _).trans (hB x hx')))
    · exact intervalIntegrable_const
    · refine .of_forall fun x hx => ?_
      have hs := (reward_summable (hI hx)).hasSum.tendsto_sum_nat
      rw [←rewardMean_eq] at hs
      exact hs.div_const _
  have hu : IntervalIntegrable (fun x : ℝ => -Real.log x/(1+x)) volume 0 1 := by
    simp only [div_eq_mul_inv]
    apply (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg.mul_continuousOn
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.add continuousOn_id).inv₀ (fun x hx => by
      change (1:ℝ)+x ≠ 0
      linarith [hx.1])
  have hic : ContinuousOn (fun z => ∫ x in z..1, -Real.log x/(1+x)) (uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval_left (by
      rw [Set.uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hu)
  have hb : Tendsto (fun n : ℕ => branch n 0) atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ => den n 0) atTop atTop :=
      tendsto_atTop_mono (fun n => by unfold den; linarith) tendsto_natCast_atTop_atTop
    simpa [branch,one_div] using tendsto_inv_atTop_zero.comp hd
  have hwithin : Tendsto (fun n : ℕ => branch n 0) atTop (𝓝[uIcc (0:ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,.of_forall fun n => by
      rw [Set.uIcc_of_le zero_le_one]; exact branch_mem n (le_refl 0)⟩
  simp_rw [partialReward_integral] at hL
  have hzero : (0:ℝ) ∈ uIcc (0:ℝ) 1 := left_mem_uIcc
  exact congrArg (fun a : ℝ => a/Real.log 2)
    (tendsto_nhds_unique hL ((hic 0 hzero).tendsto.comp hwithin))

end
end Dedekind.Levy
