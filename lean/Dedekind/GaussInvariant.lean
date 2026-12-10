import Dedekind.GaussTransfer

/-!
# The stationary Gauss integral and exponential convergence

Changing variables on the actual reciprocal intervals identifies the
stationary expectation. This pins down the constant left undetermined by
contraction of the Lipschitz seminorm.
-/

open Filter Finset MeasureTheory Set
open scoped Topology Interval BigOperators

namespace Dedekind.Gauss

noncomputable section

/-- Expectation against the density `1 / ((1+x) log 2)` on the unit interval. -/
def gaussMean (f : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..1, f x/(1+x)) / Real.log 2

private theorem unit_uIcc : Set.uIcc (0:ℝ) 1 = unitInterval := uIcc_of_le zero_le_one

private theorem unit_uIoc {x : ℝ} (hx : x ∈ Set.uIoc (0:ℝ) 1) : x ∈ unitInterval := by
  rw [uIoc_of_le zero_le_one] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem Lip.continuousOn_unit {L : ℝ} {f : ℝ → ℝ} (hf : Lip L f) (hL : 0 ≤ L) :
    ContinuousOn f unitInterval := by
  have h : LipschitzOnWith ⟨L,hL⟩ f unitInterval := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [Real.dist_eq] using hf x hx y hy
  exact h.continuousOn

private theorem den_cont (n : ℕ) : Continuous (den n) := by unfold den; fun_prop

private theorem branch_cont (n : ℕ) : ContinuousOn (branch n) unitInterval :=
  continuousOn_const.div (den_cont n).continuousOn (fun _ hx => (den_pos n hx.1).ne')

private theorem tail_cont (n : ℕ) : ContinuousOn (tail n) unitInterval :=
  (continuousOn_const.add continuousOn_id).div (den_cont n).continuousOn
    (fun _ hx => (den_pos n hx.1).ne')

private theorem branch_deriv (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (branch n) (-(1/(den n x)^2)) x := by
  have hd : HasDerivAt (den n) 1 x := (hasDerivAt_id x).const_add ((n:ℝ)+1)
  change HasDerivAt (fun z => 1 / den n z) _ x
  simpa [one_div, div_eq_mul_inv] using hd.fun_inv (den_pos n hx).ne'

theorem weighted_cont {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) :
    ContinuousOn (fun x => f x/(1+x)) unitInterval :=
  hf.div (continuousOn_const.add continuousOn_id) (by intro x hx; linarith [hx.1])

private theorem term_cont (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) :
    ContinuousOn (fun x => weight n x * f (branch n x)/(1+x)) unitInterval := by
  apply weighted_cont
  exact ((tail_cont n).sub (tail_cont (n+1))).mul
    (hf.comp (branch_cont n) (fun x hx => branch_mem n hx.1))

theorem intervalInt {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) {a b : ℝ}
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) : IntervalIntegrable f volume a b :=
  (hf.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem branch_next_endpoint (n : ℕ) : branch n 1 = branch (n+1) 0 := by
  simp [branch, den, add_assoc]

theorem branch_integral (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) :
    (∫ x in (0:ℝ)..1, weight n x * f (branch n x)/(1+x)) =
    ∫ x in branch (n+1) 0..branch n 0, f x/(1+x) := by
  let g := fun x : ℝ => f x/(1+x)
  let d := fun x : ℝ => -(1/(den n x)^2)
  have hder : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (branch n) (d x) x := by
    rw [unit_uIcc]
    exact fun x hx => branch_deriv n hx.1
  have hd : ContinuousOn d (Set.uIcc (0:ℝ) 1) := by
    rw [unit_uIcc]
    exact (continuousOn_const.div ((den_cont n).pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (den_pos n hx.1).ne')).neg
  have hg : ContinuousOn g (branch n '' Set.uIcc (0:ℝ) 1) := by
    rw [unit_uIcc]
    exact (weighted_cont hf).mono (by rintro _ ⟨x,hx,rfl⟩; exact branch_mem n hx.1)
  have hs := intervalIntegral.integral_comp_mul_deriv' hder hd hg
  calc
    _ = ∫ x in (0:ℝ)..1, -((g ∘ branch n) x * d x) := by
      apply intervalIntegral.integral_congr
      rw [unit_uIcc]
      intro x hx
      have hp := den_pos n hx.1
      have hone : 0 < 1+x := by linarith [hx.1]
      have hsucc : den (n+1) x = den n x + 1 := by simp [den]; ring
      have he : 1 + 1/den n x = (den n x + 1)/den n x := by field_simp
      change (tail n x - tail (n+1) x)* f (branch n x)/(1+x) =
        -(f (branch n x)/(1+branch n x)* -(1/(den n x)^2))
      simp only [tail, hsucc, branch, he]
      field_simp [hp.ne', (show den n x + 1 ≠ 0 by linarith), hone.ne']
      ring
    _ = -(∫ x in (0:ℝ)..1, (g ∘ branch n) x * d x) := intervalIntegral.integral_neg
    _ = _ := by rw [hs, ← intervalIntegral.integral_symm, branch_next_endpoint]

private def partialIntegrand (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, weight n x * f (branch n x)/(1+x)

private theorem partial_cont (N : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) :
    ContinuousOn (partialIntegrand N f) unitInterval :=
  continuousOn_finset_sum _ fun n _ => term_cont n hf

theorem partial_integral (N : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) :
    (∫ x in (0:ℝ)..1, partialIntegrand N f x) =
    ∫ x in branch N 0..1, f x/(1+x) := by
  have hz : (0:ℝ) ∈ unitInterval := by simp [unitInterval]
  have ho : (1:ℝ) ∈ unitInterval := by simp [unitInterval]
  induction N with
  | zero => simp [partialIntegrand, branch, den]
  | succ N ih =>
    change (∫ x in (0:ℝ)..1, ∑ n ∈ range (N+1), weight n x * f (branch n x)/(1+x)) = _
    simp only [sum_range_succ]
    change (∫ x in (0:ℝ)..1, partialIntegrand N f x + weight N x * f (branch N x)/(1+x)) = _
    rw [intervalIntegral.integral_add (intervalInt (partial_cont N hf) hz ho)
      (intervalInt (term_cont N hf) hz ho)]
    change (∫ x in (0:ℝ)..1, partialIntegrand N f x) + _ = _
    rw [ih, branch_integral N hf, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalInt (weighted_cont hf) (branch_mem _ hz.1) (branch_mem _ hz.1))
      (intervalInt (weighted_cont hf) (branch_mem _ hz.1) ho)

private theorem weighted_series {f : ℝ → ℝ} {x B : ℝ} (hx : x ∈ unitInterval)
    (hB : ∀ z ∈ unitInterval, |f z| ≤ B) :
    Summable (fun n : ℕ => weight n x * f (branch n x)) := by
  apply Summable.of_norm_bounded ((weights_hasSum hx.1).summable.mul_right B)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg n hx.1)]
  exact mul_le_mul_of_nonneg_left (hB _ (branch_mem n hx.1)) (weight_nonneg n hx.1)

private theorem partial_bound (N : ℕ) {f : ℝ → ℝ} {x B : ℝ} (hx : x ∈ unitInterval)
    (hB : ∀ z ∈ unitInterval, |f z| ≤ B) : |partialIntegrand N f x| ≤ B := by
  have hB0 := (abs_nonneg _).trans (hB 0 (by simp [unitInterval]))
  have ht : 0 ≤ tail N x := div_nonneg (by linarith [hx.1]) (den_pos _ hx.1).le
  have hD : 1 ≤ 1+x := by linarith [hx.1]
  unfold partialIntegrand
  rw [← Finset.sum_div, abs_div, abs_of_pos (by linarith : 0 < 1+x)]
  apply (div_le_iff₀ (by linarith)).mpr
  calc
    _ ≤ ∑ n ∈ range N, |weight n x * f (branch n x)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ n ∈ range N, weight n x * B := by
      apply sum_le_sum
      intro n _
      rw [abs_mul, abs_of_nonneg (weight_nonneg n hx.1)]
      exact mul_le_mul_of_nonneg_left (hB _ (branch_mem n hx.1)) (weight_nonneg n hx.1)
    _ = (1-tail N x)*B := by rw [← sum_mul, sum_weights N hx.1]
    _ ≤ B*(1+x) := by nlinarith [mul_nonneg ht hB0, mul_nonneg hx.1 hB0]

/-- Exact stationarity of the normalized Gauss integral for every bounded
continuous test on the unit interval. -/
theorem gaussMean_transfer {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) {B : ℝ}
    (hB : ∀ z ∈ unitInterval, |f z| ≤ B) : gaussMean (transfer f) = gaussMean f := by
  have hz : (0:ℝ) ∈ unitInterval := by simp [unitInterval]
  have ho : (1:ℝ) ∈ unitInterval := by simp [unitInterval]
  have hP : Tendsto (fun N => ∫ x in (0:ℝ)..1, partialIntegrand N f x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, transfer f x/(1+x))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact .of_forall (fun n => (intervalInt (partial_cont n hf) hz ho).def'.aestronglyMeasurable)
    · exact .of_forall (fun n => .of_forall (fun x hx => by
        simpa [Real.norm_eq_abs] using partial_bound n (unit_uIoc hx) hB))
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro x hx
      have h := (weighted_series (unit_uIoc hx) hB).hasSum.tendsto_sum_nat
      simpa [partialIntegrand, transfer, Finset.sum_div] using h.div_const (1+x)
  have ht : Tendsto (fun n : ℕ => branch n 0) atTop (𝓝 0) := by
    have hD : Tendsto (fun n : ℕ => den n 0) atTop atTop :=
      tendsto_atTop_mono (fun n => by unfold den; linarith) tendsto_natCast_atTop_atTop
    simpa [branch, one_div] using tendsto_inv_atTop_zero.comp hD
  have hi : ContinuousOn (fun z => ∫ x in z..1, f x/(1+x)) (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval_left
      (((weighted_cont hf).mono (by rw [unit_uIcc])).integrableOn_compact isCompact_uIcc)
  have hwithin : Tendsto (fun n : ℕ => branch n 0) atTop (𝓝[Set.uIcc (0:ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall (fun n => by
      rw [unit_uIcc]; exact branch_mem n (le_refl 0))⟩
  simp_rw [partial_integral _ hf] at hP
  exact congrArg (fun z : ℝ => z/Real.log 2)
    (tendsto_nhds_unique hP ((hi 0 (by rw [unit_uIcc]; exact hz)).tendsto.comp hwithin))

private theorem mass_density :
    (∫ x in (0:ℝ)..1, 1/(1+x)) = Real.log 2 := calc
  _ = ∫ x in (1:ℝ)..2, 1/x := by
    convert (intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1)
      (fun x : ℝ => 1/x) 1) using 1
    norm_num
  _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by norm_num)]; norm_num

theorem gaussMean_const (c : ℝ) : gaussMean (fun _ => c) = c := by
  unfold gaussMean
  have h : (fun x : ℝ => c/(1+x)) = fun x => c*(1/(1+x)) := by ext x; ring
  rw [h, intervalIntegral.integral_const_mul, mass_density]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))

theorem gaussMean_mono {f g : ℝ → ℝ} (hf : ContinuousOn f unitInterval)
    (hg : ContinuousOn g unitInterval) (h : ∀ x ∈ unitInterval, f x ≤ g x) :
    gaussMean f ≤ gaussMean g := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalInt (weighted_cont hf) (by simp [unitInterval]) (by simp [unitInterval]))
    (intervalInt (weighted_cont hg) (by simp [unitInterval]) (by simp [unitInterval]))
  intro x hx
  exact div_le_div_of_nonneg_right (h x hx) (by linarith [hx.1])

theorem gaussMean_iterate {L : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L) (hf : Lip L f) (n : ℕ) :
    gaussMean (transfer^[n] f) = gaussMean f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := iterate_transfer_lipschitz hL hf n
    have hC : 0 ≤ (124/125 : ℝ)^n*L := by positivity
    rw [Function.iterate_succ_apply', gaussMean_transfer (h.continuousOn_unit hC) (h.bounded hC), ih]

/-- Uniform exponential convergence to the integral against the Gauss density. -/
theorem iterate_sub_gaussMean_le {L : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L) (hf : Lip L f)
    (n : ℕ) {x : ℝ} (hx : x ∈ unitInterval) :
    |(transfer^[n] f) x - gaussMean f| ≤ (124/125)^n*L := by
  let g := transfer^[n] f
  let C : ℝ := (124/125)^n*L
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h : Lip C g := iterate_transfer_lipschitz hL hf n
  have hg := h.continuousOn_unit hC
  have hosc (z : ℝ) (hz : z ∈ unitInterval) : |g x - g z| ≤ C := by
    have hdiam : |x-z| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hz.2], by linarith [hx.2,hz.1]⟩
    exact (h x hx z hz).trans (by simpa using mul_le_mul_of_nonneg_left hdiam hC)
  have hlo := gaussMean_mono (f := fun _ => g x - C) continuousOn_const hg
    (fun z hz => by linarith [(abs_le.mp (hosc z hz)).2])
  have hhi := gaussMean_mono (g := fun _ => g x + C) hg continuousOn_const
    (fun z hz => by linarith [(abs_le.mp (hosc z hz)).1])
  rw [gaussMean_const] at hlo hhi
  have hinv : gaussMean g = gaussMean f := gaussMean_iterate hL hf n
  change |g x - gaussMean f| ≤ C
  rw [abs_le]
  constructor <;> linarith

end
end Dedekind.Gauss
