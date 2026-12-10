import Mathlib

/-! # The Cauchy exponent of the symmetric large digits

The nonnegative Laplace kernel allows Fubini on the positive quadrant. This
evaluates the Lévy exponent without an oscillatory improper sine integral.
-/

open Real Set MeasureTheory Filter
open scoped Topology

namespace Dedekind.CauchyExponent

noncomputable section

/-- One-sided Laplace transform of a cosine. -/
theorem laplace_cos {s : ℝ} (hs : 0<s) (t : ℝ) :
    (∫ x : ℝ in Ioi 0, exp (-s*x)*cos (t*x)) = s/(s^2+t^2) := by
  let z : ℂ := -(s:ℂ)+(t:ℂ)*Complex.I
  have hz : z.re = -s := by simp [z]
  have hi : z.im = t := by simp [z]
  have hzr : z.re<0 := by rw [hz]; linarith
  have he (x : ℝ) : (Complex.exp (z*x)).re = exp (-s*x)*cos (t*x) := by
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,hz,hi]
  simp_rw [← he]
  change (∫ x : ℝ in Ioi 0, RCLike.re (Complex.exp (z*x))) = _
  rw [integral_re (integrableOn_exp_mul_complex_Ioi hzr 0),integral_exp_mul_complex_Ioi hzr 0]
  rw [RCLike.re_to_complex]
  simp [div_eq_mul_inv,Complex.inv_re,Complex.normSq_apply,hz,hi,pow_two]

private def row (s x : ℝ) : ℝ := s*(exp (-s*x)*(1-cos x))

private theorem integrable_exp_cos {s : ℝ} (hs : 0<s) :
    IntegrableOn (fun x : ℝ => exp (-s*x)*cos x) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

private theorem row_integrable {s : ℝ} (hs : 0<s) : IntegrableOn (row s) (Ioi 0) := by
  have he : row s = fun x : ℝ => s*(exp (-s*x)-exp (-s*x)*cos x) := by
    funext x
    unfold row
    ring
  rw [he]
  exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).sub (integrable_exp_cos hs)).const_mul s

private theorem row_integral {s : ℝ} (hs : 0<s) :
    (∫ x : ℝ in Ioi 0, row s x) = (1+s^2)⁻¹ := by
  have hg := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hc := integrable_exp_cos hs
  have hr (x : ℝ) : row s x = s*(exp (-s*x)-exp (-s*x)*cos x) := by unfold row; ring
  simp_rw [hr]
  rw [integral_const_mul,integral_sub hg hc,integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
  have hl := laplace_cos hs 1
  simp only [one_mul,one_pow] at hl
  rw [hl]
  simp only [mul_zero,exp_zero,neg_div_neg_eq]
  have hden : 0<1+s^2 := by positivity
  rw [add_comm (s^2) 1]
  field_simp
  ring

private theorem row_prod :
    Integrable (Function.uncurry row) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff (by unfold Function.uncurry row; fun_prop)).mpr
  refine ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    exact row_integrable hs
  · apply integrable_inv_one_add_sq.integrableOn.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    change s>0 at hs
    rw [← row_integral hs]
    apply integral_congr_ae
    filter_upwards with x
    change row s x = ‖row s x‖
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg hs.le (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one x)))

private theorem column_integral {x : ℝ} (hx : 0<x) :
    (∫ s : ℝ in Ioi 0, row s x) = (1-cos x)/x^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hx
  have hΓ : Real.Gamma 2=1 := by simp
  norm_num [hΓ] at h
  have he (s : ℝ) : row s x=(1-cos x)*(s*exp (-(x*s))) := by
    unfold row
    rw [show -s*x=-(x*s) by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul,h]
  ring

/-- The absolutely convergent Cauchy Lévy integral at unit frequency. -/
theorem integral_one_sub_cos :
    (∫ x : ℝ in Ioi 0, (1-cos x)/x^2) = π/2 := by
  have hswap := integral_integral_swap row_prod
  have hcol : (∫ x : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0, row s x) =
      ∫ x : ℝ in Ioi 0, (1-cos x)/x^2 := by
    apply setIntegral_congr_fun measurableSet_Ioi (fun x hx => column_integral hx)
  rw [←hcol,←hswap]
  have he : (∫ s : ℝ in Ioi 0, ∫ x : ℝ in Ioi 0, row s x) =
      ∫ s : ℝ in Ioi 0, (1+s^2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hs => row_integral hs)
  rw [he,integral_Ioi_inv_one_add_sq]
  simp

/-- The symmetric Lévy measure of the alternating digits has exponent linear
in the absolute value of the Fourier frequency. -/
theorem integral_one_sub_cos_mul (t : ℝ) :
    (∫ x : ℝ in Ioi 0, (1-cos (t*x))/x^2) = |t| * π/2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ha := abs_pos.mpr ht
  let f := fun y : ℝ => (1-cos y)/y^2
  have hc (x : ℝ) : (1-cos (t*x))/x^2=|t|^2 * f (|t| * x) := by
    have e : cos (|t| * x)=cos (t*x) := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,neg_mul,cos_neg]
    dsimp [f]
    rw [e,mul_pow]
    field_simp
  simp_rw [hc]
  rw [integral_const_mul,integral_comp_mul_left_Ioi f 0 ha,mul_zero,smul_eq_mul]
  change |t|^2*((|t|)⁻¹*(∫ x : ℝ in Ioi 0,(1-cos x)/x^2))=_
  rw [integral_one_sub_cos]
  field_simp

end
end Dedekind.CauchyExponent
