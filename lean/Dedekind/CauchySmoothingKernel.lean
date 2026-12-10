import Dedekind.CauchyExponent
import Dedekind.Median

/-! # Cauchy smoothing of a sequence of finite empirical measures -/

open Finset Filter MeasureTheory Set Real
open scoped Classical Topology

namespace Dedekind.CauchySmoothing
noncomputable section

variable {ι : Type*}

def mean (S : Finset ι) (X : ι → ℝ) (f : ℝ → ℝ) : ℝ := (∑ a∈S, f (X a))/S.card
def characteristic (S : Finset ι) (X : ι → ℝ) (s : ℝ) : ℂ :=
  (∑ a∈S, Complex.exp (((s*X a:ℝ):ℂ)*Complex.I))/S.card

def poisson (y z : ℝ) : ℝ := y/(y^2+z^2)
def window (y a b z : ℝ) : ℝ := (arctan ((b-z)/y)-arctan ((a-z)/y))/π
def cauchyCDF (t : ℝ) : ℝ := 1/2+arctan t/π

theorem mean_abs {S : Finset ι} {X : ι → ℝ} {f : ℝ → ℝ} {C : ℝ} (hc : 0≤C) (h : ∀ x, |f x|≤C) :
    |mean S X f|≤C := by
  by_cases hs : S.Nonempty
  · have hD : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    rw [mean,abs_div,abs_of_pos hD,div_le_iff₀ hD]
    calc
      _ ≤ ∑ i∈S, |f (X i)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _∈S, C := sum_le_sum (fun i _ => h (X i))
      _ = _ := by simp [mul_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs,mean,hc]

theorem shift_cos (S : Finset ι) (X : ι → ℝ) (s u : ℝ) :
    mean S X (fun z => cos ((z-u)*s)) =
      mean S X (fun z => cos (s*z))*cos (s*u) + mean S X (fun z => sin (s*z))*sin (s*u) := by
  simp only [mean,sub_mul,Real.cos_sub,sum_add_distrib,←sum_mul,add_div]
  simp only [mul_comm s]
  ring

theorem characteristic_parts (S : Finset ι) (X : ι → ℝ) (s : ℝ) :
    (characteristic S X s).re=mean S X (fun z => cos (s*z)) ∧
    (characteristic S X s).im=mean S X (fun z => sin (s*z)) := by
  simp [characteristic,mean,Complex.div_natCast_re,Complex.div_natCast_im,Complex.exp_re,Complex.exp_im]

private theorem integrable_row {y : ℝ} (hy : 0<y) (d : ℝ) :
    IntegrableOn (fun s : ℝ => exp (-y*s)*cos (d*s)) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0).mono' (by fun_prop)
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

theorem smooth_density (S : Finset ι) (X : ι → ℝ) {y : ℝ} (hy : 0<y) (u : ℝ) :
    (∫ s in Ioi (0:ℝ), exp (-y*s)*mean S X (fun z => cos ((z-u)*s))) =
      mean S X (fun z => poisson y (u-z)) := by
  have he (s : ℝ) : exp (-y*s)*mean S X (fun z => cos ((z-u)*s)) =
      (∑ i∈S, exp (-y*s)*cos ((X i-u)*s))/S.card := by rw [mean,mul_div_assoc',mul_sum]
  simp_rw [he]
  rw [integral_div, integral_finset_sum _ (fun i _ => integrable_row hy _)]
  apply congrArg (fun z : ℝ => z/S.card)
  apply sum_congr rfl
  intro i _
  change (∫ s in Ioi (0:ℝ), exp (-y*s)*cos ((X i-u)*s)) = y/(y^2+(u-X i)^2)
  rw [CauchyExponent.laplace_cos hy]
  ring

theorem smooth_density_limit (S : ℕ → Finset ι) (X : ℕ → ι → ℝ)
    (hc : ∀ s : ℝ, Tendsto (fun n => mean (S n) (X n) (fun z => cos (s*z))) atTop (𝓝 (exp (-|s|))))
    (hs : ∀ s : ℝ, Tendsto (fun n => mean (S n) (X n) (fun z => sin (s*z))) atTop (𝓝 0))
    {y : ℝ} (hy : 0<y) (u : ℝ) :
    Tendsto (fun n => mean (S n) (X n) (fun z => poisson y (u-z))) atTop (𝓝 (poisson (1+y) u)) := by
  let F := fun n (s : ℝ) => exp (-y*s)*mean (S n) (X n) (fun z => cos ((z-u)*s))
  let f := fun s : ℝ => exp (-(1+y)*s)*cos (u*s)
  have hlim : Tendsto (fun n => ∫ s in Ioi (0:ℝ), F n s) atTop (𝓝 (∫ s in Ioi (0:ℝ), f s)) := by
    apply tendsto_integral_of_dominated_convergence (fun s => exp (-y*s))
    · intro n
      have hcont : Continuous (F n) := by unfold F mean; fun_prop
      exact hcont.aestronglyMeasurable
    · exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0
    · intro n
      filter_upwards with s
      rw [Real.norm_eq_abs,show F n s = _ from rfl,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (mean_abs zero_le_one (fun _ => abs_cos_le_one _))
    · filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)]
        with s hpos
      have h := (((hc s).mul_const (cos (s*u))).add ((hs s).mul_const (sin (s*u)))).const_mul (exp (-y*s))
      have he : exp (-y*s)*(exp (-s)*cos (s*u)) = f s := by
        rw [←mul_assoc,←exp_add]
        dsimp [f]; congr 2 <;> ring
      change 0<s at hpos
      simpa only [F,shift_cos,abs_of_pos hpos,zero_mul,add_zero,he] using h
  have hzero : (∫ s in Ioi (0:ℝ), f s) = poisson (1+y) u :=
    CauchyExponent.laplace_cos (show 0<1+y by linarith) u
  rw [hzero] at hlim
  exact hlim.congr (fun n => smooth_density _ _ hy u)

private theorem poisson_cont {y : ℝ} (hy : 0<y) (z : ℝ) : Continuous (fun u => poisson y (u-z)) := by
  unfold poisson
  exact continuous_const.div (by fun_prop) (fun u => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (sq_nonneg _)).ne')

theorem window_integral {y : ℝ} (hy : 0<y) (a b z : ℝ) :
    (∫ u in a..b, poisson y (u-z))/π = window y a b z := by
  unfold window
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u _
    have h := Real.hasDerivAt_arctan ((u-z)/y) |>.comp u (((hasDerivAt_id u).sub_const z).div_const y)
    convert h using 1
    dsimp [poisson]
    field_simp [hy.ne',(add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (sq_nonneg (u-z))).ne']
  · exact (poisson_cont hy z).intervalIntegrable ..

theorem smooth_window_limit (S : ℕ → Finset ι) (X : ℕ → ι → ℝ)
    (hc : ∀ s : ℝ, Tendsto (fun n => mean (S n) (X n) (fun z => cos (s*z))) atTop (𝓝 (exp (-|s|))))
    (hs : ∀ s : ℝ, Tendsto (fun n => mean (S n) (X n) (fun z => sin (s*z))) atTop (𝓝 0))
    {y : ℝ} (hy : 0<y) (a b : ℝ) :
    Tendsto (fun n => mean (S n) (X n) (window y a b)) atTop (𝓝 (window (1+y) a b 0)) := by
  let F := fun n (u : ℝ) => mean (S n) (X n) (fun z => poisson y (u-z))
  have hlim : Tendsto (fun n => ∫ u in a..b, F n u) atTop (𝓝 (∫ u in a..b, poisson (1+y) u)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1/y)
    · refine .of_forall (fun n => ?_)
      have hcont : Continuous (F n) :=
        (continuous_finset_sum _ (fun i _ => poisson_cont hy (X n i))).div_const _
      exact hcont.aestronglyMeasurable
    · refine .of_forall (fun n => .of_forall (fun u _ => ?_))
      rw [Real.norm_eq_abs]
      apply mean_abs (by positivity)
      intro z
      unfold poisson
      rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hy]
      nlinarith [sq_nonneg (u-z)]
    · exact intervalIntegrable_const
    · exact .of_forall (fun u _ => smooth_density_limit S X hc hs hy u)
  have hrow (n : ℕ) : (∫ u in a..b, F n u)/π = mean (S n) (X n) (window y a b) := by
    dsimp [F,mean]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum
      (fun i _ => (poisson_cont hy (X n i)).intervalIntegrable ..)]
    simp_rw [←window_integral hy,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    ring
  have hval : (∫ u in a..b, poisson (1+y) u)/π=window (1+y) a b 0 := by
    simpa only [sub_zero] using window_integral (show 0<1+y by linarith) a b 0
  have h := hlim.div_const π
  rw [hval] at h
  exact h.congr hrow

end
end Dedekind.CauchySmoothing
