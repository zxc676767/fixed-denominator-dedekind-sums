import Dedekind.CauchyStairSample
import Dedekind.CauchySmoothing

/-! # From every fixed finite marked approximation to the full Dedekind-sum CDF -/

open Filter Real Finset
open scoped Topology BigOperators Classical
namespace Dedekind.SevenCauchy

open CauchyStair FixedDenominator
noncomputable section

private def beta : ℝ := 12/π^2
private def err (K : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  |t| * (delta j + beta*(delta j)^2+mesh j) +
  2*(K*(delta j)^2) + 2*(1-exp (-(12/(π^2*high j)))+delta j)

private theorem err_limit (K t : ℝ) : Tendsto (fun j => err K j t) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun j => (delta j)^2) atTop (𝓝 0) := by simpa using delta_limit.pow 2
  have hr : Tendsto (fun j => 12/(π^2*high j)) atTop (𝓝 0) := by
    have h := high_limit.const_div_atTop beta
    convert h using 1
    funext j
    unfold beta; ring
  have hE := continuous_exp.continuousAt.tendsto.comp hr.neg
  have h := (((delta_limit.add (h₂.const_mul beta)).add mesh_limit).const_mul |t|).add
    ((h₂.const_mul K).const_mul 2) |>.add
      ((((tendsto_const_nhds (x:=(1:ℝ))).sub hE).add delta_limit).const_mul 2)
  simpa only [err,mul_zero,add_zero,neg_zero,exp_zero,sub_self] using h

private theorem err_eventual {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop) (K : ℝ) (j : ℕ) (t : ℝ)
    (hcount : Tendsto (fun n => average (Q n) (fun a => (exceed (Q n) a (low j):ℝ)))
      atTop (𝓝 (12/(π^2*low j))))
    (hmax : Tendsto (fun n => SevenEntire.empiricalCDF (Q n) (high j)) atTop (𝓝 (exp (-(12/(π^2*high j))))))
    (hsmall : ∀ᶠ n in atTop, GaussAlternating.smallJumpProbability (Q n) (low j) (delta j)≤K*(delta j)^2) :
    ∀ᶠ n : ℕ in atTop, ‖cf (Q n) (raw (Q n)) t-cf (Q n) (stepped (Q n) j) t‖ ≤ err K j t := by
  have hδ := delta_pos j
  have hcnt := hcount.eventually_lt_const (show 12/(π^2*low j)<12/(π^2*low j)+1 by linarith)
  have hm := (tendsto_const_nhds (x:=(1:ℝ))).sub hmax
  have he := hm.eventually_lt_const (show 1-exp (-(12/(π^2*high j)))<
      1-exp (-(12/(π^2*high j)))+delta j by linarith)
  filter_upwards [hQ.eventually_ge_atTop 2,hcnt,he,hsmall] with n hq hc hM hs
  have hc' : mesh j*(12/(π^2*low j)+1)=beta*(delta j)^2+mesh j := by
    dsimp [mesh,beta,low]
    field_simp [Real.pi_ne_zero,hδ.ne']
  apply (sample_error (Q n) j hq t hδ.le).trans
  have hC := mul_le_mul_of_nonneg_left hc.le (mesh_pos j).le
  rw [hc'] at hC
  unfold err
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t))
    (by linarith)) (by linarith)

private theorem approx_tendsto {F G : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {a : ℂ} {E : ℕ → ℝ}
    (hT : ∀ j,Tendsto (T j) atTop (𝓝 (G j))) (hG : Tendsto G atTop (𝓝 a))
    (hE : Tendsto E atTop (𝓝 0)) (hclose : ∀ᶠ j in atTop, ∀ᶠ n in atTop, ‖F n-T j n‖≤E j) :
    Tendsto F atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj,he,hg⟩ := (hclose.and
    ((hE.eventually_lt_const (show 0<ε/3 by linarith)).and
      (Metric.tendsto_nhds.mp hG (ε/3) (by linarith)))).exists
  filter_upwards [hj,Metric.tendsto_nhds.mp (hT j) (ε/3) (by linarith)] with n hn ht
  have h₁ := dist_triangle (F n) (T j n) a
  have h₂ := dist_triangle (T j n) (G j) a
  rw [←dist_eq_norm] at hn
  linarith

/-- Convergence for every fixed finite grid on a denominator sequence. -/
def StepLawAlong (Q : ℕ → ℕ) : Prop := ∀ j : ℕ, ∀ t : ℝ,
  Tendsto (fun n : ℕ => cf (Q n) (stepped (Q n) j) t) atTop
    (𝓝 ((exp (exponent (low j) (mesh j) (bins j) t):ℝ):ℂ))

def StepLaw : Prop := StepLawAlong (fun n => 7^n)

theorem raw_cf_along {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop) (h : StepLawAlong Q)
    (hcount : ∀ x : ℝ, 0<x → Tendsto (fun n => average (Q n) (fun a => (exceed (Q n) a x:ℝ)))
      atTop (𝓝 (12/(π^2*x))))
    (hmax : ∀ x : ℝ, 0<x → Tendsto (fun n => SevenEntire.empiricalCDF (Q n) x)
      atTop (𝓝 (exp (-(12/(π^2*x))))))
    (K : ℝ) (hsmall : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      GaussAlternating.smallJumpProbability (Q n) (low j) (delta j)≤K*(delta j)^2) (t : ℝ) :
    Tendsto (fun n => cf (Q n) (raw (Q n)) t) atTop (𝓝 ((exp (-(6/π)*|t|):ℝ):ℂ)) := by
  apply approx_tendsto (fun j => h j t) _ (err_limit K t)
    (hsmall.mono fun j hj => err_eventual hQ K j t (hcount _ (low_pos j)) (hmax _ (high_pos j)) hj)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (continuous_exp.continuousAt.tendsto.comp (exponent_limit t))

theorem cdf_of_raw_along {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    (h : ∀ t : ℝ, Tendsto (fun n => cf (Q n) (raw (Q n)) t) atTop (𝓝 ((exp (-(6/π)*|t|):ℝ):ℂ))) (x : ℝ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (Q n))
      (fun a => scaledSum (Q n) a≤x)) atTop (𝓝 (FixedDenominator.cauchyCDF x)) := by
  apply CauchySmoothing.cdf_of_characteristic
  intro t
  let u := t*(π/6)
  have hr := h u
  have hval : -(6/π)*|u| = -|t| := by
    rw [show |u|=|t| * (π/6) by dsimp [u]; rw [abs_mul,abs_of_nonneg (by positivity : 0≤π/6)]]
    field_simp [Real.pi_ne_zero]
  rw [hval] at hr
  have hlog : Tendsto (fun n => log (Q n:ℝ)) atTop atTop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hQ)
  have hb : Tendsto (fun n => |t| * (π/2)/log (Q n:ℝ)) atTop (𝓝 0) := hlog.const_div_atTop _
  have hA : Tendsto (fun n => cf (Q n) (scaledSum (Q n)) t - cf (Q n) (raw (Q n)) u) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [hQ.eventually_ge_atTop 2] with n hn
    let q := Q n
    have hL : 0<log (q:ℝ) := log_pos (by exact_mod_cast hn)
    have he : cf q (raw q) u=cf q (fun a => π/6*raw q a) t := by
      unfold cf
      congr 1
      apply sum_congr rfl
      intro a _
      unfold phase u
      rw [mul_assoc]
    rw [he]
    apply (cf_sub_le ..).trans
    rw [← average_const hn (|t| * (π/2)/log (q:ℝ))]
    apply Dedekind.average_mono
    intro a ha
    have hB := normalized_alternating_bound_units hn ha
    have hid : scaledSum q a-π/6*raw q a =
        (π/6/log (q:ℝ))*(normalizedSum a q-(alternating (digits a q):ℝ)) := by
      unfold scaledSum raw normalizedSum
      ring
    apply (phase_lip t _ _).trans
    rw [hid,abs_mul,abs_of_nonneg (by positivity : 0≤π/6/log (q:ℝ))]
    calc
      _ ≤ |t| * (π/6/log (q:ℝ)*3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) (abs_nonneg t)
      _ = _ := by ring
  change Tendsto (fun n => cf (Q n) (scaledSum (Q n)) t) atTop (𝓝 _)
  simpa only [sub_add_cancel,zero_add] using hA.add hr

theorem raw_cf_of_steps (h : StepLaw) (t : ℝ) :
    Tendsto (fun n : ℕ => cf (7^n) (raw (7^n)) t) atTop (𝓝 ((exp (-(6/π)*|t|):ℝ):ℂ)) := by
  apply raw_cf_along (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<7)) h _
    (fun _ hx => SevenEntire.entire_maximum_cdf hx) (504000000000/log 7) _ t
  · intro x hx
    simpa only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,pow_one] using
      SevenEntire.entire_factorial_moment hx 1
  · have hp : Tendsto (fun j => (delta j)^3) atTop (𝓝 0) := by simpa using delta_limit.pow 3
    filter_upwards [hp.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with j hj
    have hcut : low j≤delta j/2 := by
      calc
        _ = delta j*(delta j)^3 := by unfold low; ring
        _ ≤ delta j*(1/2) := mul_le_mul_of_nonneg_left hj.le (delta_pos j).le
        _ = _ := by ring
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    apply (GaussAlternating.seven_small_jump_bound hn (low_pos j).le (delta_pos j) hcut).trans_eq
    unfold low
    field_simp

theorem cdf_of_steps (h : StepLaw) (x : ℝ) :
    Tendsto (fun n : ℕ => PricingMedian.sampleMass (units (7^n))
      (fun a => scaledSum (7^n) a≤x)) atTop (𝓝 (FixedDenominator.cauchyCDF x)) :=
  cdf_of_raw_along (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)) (raw_cf_of_steps h) x

end
end Dedekind.SevenCauchy
