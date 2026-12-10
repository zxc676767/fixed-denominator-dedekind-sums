import Dedekind.LevyParityFixed

/-! # Joint odd/even exceedance generating functions up to the true denominator cutoff -/

open Finset Filter MeasureTheory
open scoped Topology
namespace Dedekind.ParityPGF
open Gauss StoppedMaximum
open SevenStoppedCorrelation (cutoff)
noncomputable section

def side (h γ : ℝ) (Q N : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  WordTest.side h γ Q (fun w => mark w (N+1) z₁ z₂)

/-- Both tests may use growing lists of digit thresholds. Their actual stationary
one-step losses determine the limit for the entire real stopped dictionary. -/
theorem side_profile_limit {h γ : ℝ} (hh : (h=1∧γ=1) ∨ (h=1/2∧γ=2))
    (Q I : ℕ → ℕ) (c d : ℕ → Profile) (hQ : Tendsto Q atTop atTop) (hI : Tendsto I atTop atTop)
    (hG : ∀ᶠ j in atTop, Good (I j) (c j) ∧ Good (I j) (d j)) {t u v : ℝ} (ht0 : 0<t)
    (ht : Tendsto (fun j => Real.log (Q j)/((I j:ℝ)+1)) atTop (𝓝 t))
    (hc : Tendsto (fun j => ((I j:ℝ)+1)*penalty (c j)) atTop (𝓝 u))
    (hd : Tendsto (fun j => ((I j:ℝ)+1)*penalty (d j)) atTop (𝓝 v)) :
    Tendsto (fun j => WordTest.side h γ (Q j) (wordTest (c j) (d j))) atTop
      (𝓝 (Real.exp (-(t/chi*(u+v)/2)))) := by
  let a := t/chi
  have ha : 0<a := div_pos ht0 chi_pos
  have hγ : 0≤γ := by rcases hh with h | h <;> rw [h.2] <;> norm_num
  have hcont : Continuous (fun k : ℝ => Real.exp (-(k*(u+v)/2))) := by fun_prop
  apply tendsto_order.mpr
  constructor
  · intro v' hv
    obtain ⟨k,hk,hprob⟩ := StoppedPGF.upper_near ((hcont.continuousAt (x:=a)).tendsto.eventually_const_lt hv)
    have hk0 : 0<k := ha.trans hk
    have hratio : t/k<chi := (div_lt_iff₀ hk0).mpr (by
      have h' := (div_lt_iff₀ chi_pos).mp hk
      linarith only [h',mul_comm k chi])
    obtain ⟨hm,htime,hr⟩ := StoppedPGF.clock_scale I Q hI hk0 ht
    let m := StoppedPGF.clock I k
    let B := fun j => StoppedPGF.alphabet (m j)
    have hfit := fixed_profile_limit hh I m c d hI hm hG htime hc hd
    have he := (StoppedPGF.slow_any Q B m hm hr hratio).const_mul γ
    have hlow := hfit.sub he
    simp only [mul_zero,sub_zero] at hlow
    filter_upwards [(tendsto_order.mp hlow).1 v' hprob,hQ.eventually_ge_atTop 1,hG] with j hj hq hg
    apply hj.trans_le
    rw [WordTest.side_scaled _ γ,WordTest.fixed_scaled _ γ,←mul_sub]
    exact mul_le_mul_of_nonneg_left (WordTest.lower_comparison _ hq _ _
      (fun w => test_range w (factor_range hg.1) (factor_range hg.2))
      (fun hw => test_prefix hw (factor_range hg.1) (factor_range hg.2))) hγ
  · intro v' hv
    obtain ⟨k,hk,hk0,hprob⟩ := StoppedPGF.lower_near ha ((hcont.continuousAt (x:=a)).tendsto.eventually_lt_const hv)
    have hratio : chi<t/k := (lt_div_iff₀ hk0).mpr (by
      have h' := (lt_div_iff₀ chi_pos).mp hk
      linarith only [h',mul_comm k chi])
    obtain ⟨hm,htime,hr⟩ := StoppedPGF.clock_scale I Q hI hk0 ht
    let m := StoppedPGF.clock I k
    let B := fun j => StoppedPGF.alphabet (m j)
    have hfit := fixed_profile_limit hh I m c d hI hm hG htime hc hd
    have he := (StoppedPGF.fast_any Q B m hQ hm hr hratio).const_mul γ
    have hm' := ((StoppedPGF.full_dictionary hm).const_sub 1).const_mul γ
    have hhi := (hfit.add hm').add he
    simp only [sub_self,mul_zero,add_zero] at hhi
    filter_upwards [hhi.eventually_lt_const hprob,hG] with j hj hg
    apply lt_of_le_of_lt _ hj
    rw [WordTest.side_scaled _ γ,WordTest.fixed_scaled _ γ,←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (WordTest.upper_comparison _ _ _ _
      (fun w => test_range w (factor_range hg.1) (factor_range hg.2))
      (fun hw => test_prefix hw (factor_range hg.1) (factor_range hg.2))) hγ

theorem single_penalty (I : ℕ → ℕ) (hI : Tendsto I atTop atTop) (z : ℝ) :
    Tendsto (fun j => ((I j:ℝ)+1)*penalty [(I j,z)]) atTop (𝓝 ((1-z)/Real.log 2)) := by
  convert (holeMass_asymptotic.comp hI).const_mul (1-z) using 1
  · ext j; simp [penalty]; ring
  · congr 1; ring

theorem cutoff_window_ratio {α x : ℝ} (hα : 0<α) (hx : 0<x) :
    Tendsto (cutoff α) atTop atTop ∧
    Tendsto (fun j => Real.log (cutoff α j)/((window x j:ℝ)+1)) atTop (𝓝 (α/x)) := by
  let F (j : ℕ) := ((7:ℝ)^j)^α
  have hF : Tendsto F atTop atTop := (tendsto_rpow_atTop hα).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<7))
  refine ⟨tendsto_nat_floor_atTop.comp hF,?_⟩
  have hreal : Tendsto (fun j => (⌊F j⌋₊:ℝ)/F j) atTop (𝓝 1) := by
    simpa using (tendsto_nat_floor_mul_div_atTop (by norm_num : (0:ℝ)≤1)).comp hF
  have hlog : Tendsto (fun j => Real.log ((⌊F j⌋₊:ℝ)/F j)) atTop (𝓝 0) := by
    simpa using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hreal
  have hnorm : Tendsto (fun j => Real.log (cutoff α j)/logQ j) atTop (𝓝 α) := by
    have hs := (hlog.div_atTop logQ_tendsto).add (tendsto_const_nhds (x:=α))
    rw [zero_add] at hs
    apply hs.congr'
    filter_upwards [logQ_tendsto.eventually_gt_atTop 0,hF.eventually_ge_atTop 1] with j hj hfj
    have h0 : 0<F j := zero_lt_one.trans_le hfj
    have hn : 1≤⌊F j⌋₊ := Nat.le_floor (by simpa using hfj)
    have hfloor : (⌊F j⌋₊:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
    have hbase : 0<(7:ℝ)^j := by positivity
    have hFlog : Real.log (F j)=α*logQ j := Real.log_rpow hbase α
    change Real.log ((⌊F j⌋₊:ℝ)/F j)/logQ j+α=Real.log (⌊F j⌋₊:ℝ)/logQ j
    rw [Real.log_div hfloor h0.ne',hFlog]
    field_simp [hj.ne']
    ring
  have hden : Tendsto (fun j => ((window x j:ℝ)+1)/logQ j) atTop (𝓝 x) := by
    simpa only [add_div,add_zero] using (window_div_log hx).add (logQ_tendsto.const_div_atTop (1:ℝ))
  apply (hnorm.div hden hx.ne').congr'
  filter_upwards [logQ_tendsto.eventually_gt_atTop 0] with j hj
  exact div_div_div_cancel_right₀ hj.ne' ..

theorem side_limit {h γ : ℝ} (hh : (h=1∧γ=1) ∨ (h=1/2∧γ=2))
    {α x z₁ z₂ : ℝ} (hα : 0<α) (hx : 0<x) (h₁ : z₁∈Gauss.unitInterval) (h₂ : z₂∈Gauss.unitInterval) :
    Tendsto (fun j => side h γ (cutoff α j) (window x j) z₁ z₂) atTop
      (𝓝 (Real.exp (-(((1-z₁)+(1-z₂))*(α/chi/x)/(2*Real.log 2))))) := by
  let I := window x
  obtain ⟨hQ,ht⟩ := cutoff_window_ratio hα hx
  have hI := window_tendsto hx
  have hh' := side_profile_limit hh (cutoff α) I (fun j => [(I j,z₁)]) (fun j => [(I j,z₂)])
    hQ hI (.of_forall (fun _ => by simpa [Good] using And.intro h₁ h₂))
    (div_pos hα hx) ht (single_penalty I hI z₁) (single_penalty I hI z₂)
  convert hh' using 1
  · ext j
    apply congrArg (WordTest.side h γ (cutoff α j))
    funext w
    change test w (atThreshold (I j+1) z₁) (atThreshold (I j+1) z₂)=
      test w (factor [(I j,z₁)]) (factor [(I j,z₂)])
    rw [funext (factor_single (I j) z₁),funext (factor_single (I j) z₂)]
  · congr 3
    ring

theorem side_full {α x z₁ z₂ : ℝ} (hα : 0<α) (hx : 0<x)
    (h₁ : z₁∈Gauss.unitInterval) (h₂ : z₂∈Gauss.unitInterval) :
    Tendsto (fun j => side 1 1 (cutoff α j) (window x j) z₁ z₂) atTop
      (𝓝 (Real.exp (-(((1-z₁)+(1-z₂))*(α/chi/x)/(2*Real.log 2))))) :=
  side_limit (Or.inl ⟨rfl,rfl⟩) hα hx h₁ h₂

theorem side_half {α x z₁ z₂ : ℝ} (hα : 0<α) (hx : 0<x)
    (h₁ : z₁∈Gauss.unitInterval) (h₂ : z₂∈Gauss.unitInterval) :
    Tendsto (fun j => side (1/2) 2 (cutoff α j) (window x j) z₁ z₂) atTop
      (𝓝 (Real.exp (-(((1-z₁)+(1-z₂))*(α/chi/x)/(2*Real.log 2))))) :=
  side_limit (Or.inr ⟨rfl,rfl⟩) hα hx h₁ h₂

end
end Dedekind.ParityPGF
