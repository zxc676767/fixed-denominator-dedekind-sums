import Dedekind.CauchySmoothingKernel

/-! # From the empirical characteristic function to the standard Cauchy CDF -/

open Finset Filter Set Real
open scoped Classical Topology

namespace Dedekind.CauchySmoothing
noncomputable section
variable {ι : Type*}

private def leakage (y δ : ℝ) : ℝ := (π/2-arctan (δ/y))/π

private theorem leakage_nonneg (y δ : ℝ) : 0≤leakage y δ :=
  div_nonneg (sub_nonneg.mpr (arctan_lt_pi_div_two _).le) pi_pos.le

private theorem window_le_one (y a b z : ℝ) : window y a b z ≤ 1 := by
  rw [window,div_le_one pi_pos]
  linarith only [arctan_lt_pi_div_two ((b-z)/y),neg_pi_div_two_lt_arctan ((a-z)/y)]

private theorem left_leak {t a b y z : ℝ} (hy : 0<y) (hz : t≤z) :
    window y a b z≤leakage y (t-b) := by
  apply div_le_div_of_nonneg_right _ pi_pos.le
  have h := arctan_le_arctan (div_le_div_of_nonneg_right (show b-z≤-(t-b) by linarith) hy.le)
  rw [neg_div,arctan_neg] at h
  linarith only [h,neg_pi_div_two_lt_arctan ((a-z)/y)]

private theorem right_leak {t a b y z : ℝ} (hy : 0<y) (hz : z≤t) :
    window y a b z≤leakage y (a-t) := by
  apply div_le_div_of_nonneg_right _ pi_pos.le
  have h := arctan_le_arctan (div_le_div_of_nonneg_right (show a-t≤a-z by linarith) hy.le)
  linarith only [h,arctan_lt_pi_div_two ((b-z)/y)]

private theorem leakage_limit {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun y => leakage y δ) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun y : ℝ => δ/y) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
  have hA := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp hd
  simpa only [leakage,Function.comp_def,sub_self,zero_div] using (hA.const_sub (π/2)).div_const π

private theorem mean_indicator (S : Finset ι) (X : ι → ℝ) (p : ℝ → Prop) :
    mean S X (fun z => if p z then 1 else 0) = PricingMedian.sampleMass S (fun a => p (X a)) := by
  unfold mean PricingMedian.sampleMass
  rw [Finset.sum_boole]

private theorem mean_control (S : Finset ι) (X : ι → ℝ) (hne : S.Nonempty)
    {f : ℝ → ℝ} (p : ℝ → Prop) (δ : ℝ) (hδ : 0≤δ) (h₁ : ∀ z, f z≤1)
    (h₂ : ∀ z, ¬p z → f z≤δ) :
    mean S X f ≤ PricingMedian.sampleMass S (fun a => p (X a))+δ := by
  rw [←mean_indicator S X p]
  have hD : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hsum : ∑ i∈S, f (X i) ≤ ∑ i∈S, ((if p (X i) then 1 else 0)+δ) := by
    apply sum_le_sum
    intro i _
    by_cases h : p (X i)
    · simp [h]; linarith [h₁ (X i)]
    · simpa only [h,if_false,zero_add] using h₂ (X i) h
  simp only [mean]
  rw [sum_add_distrib] at hsum
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hsum hD.le
    _ = _ := by simp [add_div,hD.ne']

private theorem complement_mass (S : Finset ι) (X : ι → ℝ) (hne : S.Nonempty) (t : ℝ) :
    PricingMedian.sampleMass S (fun i => t<X i) = 1-PricingMedian.sampleMass S (fun i => X i≤t) := by
  have hD : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have h := S.filter_card_add_filter_neg_card_eq_card (fun i => X i≤t)
  have hsum : ((S.filter fun i => X i≤t).card:ℝ)+((S.filter fun i => t<X i).card:ℝ)=S.card := by
    exact_mod_cast (by simpa only [not_le] using h : _)
  have he (p : ι → Prop) : PricingMedian.sampleMass S p = ((S.filter p).card:ℝ)/S.card := by
    unfold PricingMedian.sampleMass
    apply congrArg (fun s : Finset ι => (s.card:ℝ)/S.card)
    ext i; simp
  rw [he,he]
  field_simp [hD.ne']
  linarith

private theorem standard_window (a b : ℝ) : window 1 a b 0 = cauchyCDF b - cauchyCDF a := by
  simp only [window,cauchyCDF,sub_zero,div_one]
  ring

private theorem cdf_atTop : Tendsto cauchyCDF atTop (𝓝 1) := by
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).div_const π).const_add (1/2)
  have hval : (1/2:ℝ)+(π/2)/π=1 := by field_simp [pi_ne_zero]; ring
  exact hval ▸ h

private theorem cdf_atBot : Tendsto cauchyCDF atBot (𝓝 0) := by
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).div_const π).const_add (1/2)
  have hval : (1/2:ℝ)+(-(π/2))/π=0 := by field_simp [pi_ne_zero]; ring
  exact hval ▸ h

private theorem interior_window_limit {δ : ℝ} (hδ : 0<δ) (a b : ℝ) :
    Tendsto (fun y => window (1+y) a b 0-leakage y δ) (𝓝[>] 0) (𝓝 (window 1 a b 0)) := by
  have hh : ContinuousAt (fun y : ℝ => window (1+y) a b 0) 0 := by
    have hden : ContinuousAt (fun y : ℝ => 1+y) 0 := by fun_prop
    have harg (s : ℝ) : ContinuousAt (fun y : ℝ => (s-0)/(1+y)) 0 := continuousAt_const.div hden (by norm_num)
    exact ((Real.continuous_arctan.continuousAt.comp (harg b)).sub
      (Real.continuous_arctan.continuousAt.comp (harg a))).div_const π
  have h : Tendsto (fun y : ℝ => window (1+y) a b 0) (𝓝[>] 0) (𝓝 (window (1+0) a b 0)) :=
    hh.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [add_zero,sub_zero] using h.sub (leakage_limit hδ)

/-- The input consists of the real and imaginary parts of empirical
characteristic functions. No symmetry or uniform integrability is assumed. -/
theorem cdf_of_cos_sin (S : ℕ → Finset ι) (X : ℕ → ι → ℝ)
    (hne : ∀ᶠ n : ℕ in atTop, (S n).Nonempty)
    (hc : ∀ s : ℝ, Tendsto (fun n => mean (S n) (X n) (fun z => cos (s*z))) atTop (𝓝 (exp (-|s|))))
    (hs : ∀ s : ℝ, Tendsto (fun n => mean (S n) (X n) (fun z => sin (s*z))) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n => PricingMedian.sampleMass (S n) (fun i => X n i≤t)) atTop (𝓝 (cauchyCDF t)) := by
  have hcont : Continuous cauchyCDF := continuous_const.add (Real.continuous_arctan.div_const π)
  have cmp (a b δ z : ℝ) (hδ : 0<δ) (hz : z<window 1 a b 0) :
      ∃ y : ℝ, 0<y ∧ ∀ᶠ n : ℕ in atTop, z < mean (S n) (X n) (window y a b)-leakage y δ := by
    have hnear := (interior_window_limit hδ a b).eventually_const_lt hz
    have hp : ∀ᶠ y : ℝ in 𝓝[>] 0, 0<y := self_mem_nhdsWithin
    obtain ⟨y,hyp,hh⟩ := (hp.and hnear).exists
    exact ⟨y,hyp,((smooth_window_limit S X hc hs hyp a b).sub_const (leakage y δ)).eventually_const_lt hh⟩
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have hnear := (hcont.continuousAt (x:=t)).tendsto.eventually_const_lt hz
    have hb' : ∀ᶠ b : ℝ in 𝓝[<] t, b<t ∧ z<cauchyCDF b :=
      (show ∀ᶠ b : ℝ in 𝓝[<] t, b<t from self_mem_nhdsWithin).and (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨b,hbt,hb⟩ := hb'.exists
    obtain ⟨a,ha⟩ := (cdf_atBot.eventually_lt_const (sub_pos.mpr hb)).exists
    have hw : z<window 1 a b 0 := by rw [standard_window]; linarith
    obtain ⟨y,hy,hscore⟩ := cmp a b (t-b) z (sub_pos.mpr hbt) hw
    filter_upwards [hne,hscore] with n hn hh
    have hbnd := mean_control (S n) (X n) hn (fun z => z≤t) (leakage y (t-b))
      (leakage_nonneg ..) (window_le_one y a b) (fun z h => left_leak (a:=a) (b:=b) hy (le_of_not_ge h))
    linarith
  · intro z hz
    have hnear := (hcont.continuousAt (x:=t)).tendsto.eventually_lt_const hz
    have ha' : ∀ᶠ a : ℝ in 𝓝[>] t, t<a ∧ cauchyCDF a<z :=
      (show ∀ᶠ a : ℝ in 𝓝[>] t, t<a from self_mem_nhdsWithin).and (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨a,hat,ha⟩ := ha'.exists
    have hl : 1-z+cauchyCDF a<1 := by linarith
    obtain ⟨b,hb⟩ := (cdf_atTop.eventually_const_lt hl).exists
    have hw : 1-z<window 1 a b 0 := by rw [standard_window]; linarith
    obtain ⟨y,hy,hscore⟩ := cmp a b (a-t) (1-z) (sub_pos.mpr hat) hw
    filter_upwards [hne,hscore] with n hn hh
    have hbnd := mean_control (S n) (X n) hn (fun z => t<z) (leakage y (a-t))
      (leakage_nonneg ..) (window_le_one y a b) (fun z h => right_leak (a:=a) (b:=b) hy (le_of_not_gt h))
    rw [complement_mass _ _ hn] at hbnd
    linarith

/-- The characteristic-function convergence itself implies that the finite
samples are eventually nonempty, by testing it at frequency zero. -/
theorem cdf_of_characteristic (S : ℕ → Finset ι) (X : ℕ → ι → ℝ)
    (h : ∀ s : ℝ, Tendsto (fun n => characteristic (S n) (X n) s) atTop (𝓝 ((exp (-|s|):ℝ):ℂ)))
    (t : ℝ) :
    Tendsto (fun n => PricingMedian.sampleMass (S n) (fun i => X n i≤t)) atTop (𝓝 (1/2+arctan t/π)) := by
  have hr (s : ℝ) : Tendsto (fun n => mean (S n) (X n) (fun z => cos (s*z))) atTop (𝓝 (exp (-|s|))) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp (h s)
    simpa only [Function.comp_def,Complex.ofReal_re,(characteristic_parts _ _ s).1] using hh
  have hi (s : ℝ) : Tendsto (fun n => mean (S n) (X n) (fun z => sin (s*z))) atTop (𝓝 0) := by
    have hh := Complex.continuous_im.continuousAt.tendsto.comp (h s)
    simpa only [Function.comp_def,Complex.ofReal_im,(characteristic_parts _ _ s).2] using hh
  have he := (hr 0).eventually_const_lt (show 0 < exp (-|(0:ℝ)|) by positivity)
  have hne : ∀ᶠ n : ℕ in atTop, (S n).Nonempty := by
    filter_upwards [he] with n hn
    by_contra hh
    simp [Finset.not_nonempty_iff_eq_empty.mp hh,mean] at hn
  exact cdf_of_cos_sin S X hne hr hi t

end
end Dedekind.CauchySmoothing
