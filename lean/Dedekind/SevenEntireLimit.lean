import Dedekind.StoppedMaximumModel

/-! # Combining the two stopped maxima and removing the omitted middle -/

open Filter Finset MeasureTheory
open scoped Topology

namespace Dedekind.SevenEntire
open SevenStoppedCorrelation (cutoff)
open SevenFoldedCorrelation (endsProbability)
open StoppedMaximum (logQ window chi survival stoppedRegion clipped FixedLaw Concentrates)

noncomputable section

def endsAt (α x : ℝ) (n : ℕ) : ℝ :=
  let Q := cutoff α n
  let S := allowed Q (window x n)
  endsProbability (7^n) Q S S

def scaledWhole (x : ℝ) (n : ℕ) : ℝ := whole (7^n) (x*logQ n)

private def endsLaw (α x : ℝ) : ℝ := (survival (α/chi) x)^2

theorem ends_limit_of_models (hlevy : Concentrates) (hfull : FixedLaw 1 1) (hhalf : FixedLaw (1/2) 2)
    {α x : ℝ} (hα : 0<α) (ha : α<1/2) (hx : 0<x) :
    Tendsto (endsAt α x) atTop (𝓝 (endsLaw α x)) := by
  let R := fun n => stoppedRegion (cutoff α n) (window x n)
  have H₁ := StoppedMaximum.stopped_survival_of_laws hlevy (by norm_num : (0:ℝ)≤1) hfull hfull hα hx
  have H₂ := StoppedMaximum.stopped_survival_of_laws hlevy (by norm_num : (0:ℝ)≤2) hhalf hfull hα hx
  have hsub (n : ℕ) : R n ∩ Set.Iic (1:ℝ) = R n := Set.inter_eq_left.mpr (fun x hx =>
    (StoppedMaximum.stop_sub _ _ hx).2)
  have hprod : Tendsto (fun n => volume.real (R n) * (2*volume.real ((R n) ∩ Set.Iic (1/2 : ℝ))))
      atTop (𝓝 (endsLaw α x)) := by
    change Tendsto (fun n => 1*clipped 1 (R n)) atTop _ at H₁
    change Tendsto (fun n => 2*clipped (1/2) (R n)) atTop _ at H₂
    simpa only [endsLaw,sq,clipped,hsub,one_mul] using H₁.mul H₂
  obtain ⟨η,hη,hbound⟩ := SevenFoldedCorrelation.eventual_ends_error α hα.le ha
  have hdec : Tendsto (fun n : ℕ => ((7:ℝ)^n)^(-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hcap := hdec.const_mul 352
  rw [mul_zero] at hcap
  have herr : Tendsto (fun n => endsAt α x n -
      volume.real (R n) * (2*volume.real ((R n) ∩ Set.Iic (1/2 : ℝ)))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hcap
    filter_upwards [hbound] with n hn
    exact hn _ _ (allowed_subset _ _) (allowed_subset _ _)
  simpa only [sub_add_cancel,zero_add] using herr.add hprod

private theorem scaled_sandwich {α x : ℝ} (hα : 0<α) (hx : 0<x) :
    ∀ᶠ n : ℕ in atTop, endsAt α x n - omittedMassAt (7^n) α x ≤ scaledWhole x n ∧
      scaledWhole x n ≤ endsAt α x n := by
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hq.eventually_ge_atTop 2] with n hn
  have hbase : 1≤(7:ℝ)^n := one_le_pow₀ (by norm_num)
  have hQ : 1≤cutoff α n := Nat.le_floor (by simpa using Real.one_le_rpow hbase hα.le)
  have hy : 0≤x*logQ n := mul_nonneg hx.le (Real.log_nonneg hbase)
  have h := finite_sandwich (q:=7^n) hn hQ hy
  simpa only [endsAt,scaledWhole,omittedMassAt,window,cutoff,logQ,Nat.cast_pow,Nat.cast_ofNat] using h

/-- Remove the middle after first taking the denominator limit at fixed α. -/
theorem whole_limit_of_models (hlevy : Concentrates) (hfull : FixedLaw 1 1) (hhalf : FixedLaw (1/2) 2)
    {x : ℝ} (hx : 0<x) :
    Tendsto (scaledWhole x) atTop (𝓝 (Real.exp (-(12/(Real.pi^2*x))))) := by
  have he : endsLaw (1/2) x = Real.exp (-(12/(Real.pi^2*x))) := by
    unfold endsLaw survival chi
    rw [sq,← Real.exp_add]
    congr 1
    field_simp [hx.ne',Real.pi_ne_zero,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  rw [← he]
  have hcont : Continuous (fun α => endsLaw α x) := by unfold endsLaw survival; fun_prop
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heps : 0<ε/3 := by positivity
  obtain ⟨α₀,h₀,hhi,hom⟩ := omittedMassAt_arbitrarily_small hx heps
  have hnear := (Metric.tendsto_nhds.mp (hcont.continuousAt (x:=1/2)).tendsto) (ε/3) heps
  have hpart : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α₀<α ∧ dist (endsLaw α x) (endsLaw (1/2) x)<ε/3 :=
    ((lt_mem_nhds hhi).and hnear).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α<1/2 := self_mem_nhdsWithin
  obtain ⟨α,ha,hα₀,hαnear⟩ := (hh.and hpart).exists
  have hα := h₀.trans hα₀
  have hlim := (Metric.tendsto_nhds.mp (ends_limit_of_models hlevy hfull hhalf hα ha hx)) (ε/3) heps
  filter_upwards [scaled_sandwich hα hx,hq.eventually (hom α hα₀.le ha),hlim] with n hs ho ht
  rw [Real.dist_eq] at hαnear ht ⊢
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hαnear
  obtain ⟨h₃,h₄⟩ := abs_lt.mp ht
  exact abs_lt.mpr ⟨by linarith only [hs.1,ho,h₁,h₃],by linarith only [hs.2,h₂,h₄,hε]⟩

end
end Dedekind.SevenEntire
