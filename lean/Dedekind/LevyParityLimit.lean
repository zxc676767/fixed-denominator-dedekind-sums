import Dedekind.LevyParityDictionary

/-! # The joint odd/even Poisson generating function at fixed time -/
open Filter Finset
open scoped Topology
namespace Dedekind.ParityPGF
open Gauss
noncomputable section

theorem denom_tendsto {I : ℕ → ℕ} (hI : Tendsto I atTop atTop) :
    Tendsto (fun j => (I j:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (f:=fun j => (I j:ℝ)) (fun _ => by linarith) (tendsto_natCast_atTop_atTop.comp hI)

theorem remove_scale {I : ℕ → ℕ} (hI : Tendsto I atTop atTop) {f : ℕ → ℝ} {u : ℝ}
    (hf : Tendsto (fun j => ((I j:ℝ)+1)*f j) atTop (𝓝 u)) : Tendsto f atTop (𝓝 0) := by
  apply (hf.div_atTop (denom_tendsto hI)).congr'
  exact .of_forall fun j => mul_div_cancel_left₀ _ (by positivity : (I j:ℝ)+1≠0)

theorem scale_time {I m : ℕ → ℕ} {f : ℕ → ℝ} {t u : ℝ}
    (hm : Tendsto (fun j => (m j:ℝ)/((I j:ℝ)+1)) atTop (𝓝 t))
    (hf : Tendsto (fun j => ((I j:ℝ)+1)*f j) atTop (𝓝 u)) :
    Tendsto (fun j => (m j:ℝ)*f j) atTop (𝓝 (t*u)) := by
  apply (hm.mul hf).congr'
  filter_upwards with j
  have h : (I j:ℝ)+1≠0 := by positivity
  change (m j:ℝ)/((I j:ℝ)+1)*(((I j:ℝ)+1)*f j)=(m j:ℝ)*f j
  field_simp

theorem finite_profile_limit (I B m : ℕ → ℕ) (c d : ℕ → Profile)
    (hI : Tendsto I atTop atTop) (hG : ∀ᶠ j in atTop, Good (I j) (c j) ∧ Good (I j) (d j))
    {t u v : ℝ} (hm : Tendsto (fun j => (m j:ℝ)/((I j:ℝ)+1)) atTop (𝓝 t))
    (hc : Tendsto (fun j => ((I j:ℝ)+1)*penalty (c j)) atTop (𝓝 u))
    (hd : Tendsto (fun j => ((I j:ℝ)+1)*penalty (d j)) atTop (𝓝 v))
    (hB : Tendsto (fun j => (m j:ℝ)*(2/((B j:ℝ)+1))) atTop (𝓝 0))
    {r : ℝ} (hr : r∈Gauss.unitInterval) :
    Tendsto (fun j => finite (B j) (m j) (c j) (d j) r) atTop (𝓝 (Real.exp (-(t*(u+v)/2)))) := by
  let p := fun j => penalty (c j)
  let s := fun j => penalty (d j)
  let H := fun j => holeMass (I j)
  let L := fun j => (125:ℝ)/((I j:ℝ)+1)
  have hp : Tendsto p atTop (𝓝 0) := remove_scale hI hc
  have hs : Tendsto s atTop (𝓝 0) := remove_scale hI hd
  have hH := holeMass_asymptotic.comp hI
  have hHz : Tendsto H atTop (𝓝 0) := remove_scale hI hH
  have hL : Tendsto L atTop (𝓝 0) := tendsto_const_nhds.div_atTop (denom_tendsto hI)
  have hmH : Tendsto (fun j => (m j:ℝ)*H j) atTop (𝓝 (t*(1/Real.log 2))) := scale_time hm hH
  have hsmall : Tendsto (fun j => (m j:ℝ)*(H j*L j+(H j)^2)) atTop (𝓝 0) := by
    convert (hmH.mul hL).add (hmH.mul hHz) using 1
    · ext j; ring
    · simp
  have hmid : Tendsto (fun j => (m j:ℝ)*(p j+s j)/2) atTop (𝓝 (t*(u+v)/2)) := by
    convert ((scale_time hm hc).add (scale_time hm hd)).div_const 2 using 1
    · ext j; dsimp [p,s]; ring
    · ring_nf
  have herr : Tendsto (fun j => if Even (m j) then (0:ℝ) else (p j-s j)/2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun j => |(p j-s j)/2|)
    · filter_upwards with j
      split
      · simpa only [norm_zero] using abs_nonneg ((p j-s j)/2)
      · exact (Real.norm_eq_abs _).le
    · simpa using ((hp.sub hs).div_const 2).abs
  have htime : Tendsto (fun j => total (m j) (p j) (s j)) atTop (𝓝 (t*(u+v)/2)) := by
    simpa only [total_formula,add_zero] using hmid.add herr
  have hstat : Tendsto (fun j => gaussMean (kernel (m j) (c j) (d j))-
      Real.exp (-(total (m j) (p j) (s j)))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun j => (m j:ℝ)*(H j*L j+(H j)^2)) _ hsmall
    filter_upwards [hI.eventually_ge_atTop 4,hG] with j hi hg
    exact poisson_error hi hg.1 hg.2 _
  have hpoint : Tendsto (fun j => kernel (m j) (c j) (d j) r-gaussMean (kernel (m j) (c j) (d j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=L) _ hL
    filter_upwards [hI.eventually_ge_atTop 4,hG] with j hi hg
    simpa using iterate_sub_gaussMean_le (show 0≤(125:ℝ)/((I j:ℝ)+1) by positivity)
      (kernel_lip hi hg.1 hg.2 (m j)) 0 hr
  have hfin : Tendsto (fun j => kernel (m j) (c j) (d j) r-finite (B j) (m j) (c j) (d j) r) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hB
    · filter_upwards [hG] with j hg; exact (finite_error _ _ hg.1 hg.2 hr).1
    · filter_upwards [hG] with j hg; exact (finite_error _ _ hg.1 hg.2 hr).2
  have h := (hpoint.add (hstat.add (Real.continuous_exp.continuousAt.tendsto.comp htime.neg))).sub hfin
  simpa using h

end
end Dedekind.ParityPGF
