import Dedekind.LevyParityKernel

/-! # Finite-error Poisson approximation for alternating threshold profiles -/

open Finset Set Filter MeasureTheory
open scoped Topology
namespace Dedekind.ParityPGF
open Gauss
noncomputable section

private theorem mean_mix (z : ℝ) {f g : ℝ → ℝ} (hf : ContinuousOn f Gauss.unitInterval)
    (hg : ContinuousOn g Gauss.unitInterval) :
    gaussMean (fun x => z*f x+(1-z)*g x) = z*gaussMean f+(1-z)*gaussMean g := by
  have he (x : ℝ) : (z*f x+(1-z)*g x)/(1+x) = z*(f x/(1+x))+(1-z)*(g x/(1+x)) := by ring
  unfold gaussMean
  simp_rw [he]
  have h0 : (0:ℝ)∈Gauss.unitInterval := by simp [Gauss.unitInterval]
  have h1 : (1:ℝ)∈Gauss.unitInterval := by simp [Gauss.unitInterval]
  rw [intervalIntegral.integral_add ((intervalInt (weighted_cont hf) h0 h1).const_mul z)
    ((intervalInt (weighted_cont hg) h0 h1).const_mul (1-z)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

private theorem hole_mono {f g : ℝ → ℝ} (hf : ContinuousOn f Gauss.unitInterval)
    (hg : ContinuousOn g Gauss.unitInterval) (hle : ∀ x ∈ Gauss.unitInterval, f x ≤ g x) (N : ℕ) :
    holeMean N f ≤ holeMean N g := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  have h0 : (0:ℝ)∈Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hb := branch_mem N (le_refl (0:ℝ))
  apply intervalIntegral.integral_mono_on hb.1 (intervalInt (weighted_cont hf) h0 hb)
    (intervalInt (weighted_cont hg) h0 hb)
  exact fun x hx => div_le_div_of_nonneg_right (hle x ⟨hx.1,hx.2.trans hb.2⟩) (by linarith [hx.1])

private theorem short_mean {N : ℕ} {f : ℝ → ℝ} {L : ℝ} (hL : 0≤L) (hf : Lip L f) :
    |gaussMean (shortStep N f)-(1-holeMass N)*gaussMean f|≤holeMass N*L := by
  have h (x : ℝ) (hx : x∈Gauss.unitInterval) : |f x-gaussMean f|≤L := by
    simpa using iterate_sub_gaussMean_le hL hf 0 hx
  have hc := hf.continuousOn_unit hL
  have hlow := hole_mono (f:=fun _ => gaussMean f-L) continuousOn_const hc
    (fun x hx => by linarith [(abs_le.mp (h x hx)).1]) N
  have hhigh := hole_mono (g:=fun _ => gaussMean f+L) hc continuousOn_const
    (fun x hx => by linarith [(abs_le.mp (h x hx)).2]) N
  rw [holeMean_const] at hlow hhigh
  have hs := mean_short_add_hole N hc
  exact abs_le.mpr ⟨by linarith only [hhigh,hs],by linarith only [hlow,hs]⟩

theorem penalty_bounds {I : ℕ} {c : Profile} (hc : Good I c) : 0≤penalty c ∧ penalty c≤holeMass I := by
  induction c with
  | nil => exact ⟨le_rfl,(holeMass_range I).1⟩
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    obtain ⟨⟨hn,hz⟩,hh⟩ := good_cons.mp hc
    have hbranch : branch N 0≤branch I 0 := one_div_le_one_div_of_le (den_pos I (by rfl))
      (by simp only [den,add_zero]; exact_mod_cast Nat.add_le_add_right hn 1)
    have hmass : holeMass N≤holeMass I :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith [(branch_mem N (le_refl (0:ℝ))).1])
        (add_le_add_left hbranch _)) (Real.log_nonneg (by norm_num))
    change 0≤z*penalty c+(1-z)*holeMass N ∧ _
    exact ⟨add_nonneg (mul_nonneg hz.1 (ih hh).1) (mul_nonneg (sub_nonneg.mpr hz.2) (holeMass_range N).1),
      (add_le_add (mul_le_mul_of_nonneg_left (ih hh).2 hz.1)
        (mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hz.2))).trans_eq (by ring)⟩

theorem step_mean {I : ℕ} (hI : 4≤I) {c : Profile} (hc : Good I c) {f : ℝ → ℝ}
    (hf : Lip (125/((I:ℝ)+1)) f) (h0 : f 0∈Gauss.unitInterval) :
    |gaussMean (step c f)-(1-penalty c)*gaussMean f|≤penalty c*(125/((I:ℝ)+1)) := by
  let L : ℝ := 125/((I:ℝ)+1)
  have hL : 0≤L := by dsimp [L]; positivity
  induction c with
  | nil => simp [step,penalty,gaussMean_transfer (hf.continuousOn_unit hL) (hf.bounded hL)]
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    obtain ⟨⟨hn,hz⟩,hh⟩ := good_cons.mp hc
    have hcont := (short_lip (hI.trans hn) hL hf h0).continuousOn_unit
      (add_nonneg (mul_nonneg (by norm_num) hL) (by positivity))
    rw [step,mean_mix z ((step_lip hI hh hf h0).continuousOn_unit hL) hcont,penalty]
    rw [show z*gaussMean (step c f)+(1-z)*gaussMean (shortStep N f)-
        (1-(z*penalty c+(1-z)*holeMass N))*gaussMean f =
      z*(gaussMean (step c f)-(1-penalty c)*gaussMean f)+
        (1-z)*(gaussMean (shortStep N f)-(1-holeMass N)*gaussMean f) by ring]
    calc
      _ ≤ |z*(gaussMean (step c f)-(1-penalty c)*gaussMean f)|+
          |(1-z)*(gaussMean (shortStep N f)-(1-holeMass N)*gaussMean f)| := abs_add_le ..
      _ ≤ z*(penalty c*L)+(1-z)*(holeMass N*L) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (sub_nonneg.mpr hz.2)]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih hh) hz.1)
          (mul_le_mul_of_nonneg_left (short_mean hL hf) (sub_nonneg.mpr hz.2))
      _ = _ := by dsimp [L]; ring

def total : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | m+1, p, r => p+total m r p

theorem total_formula (m : ℕ) (p r : ℝ) :
    total m p r = (m:ℝ)*(p+r)/2+(if Even m then 0 else (p-r)/2) := by
  induction m generalizing p r with
  | zero => simp [total]
  | succ m ih =>
    by_cases he : Even m
    · have hn : ¬Even (m+1) := by simp only [Nat.even_iff] at *; omega
      simp [total,ih,he,hn]; ring
    · have hn : Even (m+1) := by simp only [Nat.even_iff] at *; omega
      simp [total,ih,he,hn]; ring

private theorem bernoulli_exp {p : ℝ} (hp : 0≤p) : |(1-p)-Real.exp (-p)|≤p^2 := by
  have hplus : 0<1+p := by linarith
  have hmin : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hmax : Real.exp (-p) ≤ 1/(1+p) := by
    rw [Real.exp_neg,←one_div]
    exact div_le_div_of_nonneg_left zero_le_one hplus (by linarith [Real.add_one_le_exp p])
  rw [abs_of_nonpos (sub_nonpos.mpr hmin)]
  have hh : 1/(1+p)-(1-p)≤p^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ hplus]
    nlinarith only [mul_nonneg (sq_nonneg p) hp]
  linarith

theorem poisson_error {I : ℕ} (hI : 4≤I) {c d : Profile} (hc : Good I c) (hd : Good I d) (m : ℕ) :
    |gaussMean (kernel m c d)-Real.exp (-(total m (penalty c) (penalty d)))| ≤
      m*(holeMass I*(125/((I:ℝ)+1))+(holeMass I)^2) := by
  let H := holeMass I
  let L : ℝ := 125/((I:ℝ)+1)
  have hL : 0≤L := by dsimp [L]; positivity
  induction m generalizing c d with
  | zero => simp [kernel,total,gaussMean_const]
  | succ m ih =>
    let f := kernel m d c
    let μ := gaussMean f
    let p := penalty c
    let s := total m (penalty d) p
    have hp := penalty_bounds hc
    have hlip := kernel_lip hI hd hc m
    have hr := kernel_range hd hc m
    have hμ : |μ|≤1 := by
      have hlo := gaussMean_mono (f:=fun _ => 0) continuousOn_const (hlip.continuousOn_unit hL)
        (fun x hx => (hr hx).1)
      have hhi := gaussMean_mono (g:=fun _ => 1) (hlip.continuousOn_unit hL) continuousOn_const
        (fun x hx => (hr hx).2)
      rw [gaussMean_const] at hlo hhi
      exact (abs_of_nonneg hlo).trans_le hhi
    have hs := step_mean hI hc hlip (hr (by simp [Gauss.unitInterval]))
    have hprev := ih hd hc
    change |gaussMean (step c f)-Real.exp (-(p+s))| ≤ ((m+1:ℕ):ℝ)*(H*L+H^2)
    rw [neg_add,Real.exp_add]
    have he : gaussMean (step c f)-Real.exp (-p)*Real.exp (-s) =
        (gaussMean (step c f)-(1-p)*μ)+((1-p)-Real.exp (-p))*μ+
        Real.exp (-p)*(μ-Real.exp (-s)) := by ring
    rw [he]
    calc
      _ ≤ (|gaussMean (step c f)-(1-p)*μ|+|((1-p)-Real.exp (-p))*μ|)+
          |Real.exp (-p)*(μ-Real.exp (-s))| := (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
      _ ≤ H*L+H^2+(m:ℝ)*(H*L+H^2) := by
        apply add_le_add
        · apply add_le_add (hs.trans (mul_le_mul_of_nonneg_right hp.2 hL))
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hμ).trans
            ((bernoulli_exp hp.1).trans (pow_le_pow_left₀ hp.1 hp.2 2))
        · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((Real.exp_le_one_iff).mpr (neg_nonpos.mpr hp.1))).trans hprev
      _ = _ := by push_cast; ring

end
end Dedekind.ParityPGF
