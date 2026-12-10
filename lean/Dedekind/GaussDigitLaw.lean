import Dedekind.GaussRareDigit

/-! # Quantitative approximation of the stationary Gauss digit count -/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators

namespace Dedekind.Gauss

noncomputable section

def holeMean (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..branch N 0, f x/(1+x))/Real.log 2

def holeMass (N : ℕ) : ℝ := Real.log (1+branch N 0)/Real.log 2

private theorem hzero : (0:ℝ) ∈ unitInterval := by simp [unitInterval]
private theorem hone : (1:ℝ) ∈ unitInterval := by simp [unitInterval]
private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem holeMass_range (N : ℕ) : holeMass N ∈ unitInterval := by
  have h := branch_mem N (le_refl (0:ℝ))
  have hpos : 0 < 1+branch N 0 := by linarith [h.1]
  exact ⟨div_nonneg (Real.log_nonneg (by linarith [h.1])) log_two_pos.le,
    (div_le_one log_two_pos).2 (Real.log_le_log hpos (by linarith [h.2]))⟩

theorem holeMean_const (N : ℕ) (c : ℝ) : holeMean N (fun _ => c) = c*holeMass N := by
  let s := branch N 0
  have hs := (branch_mem N (le_refl (0:ℝ))).1
  have hi : (∫ x in (0:ℝ)..s, 1/(1+x)) = Real.log (1+s) := calc
    _ = ∫ x in (1:ℝ)..1+s, 1/x := by
      convert intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := s) (fun x : ℝ => 1/x) 1 using 1
      ring_nf
    _ = _ := by rw [integral_one_div_of_pos (by norm_num) (show 0 < 1+s by dsimp [s]; linarith)]
                simp
  unfold holeMean holeMass
  simp_rw [show ∀ x : ℝ, c/(1+x) = c*(1/(1+x)) from fun _ => by ring]
  rw [intervalIntegral.integral_const_mul, hi, mul_div_assoc]

private theorem holeMean_mono {f g : ℝ → ℝ} (hf : ContinuousOn f unitInterval)
    (hg : ContinuousOn g unitInterval) (hle : ∀ x ∈ unitInterval, f x ≤ g x) (N : ℕ) :
    holeMean N f ≤ holeMean N g := by
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  have hb := branch_mem N (le_refl (0:ℝ))
  apply intervalIntegral.integral_mono_on hb.1 (intervalInt (weighted_cont hf) hzero hb)
    (intervalInt (weighted_cont hg) hzero hb)
  intro x hx
  exact div_le_div_of_nonneg_right (hle x ⟨hx.1,hx.2.trans hb.2⟩) (by linarith [hx.1])

theorem mean_short_add_hole (N : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) :
    gaussMean (shortStep N f) + holeMean N f = gaussMean f := by
  have hi := partial_integral N hf
  change (∫ x in (0:ℝ)..1, ∑ n ∈ range N, weight n x*f (branch n x)/(1+x)) = _ at hi
  unfold gaussMean holeMean shortStep
  simp_rw [Finset.sum_div]
  rw [hi, ← add_div, add_comm]
  congr 1
  have hb := branch_mem N (le_refl (0:ℝ))
  exact intervalIntegral.integral_add_adjacent_intervals (intervalInt (weighted_cont hf) hzero hb)
    (intervalInt (weighted_cont hf) hb hone)

private theorem mean_mix (z : ℝ) {f g : ℝ → ℝ} (hf : ContinuousOn f unitInterval)
    (hg : ContinuousOn g unitInterval) :
    gaussMean (fun x => z*f x+(1-z)*g x) = z*gaussMean f+(1-z)*gaussMean g := by
  have he (x : ℝ) : (z*f x+(1-z)*g x)/(1+x) = z*(f x/(1+x))+(1-z)*(g x/(1+x)) := by ring
  unfold gaussMean
  simp_rw [he]
  rw [intervalIntegral.integral_add ((intervalInt (weighted_cont hf) hzero hone).const_mul z)
    ((intervalInt (weighted_cont hg) hzero hone).const_mul (1-z)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem hole_error {N : ℕ} {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : Lip L f) :
    |holeMean N f-holeMass N*gaussMean f| ≤ holeMass N*L := by
  have h (x : ℝ) (hx : x ∈ unitInterval) : |f x-gaussMean f| ≤ L := by
    simpa using iterate_sub_gaussMean_le hL hf 0 hx
  have hc := hf.continuousOn_unit hL
  have hlo := holeMean_mono (f := fun _ => gaussMean f-L) continuousOn_const hc
    (fun x hx => by linarith [(abs_le.mp (h x hx)).1]) N
  have hhi := holeMean_mono (g := fun _ => gaussMean f+L) hc continuousOn_const
    (fun x hx => by linarith [(abs_le.mp (h x hx)).2]) N
  rw [holeMean_const] at hlo hhi
  exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩

private theorem pgf_mean_step {N : ℕ} (hN : 4 ≤ N) {z : ℝ} (hz : z ∈ unitInterval) (m : ℕ) :
    |gaussMean (digitPGF N z (m+1))-(1-(1-z)*holeMass N)*gaussMean (digitPGF N z m)| ≤
      (1-z)*holeMass N*(125/((N:ℝ)+1)) := by
  let f := digitPGF N z m
  let L : ℝ := 125/((N:ℝ)+1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hf : Lip L f := digitPGF_lip hN hz m
  have hs := mean_short_add_hole N (hf.continuousOn_unit hL)
  have ht := gaussMean_transfer (hf.continuousOn_unit hL) (hf.bounded hL)
  have hmix := mean_mix z ((transfer_lipschitz hL hf).continuousOn_unit (by positivity))
    ((short_lip hN hL hf (digitPGF_range N hz m hzero)).continuousOn_unit (by positivity))
  have he : gaussMean (digitPGF N z (m+1)) = gaussMean f-(1-z)*holeMean N f := by
    change gaussMean ((markedStep N z)^[m+1] (fun _ => 1)) = _
    rw [Function.iterate_succ_apply']
    change gaussMean (fun x => z*transfer f x+(1-z)*shortStep N f x) = _
    rw [hmix, ht]
    linear_combination (1-z)*hs
  rw [he]
  change |gaussMean f-(1-z)*holeMean N f-(1-(1-z)*holeMass N)*gaussMean f| ≤ _
  rw [show gaussMean f-(1-z)*holeMean N f-(1-(1-z)*holeMass N)*gaussMean f =
      -((1-z)*(holeMean N f-holeMass N*gaussMean f)) by ring,
    abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hole_error hL hf) (sub_nonneg.mpr hz.2)

/-- Finite time comparison with the binomial generating function, uniform in z. -/
theorem digitPGF_binomial_error {N : ℕ} (hN : 4 ≤ N) {z : ℝ} (hz : z ∈ unitInterval) (m : ℕ) :
    |gaussMean (digitPGF N z m)-(1-(1-z)*holeMass N)^m| ≤
      m*((1-z)*holeMass N)*(125/((N:ℝ)+1)) := by
  let p := (1-z)*holeMass N
  have hp : 0 ≤ p := mul_nonneg (sub_nonneg.mpr hz.2) (holeMass_range N).1
  have hb : 0 ≤ 1-p := sub_nonneg.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hz.2)
    (holeMass_range N).2).trans (sub_le_self 1 hz.1))
  induction m with
  | zero => simp [digitPGF,gaussMean_const]
  | succ m ih =>
    let s := gaussMean (digitPGF N z m)
    let t := gaussMean (digitPGF N z (m+1))
    change |t-(1-p)^(m+1)| ≤ _
    have he : t-(1-p)^(m+1) = (t-(1-p)*s)+(1-p)*(s-(1-p)^m) := by rw [pow_succ]; ring
    rw [he]
    have ha : |(1-p)*(s-(1-p)^m)| ≤ |s-(1-p)^m| := by
      rw [abs_mul,abs_of_nonneg hb]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hp)
    calc
      _ ≤ |t-(1-p)*s|+|(1-p)*(s-(1-p)^m)| := abs_add_le ..
      _ ≤ p*(125/((N:ℝ)+1))+(m*p)*(125/((N:ℝ)+1)) := add_le_add (pgf_mean_step hN hz m) (ha.trans ih)
      _ = _ := by push_cast; dsimp [p]; ring

theorem holeMass_asymptotic : Tendsto (fun N : ℕ => ((N:ℝ)+1)*holeMass N) atTop
    (𝓝 (1/Real.log 2)) := by
  have hd : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun N : ℕ => (N:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_mul_log_one_add_div_atTop 1).comp hd).div_const (Real.log 2)
  simpa only [holeMass,branch,den,add_zero,Function.comp_apply,mul_div_assoc] using h

private theorem bernoulli_exp_error {p : ℝ} (hp : p ∈ unitInterval) (m : ℕ) :
    |(1-p)^m-Real.exp (-((m:ℝ)*p))| ≤ (m:ℝ)*p^2 := by
  have hplus : 0 < 1+p := by linarith [hp.1]
  have hmin : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hmax : Real.exp (-p) ≤ 1/(1+p) := by
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hplus (by linarith [Real.add_one_le_exp p])
  have herr : |(1-p)-Real.exp (-p)| ≤ p^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hmin)]
    have hh : (1/(1+p))-(1-p) ≤ p^2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hplus]
      nlinarith only [mul_nonneg (sq_nonneg p) hp.1]
    linarith
  have hbase : max |1-p| |Real.exp (-p)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_pos (Real.exp_pos _)]
    exact max_le (sub_le_self _ hp.1) ((Real.exp_le_one_iff).2 (neg_nonpos.mpr hp.1))
  have hpow : max |1-p| |Real.exp (-p)| ^ (m-1) ≤ 1 :=
    pow_le_one₀ ((abs_nonneg (1-p)).trans (le_max_left _ _)) hbase
  rw [show -((m:ℝ)*p) = (m:ℝ)*(-p) by ring, Real.exp_nat_mul]
  calc
    _ ≤ |(1-p)-Real.exp (-p)| * m * max |1-p| |Real.exp (-p)| ^ (m-1) := abs_pow_sub_pow_le ..
    _ ≤ |(1-p)-Real.exp (-p)| * m := mul_le_of_le_one_right (by positivity) hpow
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg (α := ℝ) m)

/-- The stationary one-sided digit count has the Poisson generating function
at every z in [0,1], for arbitrary time and threshold sequences of this scale. -/
theorem gauss_digit_poisson_pgf (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) {t : ℝ}
    (hm : Tendsto (fun j => (m j:ℝ)/((N j:ℝ)+1)) atTop (𝓝 t))
    {z : ℝ} (hz : z ∈ unitInterval) :
    Tendsto (fun j => gaussMean (digitPGF (N j) z (m j))) atTop
      (𝓝 (Real.exp (-((1-z)*t/Real.log 2)))) := by
  let p (j : ℕ) := (1-z)*holeMass (N j)
  have hd : Tendsto (fun j : ℕ => (N j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ => (N j:ℝ)) (fun _ => by linarith)
      (tendsto_natCast_atTop_atTop.comp hN)
  have hnz (j : ℕ) : (N j:ℝ)+1 ≠ 0 := by positivity
  have hs := holeMass_asymptotic.comp hN
  have hscaled : Tendsto (fun j => ((N j:ℝ)+1)*p j) atTop (𝓝 ((1-z)/Real.log 2)) := by
    convert hs.const_mul (1-z) using 1
    · ext j; dsimp [p]; ring
    · congr 1
      ring
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := hscaled.div_atTop hd
    apply h.congr'
    exact Eventually.of_forall (fun j => mul_div_cancel_left₀ _ (hnz j))
  have hmp : Tendsto (fun j => (m j:ℝ)*p j) atTop (𝓝 ((1-z)*t/Real.log 2)) := by
    convert hm.mul hscaled using 1
    · ext j
      field_simp [hnz j]
    · congr 1
      ring
  have hpar (j : ℕ) : p j ∈ unitInterval :=
    ⟨mul_nonneg (sub_nonneg.mpr hz.2) (holeMass_range _).1,
      (mul_le_of_le_one_right (sub_nonneg.mpr hz.2) (holeMass_range _).2).trans (sub_le_self 1 hz.1)⟩
  have hL : Tendsto (fun j : ℕ => (125:ℝ)/((N j:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
  have herr : Tendsto (fun j => gaussMean (digitPGF (N j) z (m j))-Real.exp (-((m j:ℝ)*p j)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun j => ((m j:ℝ)*p j)*(125/((N j:ℝ)+1))+((m j:ℝ)*p j)*p j)
    · filter_upwards [hN.eventually_ge_atTop 4] with j hj
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |gaussMean (digitPGF (N j) z (m j))-(1-p j)^(m j)|+
              |(1-p j)^(m j)-Real.exp (-((m j:ℝ)*p j))| := abs_sub_le ..
        _ ≤ (m j:ℝ)*p j*(125/((N j:ℝ)+1))+(m j:ℝ)*(p j)^2 :=
          add_le_add (digitPGF_binomial_error hj hz _) (bernoulli_exp_error (hpar j) (m j))
        _ = _ := by ring
    · simpa using (hmp.mul hL).add (hmp.mul hp)
  simpa using herr.add (Real.continuous_exp.continuousAt.tendsto.comp hmp.neg)

/-- A maximum at or below threshold N is the case z=0. -/
theorem gauss_maximum_survival (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) {t : ℝ}
    (hm : Tendsto (fun j => (m j:ℝ)/((N j:ℝ)+1)) atTop (𝓝 t)) :
    Tendsto (fun j => gaussMean (digitPGF (N j) 0 (m j))) atTop (𝓝 (Real.exp (-t/Real.log 2))) := by
  simpa [neg_div] using gauss_digit_poisson_pgf N m hN hm hzero

end
end Dedekind.Gauss
