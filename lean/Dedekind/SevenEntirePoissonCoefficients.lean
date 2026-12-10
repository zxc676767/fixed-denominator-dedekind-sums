import Dedekind.PoissonMomentTransfer

/-! # Extracting atom probabilities from bounded probability generating functions -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.SevenEntire
open FixedDenominator (poissonMass)
noncomputable section

private theorem empirical_hasSum (q : ℕ) (v : ℕ → ℕ) (f : ℕ → ℝ) :
    HasSum (fun i => PricingMedian.sampleMass (units q) (v · = i) * f i) (average q (fun a => f (v a))) := by
  have h (a : ℕ) : HasSum (fun i : ℕ => if i=v a then f (v a) else 0) (f (v a)) := hasSum_ite_eq _ _
  have hh := (hasSum_sum (s:=units q) (fun a _ => h a)).div_const ((units q).card:ℝ)
  apply hh.congr_fun
  intro i
  have he (a : ℕ) : (if i=v a then f (v a) else 0) = (if v a=i then f i else 0) := by
    by_cases ha : v a=i
    · simp [ha]
    · simp [ha,Ne.symm ha]
  simp_rw [he]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,PricingMedian.sampleMass]
  rw [div_mul_eq_mul_div]
  congr 3
  apply congrArg Finset.card
  ext a
  simp

theorem poisson_pgf (μ z : ℝ) : HasSum (fun i : ℕ => poissonMass μ i*z^i) (Real.exp (-(1-z)*μ)) := by
  have h : HasSum (fun i : ℕ => (μ*z)^i/(i.factorial:ℝ)) (Real.exp (μ*z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  rw [show -(1-z)*μ=(-μ)+μ*z by ring,Real.exp_add]
  exact (h.mul_left (Real.exp (-μ))).congr_fun fun i => by unfold poissonMass; rw [mul_pow]; ring

private theorem residual {p : ℕ → ℝ} {P z t : ℝ} (hp : ∀ i, 0≤p i) (hs : HasSum p t) (ht : t≤1)
    (hP : HasSum (fun i => p i*z^i) P) (hz : 0<z) (hz' : z≤1) (k : ℕ) :
    p k ≤ (P-∑ i∈range k,p i*z^i)/z^k ∧ (P-∑ i∈range k,p i*z^i)/z^k ≤ p k+z := by
  have hR := (hasSum_nat_add_iff' (k+1)).mpr hP
  have hT := ((hasSum_nat_add_iff' (k+1)).mpr hs).mul_right (z^(k+1))
  have hlo : 0≤P-∑ i∈range (k+1),p i*z^i :=
    hasSum_le (fun i => mul_nonneg (hp _) (pow_nonneg hz.le _)) hasSum_zero hR
  have hup : P-∑ i∈range (k+1),p i*z^i ≤ (t-∑ i∈range (k+1),p i)*z^(k+1) :=
    hasSum_le (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hz' (show k+1 ≤ i+(k+1) by omega)) (hp _)) hR hT
  have hnon : 0≤∑ i∈range (k+1),p i := sum_nonneg (fun i _ => hp i)
  have hup' := hup.trans (mul_le_of_le_one_left (pow_nonneg hz.le _) (by linarith : t-(∑ i∈range (k+1),p i)≤1))
  rw [sum_range_succ] at hlo hup'
  refine ⟨(le_div_iff₀ (pow_pos hz _)).mpr (by linarith),(div_le_iff₀ (pow_pos hz _)).mpr ?_⟩
  rw [pow_succ] at hup'
  linarith only [hup',show (p k+z)*z^k=p k*z^k+z^k*z by ring]

/-- On nonnegative coefficient sequences with total mass at most one,
pointwise convergence of generating functions identifies each coefficient. -/
theorem subprobability_coefficients (p : ℕ → ℕ → ℝ) (p' : ℕ → ℝ)
    (hp : ∀ n k,0≤p n k) (hp' : ∀ k,0≤p' k)
    (ht : ∀ᶠ n : ℕ in atTop, ∃ c : ℝ, c≤1 ∧ HasSum (p n) c)
    (ht' : ∃ c : ℝ, c≤1 ∧ HasSum p' c)
    (P : ℕ → ℝ → ℝ) (P' : ℝ → ℝ)
    (hP : ∀ n z,0<z → z<1 → HasSum (fun i => p n i*z^i) (P n z))
    (hP' : ∀ z,0<z → z<1 → HasSum (fun i => p' i*z^i) (P' z))
    (hlim : ∀ z,0<z → z<1 → Tendsto (fun n => P n z) atTop (𝓝 (P' z))) (k : ℕ) :
    Tendsto (fun n => p n k) atTop (𝓝 (p' k)) := by
  obtain ⟨c,hc,hs⟩ := ht'
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let z := min (ε/4) (1/2:ℝ)
    have hz : 0<z := lt_min (by positivity) (by norm_num)
    have hz1 : z<1 := (min_le_right ..).trans_lt (by norm_num)
    have hzε : z≤ε/4 := min_le_left ..
    have hsum := tendsto_finset_sum (range k) (fun i hi => (ih i (mem_range.mp hi)).mul_const (z^i))
    have hrem := ((hlim z hz hz1).sub hsum).div_const (z^k)
    have he := (Metric.tendsto_nhds.mp hrem) (ε/2) (by positivity)
    have hL := residual hp' hs hc (hP' z hz hz1) hz hz1.le k
    filter_upwards [he,ht] with n hn hnq
    obtain ⟨cn,hnc,hsn⟩ := hnq
    have hE := residual (hp n) hsn hnc (hP n z hz hz1) hz hz1.le k
    rw [Real.dist_eq] at hn ⊢
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hn
    exact abs_lt.mpr ⟨by linarith only [hlo,hE.2,hL.1,hzε,hε],by linarith only [hhi,hE.1,hL.2,hzε,hε]⟩

/-- Convergence of the bounded generating functions on `(0,1)` identifies
every atom of the Poisson law on genuine finite reduced-numerator samples. -/
theorem poisson_probabilities_of_pgf {q : ℕ → ℕ} (v : ℕ → ℕ → ℕ) (hq : ∀ᶠ n in atTop, 2≤q n)
    {μ : ℝ} (hμ : 0≤μ) (H : ∀ z : ℝ, 0<z → z<1 →
      Tendsto (fun n => average (q n) (fun a => z^(v n a))) atTop (𝓝 (Real.exp (-(1-z)*μ)))) (k : ℕ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (q n)) (v n · = k)) atTop (𝓝 (poissonMass μ k)) := by
  let p := fun n i => PricingMedian.sampleMass (units (q n)) (v n · = i)
  have hp (n i : ℕ) : 0≤p n i := by dsimp [p,PricingMedian.sampleMass]; positivity
  have hs (n : ℕ) (hn : 2≤q n) : HasSum (p n) 1 := by
    simpa only [p,mul_one,average_const hn] using empirical_hasSum (q n) (v n) (fun _ => 1)
  have hlim (i : ℕ) : 0≤poissonMass μ i := by unfold poissonMass; positivity
  have htotal : HasSum (poissonMass μ) 1 := by simpa only [one_pow,sub_self,neg_zero,zero_mul,Real.exp_zero,mul_one] using poisson_pgf μ 1
  exact subprobability_coefficients p (poissonMass μ) hp hlim
    (hq.mono (fun n hn => ⟨1,le_rfl,hs n hn⟩)) ⟨1,le_rfl,htotal⟩ _ _
    (fun n z _ _ => empirical_hasSum (q n) (v n) (fun i => z^i)) (fun z _ _ => poisson_pgf μ z) H k

end
end Dedekind.SevenEntire
