import Dedekind.GeneralEntireProfiles
import Dedekind.SevenEntireMaximum
import Dedekind.SevenEntirePoissonCoefficients

/-! # Whole rational count and maximum laws from two-ended separation -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.GeneralEntire
open FixedDenominator (exceed rate poissonMass)
noncomputable section

private theorem count_hits (w : List ℕ) (B : ℕ) :
    (ParityPGF.hits w B).1+(ParityPGF.hits w B).2=digitCount w B := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [ParityPGF.hits,digitCount]; omega

theorem parity_pgf (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hB : BranchControl q)
    {x z₁ z₂ : ℝ} (hx : 0<x) (h₁ : z₁∈Gauss.unitInterval) (h₂ : z₂∈Gauss.unitInterval) :
    Tendsto (fun n => average (q n) fun a => let v := ParityPGF.hits (digits a (q n)) (window x (q n)+1)
      z₁^v.1*z₂^v.2) atTop (𝓝 (Real.exp ((z₁+z₂-2)*(6/(Real.pi^2*x))))) := by
  have h := entire_profile q hq hB hx [(x,z₁)] [(x,z₂)]
    (by simpa [ParityPGF.Valid] using h₁) (by simpa [ParityPGF.Valid] using h₂)
  have he : -(6*Real.log 2/Real.pi^2)*(ParityPGF.rate [(x,z₁)]+ParityPGF.rate [(x,z₂)])=
      (z₁+z₂-2)*(6/(Real.pi^2*x)) := by
    simp only [ParityPGF.rate,mul_zero,zero_add]
    field_simp [hx.ne',(Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.pi_ne_zero]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards with n
  apply congrArg (average (q n))
  funext a
  change ParityPGF.test (digits a (q n)) (ParityPGF.factor [(window x (q n),z₁)])
    (ParityPGF.factor [(window x (q n),z₂)])=_
  rw [funext (ParityPGF.factor_single _ z₁),funext (ParityPGF.factor_single _ z₂)]
  exact ParityPGF.mark_powers _ _ _ _

theorem count_pgf (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hB : BranchControl q)
    {x z : ℝ} (hx : 0<x) (hz : z∈Gauss.unitInterval) :
    Tendsto (fun n => average (q n) (fun a => z^(exceed (q n) a x))) atTop (𝓝 (Real.exp (-(1-z)*rate x))) := by
  have h := parity_pgf q hq hB hx hz hz
  have he : (z+z-2)*(6/(Real.pi^2*x))= -(1-z)*rate x := by unfold rate; ring
  rw [he] at h
  simpa only [←pow_add,count_hits,exceed,window] using h

theorem count_poisson (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hB : BranchControl q)
    {x : ℝ} (hx : 0<x) (k : ℕ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (q n)) (fun a => exceed (q n) a x=k)) atTop
      (𝓝 (poissonMass (rate x) k)) :=
  SevenEntire.poisson_probabilities_of_pgf (fun n a => exceed (q n) a x) (hq.eventually_ge_atTop 2)
    (by unfold rate; positivity) (fun _ h₀ h₁ => count_pgf q hq hB hx ⟨h₀.le,h₁.le⟩) k

theorem maximum_cdf (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hB : BranchControl q) (x : ℝ) :
    Tendsto (fun n => SevenEntire.empiricalCDF (q n) x) atTop
      (𝓝 (if 0<x then Real.exp (-(12/(Real.pi^2*x))) else 0)) := by
  by_cases hx : 0<x
  · rw [if_pos hx]
    have h := count_poisson q hq hB hx 0
    simp only [poissonMass,rate,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] at h
    apply h.congr'
    filter_upwards [hq.eventually_gt_atTop 1] with n hn
    have hlog : 0<Real.log (q n:ℝ) := Real.log_pos (by exact_mod_cast hn)
    unfold SevenEntire.empiricalCDF PricingMedian.sampleMass
    rw [units_card_eq_totient]
    congr 2
    apply congrArg Finset.card
    ext a
    simp only [mem_filter]
    exact and_congr_right fun _ => (FixedDenominator.exceed_zero_iff a hx.le hn.le).trans (div_le_iff₀ hlog).symm
  · rw [if_neg hx]
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [hq.eventually_gt_atTop 1] with n hn
    exact (SevenEntire.empirical_nonpositive hn (le_of_not_gt hx)).symm

end
end Dedekind.GeneralEntire
