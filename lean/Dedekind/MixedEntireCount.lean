import Dedekind.GeneralEntireCount
import Dedekind.MixedStoppedScale

/-! # Whole rational Poisson and Fréchet laws at 7ⁿ times a subpower cofactor -/

open Filter
open scoped Classical Topology
namespace Dedekind.MixedEntire
open MixedWalk (SubpowerCofactor)
open GeneralStopped (cutoff)
open SevenStoppedCorrelation (mass)
open SevenFoldedCorrelation (branchProbability halfMass)
noncomputable section

def denom (a : ℕ→ℕ) (n : ℕ) := a n*7^n

theorem denom_tendsto_along {a e : ℕ→ℕ} (he : Tendsto e atTop atTop)
    (ha : ∀ᶠ n : ℕ in atTop,0<a n) : Tendsto (fun n => a n*7^(e n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁:=fun n : ℕ => (7:ℕ)^(e n)) ?_
    ((Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<7)).comp he)
  exact ha.mono fun n hn => Nat.le_mul_of_pos_left _ hn

theorem denom_tendsto {a : ℕ→ℕ} (ha : ∀ᶠ n : ℕ in atTop,0<a n) : Tendsto (denom a) atTop atTop :=
  denom_tendsto_along (e:=id) tendsto_id ha

/-- All extra factors of 7 in the cofactor are absorbed into the primary
power. Thus the full cofactor need only be eventually positive and subpower. -/
theorem branch_control_subpower_along {a e : ℕ→ℕ} (he : Tendsto e atTop atTop)
    (ha : ∀ᶠ n : ℕ in atTop,0<a n)
    (hsub : ∀ ρ : ℝ, 0<ρ → ∀ᶠ n : ℕ in atTop, (a n:ℝ)≤((7:ℝ)^(e n))^ρ) :
    GeneralEntire.BranchControl (fun n => a n*7^(e n)) := by
  intro α hα hhalf
  obtain ⟨ρ,C,η,hρ,_,hη,hb⟩ := MixedWalk.eventual_branch_power α hα.le hhalf
  have t := ((tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop.comp (denom_tendsto_along he ha))).const_mul C
  rw [mul_zero] at t
  refine ⟨fun n => C*(((a n*7^(e n):ℕ):ℝ)^(-η)),t,?_⟩
  let N := fun n => e n+(a n).factorization 7
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (f:=e) (fun n => Nat.le_add_right _ _) he
  filter_upwards [hN.eventually hb,hsub ρ hρ,ha] with n hn hsmall hpos
  let b := ordCompl[7] (a n)
  have hp : 0<b := Nat.ordCompl_pos 7 hpos.ne'
  letI : NeZero b := ⟨hp.ne'⟩
  have hcop : b.Coprime 7 := (Nat.coprime_ordCompl (by decide : Nat.Prime 7) hpos.ne').symm
  have hbs : (b:ℝ)≤((7:ℝ)^(N n))^ρ :=
    (Nat.cast_le.mpr (Nat.ordCompl_le _ _)).trans (hsmall.trans
      (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hρ.le))
  have heq : b*7^(N n)=a n*7^(e n) := by
    have hh : 7^(a n).factorization 7*b=a n := Nat.ordProj_mul_ordCompl_eq_self _ _
    change b*7^(e n+(a n).factorization 7)=a n*7^(e n)
    rw [pow_add]
    exact (show b*(7^(e n)*7^(a n).factorization 7)=(7^(a n).factorization 7*b)*7^(e n) by ring).trans
      (congrArg (fun k => k*7^(e n)) hh)
  let P := fun M : ℕ => ∀ [NeZero M] (s t : Finset (List ℕ)) (u : Bool),s⊆admissibleWords (cutoff α M) →
    t⊆admissibleWords (cutoff α M) → |branchProbability M (cutoff α M) s t u-
      mass (cutoff α M) s*halfMass (cutoff α M) t|≤C*(M:ℝ)^(-η)
  have hh : P (b*7^(N n)) := by
    intro _ s t u hs ht
    exact hn b hcop hbs s t hs ht u
  change P (a n*7^(e n))
  rw [←heq]
  exact @hh

theorem branch_control {a : ℕ→ℕ} (ha : ∀ᶠ n : ℕ in atTop,0<a n) (hsub : SubpowerCofactor a) :
    GeneralEntire.BranchControl (denom a) :=
  branch_control_subpower_along (e:=id) tendsto_id ha hsub

theorem subpower_along_of_log {a e : ℕ→ℕ} (he : Tendsto e atTop atTop) (ha : ∀ᶠ n : ℕ in atTop,0<a n)
    (hl : Tendsto (fun n : ℕ => Real.log (a n:ℝ)/(e n:ℝ)) atTop (𝓝 0)) :
    ∀ ρ : ℝ, 0<ρ → ∀ᶠ n : ℕ in atTop, (a n:ℝ)≤((7:ℝ)^(e n))^ρ := by
  intro ρ hρ
  have h7 := Real.log_pos (by norm_num : (1:ℝ)<7)
  filter_upwards [ha,hl.eventually_lt_const (mul_pos hρ h7),he.eventually (eventually_gt_atTop (0:ℕ))] with n han hn hp
  have hn' : 0<(e n:ℝ) := Nat.cast_pos.mpr hp
  have hx := (div_lt_iff₀ hn').mp hn
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr han) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_pow]
  nlinarith only [hx]

theorem subpower_of_log {a : ℕ→ℕ} (ha : ∀ᶠ n : ℕ in atTop,0<a n)
    (hl : Tendsto (fun n : ℕ => Real.log (a n:ℝ)/(n:ℝ)) atTop (𝓝 0)) : SubpowerCofactor a :=
  subpower_along_of_log (e:=id) tendsto_id ha hl

/-- Arbitrary diverging primary exponents, including jumps and repetitions. -/
theorem branch_control_along {a e : ℕ→ℕ} (he : Tendsto e atTop atTop) (ha : ∀ᶠ n : ℕ in atTop,0<a n)
    (hl : Tendsto (fun n : ℕ => Real.log (a n:ℝ)/(e n:ℝ)) atTop (𝓝 0)) :
    GeneralEntire.BranchControl (fun n => a n*7^(e n)) :=
  branch_control_subpower_along he ha (subpower_along_of_log he ha hl)

theorem constant_subpower (a : ℕ) : SubpowerCofactor (fun _ => a) := by
  intro ρ hρ
  exact ((tendsto_rpow_atTop hρ).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<7))).eventually_ge_atTop (a:ℝ)

theorem count_poisson {a : ℕ→ℕ} (ha : ∀ᶠ n : ℕ in atTop,0<a n) (hs : SubpowerCofactor a)
    {x : ℝ} (hx : 0<x) (k : ℕ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (denom a n)) (fun b => FixedDenominator.exceed (denom a n) b x=k))
      atTop (𝓝 (FixedDenominator.poissonMass (12/(Real.pi^2*x)) k)) :=
  GeneralEntire.count_poisson (denom a) (denom_tendsto ha) (branch_control ha hs) hx k

theorem maximum_cdf {a : ℕ→ℕ} (ha : ∀ᶠ n : ℕ in atTop,0<a n) (hs : SubpowerCofactor a) (x : ℝ) :
    Tendsto (fun n => SevenEntire.empiricalCDF (denom a n) x) atTop
      (𝓝 (if 0<x then Real.exp (-(12/(Real.pi^2*x))) else 0)) :=
  GeneralEntire.maximum_cdf (denom a) (denom_tendsto ha) (branch_control ha hs) x

theorem count_fixed {a : ℕ} (ha : 0<a) {x : ℝ} (hx : 0<x) (k : ℕ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (a*7^n)) (fun b => FixedDenominator.exceed (a*7^n) b x=k))
      atTop (𝓝 (FixedDenominator.poissonMass (12/(Real.pi^2*x)) k)) :=
  count_poisson (.of_forall fun _ => ha) (constant_subpower a) hx k

theorem maximum_fixed {a : ℕ} (ha : 0<a) (x : ℝ) :
    Tendsto (fun n => SevenEntire.empiricalCDF (a*7^n) x) atTop
      (𝓝 (if 0<x then Real.exp (-(12/(Real.pi^2*x))) else 0)) :=
  maximum_cdf (.of_forall fun _ => ha) (constant_subpower a) x

end
end Dedekind.MixedEntire
