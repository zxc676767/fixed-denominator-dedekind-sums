import Dedekind.GeneralGridAverage
import Dedekind.GeneralStoppedTrace
import Dedekind.SevenFoldedCorrelation

/-! # Explicit two-end stopped-word probabilities at arbitrary integer denominators -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace Dedekind.GeneralStopped

open SevenStoppedCorrelation (hit step mass)
open SevenFoldedCorrelation (branchProbability branchHit halfMass foldedProbability endsProbability)
open GeneralKloosterman (scale)
open GeneralInverseCorrelation (unitAverage harmonicFactor meshError)
open PrimePowerCorrelation (mean sample)
open AffineWalkVariation (variation gridMask)

noncomputable section

private def l (w : List ℕ) : ℝ := min (StoppedStep.left w) (1/2)
private def r (w : List ℕ) : ℝ := min (StoppedStep.right w) (1/2)

private def lower (q Q : ℕ) (t : Finset (List ℕ)) :=
  sample q (admissibleWords Q) (StoppedStep.coeff Q t) l r

private theorem lower_eval {q Q : ℕ} (t : Finset (List ℕ)) (x : ZMod q) :
    lower q Q t x = if (x.val:ℝ)/q<1/2 then step q Q t x else 0 := by
  by_cases hx : (x.val:ℝ)/q<1/2
  · rw [if_pos hx,SevenStoppedCorrelation.step_eq_sample]
    simp only [lower,sample,l,r,gridMask,min_le_iff,lt_min_iff,hx,not_le.mpr hx,or_false,and_true]
  · simp only [lower,sample,l,r,gridMask,lt_min_iff,hx,and_false,if_false,mul_zero,sum_const_zero]

private def orient {q : ℕ} (upper : Bool) (x : ZMod q) := if upper then -x else x

private theorem orient_var {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (upper : Bool) :
    variation (fun x => f (orient upper x))=variation f := by
  cases upper with
  | false => rfl
  | true =>
    let e := (Equiv.neg (ZMod q)).trans (Equiv.addRight (-1))
    calc
      _ = ∑ x : ZMod q, |f (e x+1)-f (e x)| := by
        apply Finset.sum_congr rfl
        intro x _
        change |f (-(x+1))-f (-x)|=|f ((-x + -1)+1)-f (-x + -1)|
        simp [abs_sub_comm,add_comm]
      _ = _ := Equiv.sum_comp e (fun x => |f (x+1)-f x|)

private theorem branch_eval {q Q : ℕ} [NeZero q] (hQ : 2*Q<q)
    (t : Finset (List ℕ)) (ht : t⊆admissibleWords Q) (upper : Bool) (v : (ZMod q)ˣ) :
    branchHit q Q t upper v.val = lower q Q t (orient upper v.val) := by
  let u := if upper then -v else v
  have hu : (orient upper v.val)=u.val := by cases upper <;> rfl
  have heb : branchHit q Q t upper v.val =
      if 2*u.val.val<q then hit q Q t u.val.val else 0 := by cases upper <;> rfl
  have hc : (u.val.val:ℝ)/q<1/2 ↔ 2*u.val.val<q := by
    rw [div_lt_div_iff₀ (by exact_mod_cast NeZero.pos q) (by norm_num : (0:ℝ)<2),one_mul,mul_comm]
    exact_mod_cast Iff.rfl
  rw [heb,hu,lower_eval]
  simp only [hc,step_eq_hit hQ t ht u]

private theorem prod_error {a b c d : ℝ} (hb : |b|≤1) (hc : |c|≤1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by ring_nf
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
        (mul_le_of_le_one_left (abs_nonneg _) hc)

/-- This explicit error uses divisor counts, a harmonic number and the number of
distinct prime factors. The argument J is the size of the full stopped-word catalogue. -/
def error (q : ℕ) (J : ℝ) : ℝ :=
  scale q*(2*J*harmonicFactor q)*(1+2*J*harmonicFactor q)+2*J*meshError q

/-- A single stopping marginal incurs just the reduced-grid discrepancy. -/
theorem step_average {q Q : ℕ} [NeZero q] (hq : 2≤q)
    (s : Finset (List ℕ)) (hs : s⊆admissibleWords Q) :
    |unitAverage (step q Q s)-mass Q s| ≤ (admissibleWords Q).card*meshError q := by
  rw [SevenStoppedCorrelation.step_eq_sample,SevenStoppedCorrelation.mass_eq_integral s hs]
  exact (GeneralInverseCorrelation.unitAverage_sample hq _ _ _ _ (fun _ hi => StoppedStep.endpoints_bounds hi)).trans
    (mul_le_mul_of_nonneg_right (StoppedStep.sum_abs_coeff_le Q s) (by unfold meshError; positivity))

private theorem lower_average {q Q : ℕ} [NeZero q] (hq : 2≤q) (t : Finset (List ℕ)) :
    |unitAverage (lower q Q t)-halfMass Q t| ≤ (admissibleWords Q).card*meshError q := by
  exact (GeneralInverseCorrelation.unitAverage_sample hq _ _ l r (fun _ hw =>
    ⟨le_min (StoppedStep.endpoints_bounds hw).1 (by norm_num),min_le_min_right _ (StoppedStep.endpoints_bounds hw).2.1,
    (min_le_right ..).trans (by norm_num)⟩)).trans
    (mul_le_mul_of_nonneg_right (StoppedStep.sum_abs_coeff_le Q t) (by unfold meshError; positivity))

theorem branch_average {q Q : ℕ} [NeZero q] (hq : 2≤q) (hQ : 2*Q<q)
    (t : Finset (List ℕ)) (ht : t⊆admissibleWords Q) (b : Bool) :
    |unitAverage (branchHit q Q t b)-halfMass Q t| ≤ (admissibleWords Q).card*meshError q := by
  have hr : unitAverage (branchHit q Q t b)=unitAverage (fun x => lower q Q t (orient b x)) := by
    unfold unitAverage
    exact congrArg (fun z : ℝ => z/q.totient) (sum_congr rfl fun u _ => branch_eval hQ t ht b u)
  rw [hr]
  cases b with
  | false => exact lower_average hq t
  | true => simpa only [orient,if_true,GeneralInverseCorrelation.unitAverage_neg] using lower_average (q:=q) (Q:=Q) hq t

/-- Both signs are uniform at every integer denominator above twice the cutoff. -/
theorem branch_error {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 2*Q<q) (s t : Finset (List ℕ))
    (hs : s⊆admissibleWords Q) (ht : t⊆admissibleWords Q) (upper : Bool) :
    |branchProbability q Q s t upper - mass Q s*halfMass Q t| ≤
      error q ((admissibleWords Q).card:ℝ) := by
  let J := ((admissibleWords Q).card:ℝ)
  let F := step q Q s
  let G := fun y => lower q Q t (orient upper y)
  have hb : branchProbability q Q s t upper=mean q F G := by
    unfold branchProbability mean
    apply congrArg (fun z : ℝ => z/q.totient)
    apply Finset.sum_congr rfl
    intro u _
    dsimp only
    rw [← step_eq_hit hQ s hs u]
    exact congrArg (fun x => F u.val*x) (branch_eval hQ t ht upper (-(u⁻¹)))
  have hG (y : ZMod q) : G y∈Set.Icc (0:ℝ) 1 := by
    dsimp [G]
    rw [lower_eval]
    split
    · exact StoppedStep.value_mem_Icc t ht _
    · exact ⟨le_rfl,zero_le_one⟩
  have hvF : variation F≤2*J := by
    change variation (step q Q s)≤_
    rw [SevenStoppedCorrelation.step_eq_sample]
    exact (PrimePowerCorrelation.raw_variation ..).trans
      (mul_le_mul_of_nonneg_left (StoppedStep.sum_abs_coeff_le Q s) (by norm_num))
  have hvG : variation G≤2*J := by
    change variation (fun y => lower q Q t (orient upper y)) ≤ _
    rw [orient_var]
    exact (PrimePowerCorrelation.raw_variation ..).trans
      (mul_le_mul_of_nonneg_left (StoppedStep.sum_abs_coeff_le Q t) (by norm_num))
  have hFavg : |unitAverage F-mass Q s| ≤ J*meshError q := step_average hq.le s hs
  have hrfl : unitAverage G=unitAverage (lower q Q t) := by
    cases upper with
    | false => rfl
    | true => exact GeneralInverseCorrelation.unitAverage_neg _
  have hGavg : |unitAverage G-halfMass Q t| ≤ J*meshError q := by
    rw [hrfl]
    exact lower_average hq.le t
  have hμ := GeneralInverseCorrelation.unitAverage_mem G hG
  have hm := SevenStoppedCorrelation.mass_mem_Icc s hs
  have h₁ := GeneralInverseCorrelation.covariance F G hG
  have h₂ := (prod_error ((abs_of_nonneg hμ.1).le.trans hμ.2) ((abs_of_nonneg hm.1).le.trans hm.2)).trans
    (add_le_add hFavg hGavg)
  have hscale := GeneralKloosterman.scale_nonneg q
  have hH := GeneralInverseCorrelation.harmonicFactor_nonneg q
  have hF₀ := AffineWalkVariation.variation_nonneg F
  have hG₀ := AffineWalkVariation.variation_nonneg G
  have hC : scale q*(variation F*harmonicFactor q)*(1+variation G*harmonicFactor q) ≤
      scale q*(2*J*harmonicFactor q)*(1+2*J*harmonicFactor q) := by
    gcongr
  rw [hb]
  exact (abs_sub_le (mean q F G) (unitAverage F*unitAverage G) (mass Q s*halfMass Q t)).trans
    ((add_le_add (h₁.trans hC) h₂).trans_eq (by unfold error; dsimp only [J]; ring))

/-- A completely finite bound on the genuine unmodified original word and its literal reversal. -/
theorem ends_error {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 2*Q<q) (s t : Finset (List ℕ))
    (hs : s⊆admissibleWords Q) (ht : t⊆admissibleWords Q) :
    |endsProbability q Q s t -
      volume.real (⋃ w∈s, realStoppedCell Q w)*
        (2*volume.real ((⋃ w∈t, realStoppedCell Q w) ∩ Set.Iic (1/2:ℝ)))|
      ≤ 2*error q ((admissibleWords Q).card:ℝ) := by
  rw [← SevenFoldedCorrelation.sameWordProbability_eq_ends hq hQ s t ht,
    ← SevenFoldedCorrelation.foldedProbability_eq_sameWord hq,SevenFoldedCorrelation.foldedProbability_eq_sum hq,
    ← SevenStoppedCorrelation.mass_eq_volume s hs,← SevenFoldedCorrelation.halfMass_eq_volume t ht]
  have he : branchProbability q Q s t false+branchProbability q Q s t true-mass Q s*(2*halfMass Q t)=
      (branchProbability q Q s t false-mass Q s*halfMass Q t)+(branchProbability q Q s t true-mass Q s*halfMass Q t) := by ring
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add (branch_error hq hQ s t hs ht false)
    (branch_error hq hQ s t hs ht true)).trans_eq (by ring))

/-- The unfolded negative-inverse graph has the two ordinary stopped cylinder masses as factors. -/
theorem inverse_error {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 2*Q<q) (s t : Finset (List ℕ))
    (hs : s⊆admissibleWords Q) (ht : t⊆admissibleWords Q) :
    |SevenStoppedCorrelation.probability q Q s t - mass Q s*mass Q t| ≤
      error q ((admissibleWords Q).card:ℝ) := by
  let J := ((admissibleWords Q).card:ℝ)
  let F := step q Q s
  let G := step q Q t
  have he : SevenStoppedCorrelation.probability q Q s t = mean q F G := by
    rw [SevenStoppedCorrelation.probability_eq_mean]
    unfold mean
    apply congrArg (fun z : ℝ => z/q.totient)
    apply Finset.sum_congr rfl
    intro u _
    exact congrArg₂ (·*·) (step_eq_hit hQ s hs u).symm (step_eq_hit hQ t ht (-(u⁻¹))).symm
  have hvalues (x : ZMod q) : G x∈Set.Icc (0:ℝ) 1 := StoppedStep.value_mem_Icc t ht _
  have hv (u : Finset (List ℕ)) : variation (step q Q u)≤2*J := by
    rw [SevenStoppedCorrelation.step_eq_sample]
    exact (PrimePowerCorrelation.raw_variation ..).trans
      (mul_le_mul_of_nonneg_left (StoppedStep.sum_abs_coeff_le Q u) (by norm_num))
  have hE : 0 ≤ meshError q := by unfold meshError; positivity
  have hmean (u : Finset (List ℕ)) (hu : u⊆admissibleWords Q) :
      |unitAverage (step q Q u)-mass Q u| ≤ J*meshError q := by
    rw [SevenStoppedCorrelation.step_eq_sample,SevenStoppedCorrelation.mass_eq_integral u hu]
    exact (GeneralInverseCorrelation.unitAverage_sample hq.le _ _ _ _ (fun _ hi => StoppedStep.endpoints_bounds hi)).trans
      (mul_le_mul_of_nonneg_right (StoppedStep.sum_abs_coeff_le Q u) hE)
  have hG := GeneralInverseCorrelation.unitAverage_mem G hvalues
  have hS := SevenStoppedCorrelation.mass_mem_Icc s hs
  have h₂ := (prod_error ((abs_of_nonneg hG.1).le.trans hG.2) ((abs_of_nonneg hS.1).le.trans hS.2)).trans
    (add_le_add (hmean s hs) (hmean t ht))
  have hFvar : variation F≤2*J := hv s
  have hGvar : variation G≤2*J := hv t
  have hF₀ := AffineWalkVariation.variation_nonneg F
  have hG₀ := AffineWalkVariation.variation_nonneg G
  have hscale := GeneralKloosterman.scale_nonneg q
  have hH := GeneralInverseCorrelation.harmonicFactor_nonneg q
  have hc : scale q*(variation F*harmonicFactor q)*(1+variation G*harmonicFactor q) ≤
      scale q*(2*J*harmonicFactor q)*(1+2*J*harmonicFactor q) := by gcongr
  rw [he]
  exact (abs_sub_le (mean q F G) (unitAverage F*unitAverage G) (mass Q s*mass Q t)).trans
    ((add_le_add ((GeneralInverseCorrelation.covariance F G hvalues).trans hc) h₂).trans_eq
      (by unfold error; dsimp only [J]; ring))

end
end Dedekind.GeneralStopped
