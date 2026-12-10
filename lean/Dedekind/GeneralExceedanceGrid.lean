import Dedekind.GeneralExceedanceAtoms

/-! # Marginals of the two literal stopped ends over every reduced numerator grid -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.GeneralExceedance
open SevenOppositeMoments (stopped stopped_spec stoppedIn_iff)
open SevenFoldedCorrelation (stoppedIn endsProbability branchProbability branchHit halfMass)
open SevenStoppedCorrelation (hit mass step)
open GeneralStopped (cutoff)
open GeneralEntire (window)
open GeneralInverseCorrelation (unitAverage meshError)
open StoppedCounts (level level_sub)
open FixedDenominator PricingMedian
noncomputable section

def readEnd (back : Bool) (q Q a : ℕ) : List ℕ :=
  stopped Q (if back then (digits a q).reverse else digits a q)

def endCount (back : Bool) (α x : ℝ) (q a : ℕ) : ℕ :=
  digitCount (readEnd back q (cutoff α q) a) (window x q+1)

private theorem sum_units {q : ℕ} [NeZero q] (f : ℕ→ℝ) :
    ∑ u : (ZMod q)ˣ,f u.val.val = ∑ a∈units q,f a :=
  ((reducedUnitEquiv q).symm.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ _)

theorem mass_units {q : ℕ} [NeZero q] (P : ℕ→Prop) :
    sampleMass (units q) P=(∑ u : (ZMod q)ˣ, if P u.val.val then (1:ℝ) else 0)/q.totient := by
  rw [sum_units (fun a => if P a then (1:ℝ) else 0),←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,sampleMass,units_card_eq_totient]

private theorem all_hit {q Q : ℕ} (hQ : 1≤Q) {a : ℕ} (ha : a∈units q) :
    hit q Q (admissibleWords Q) a=1 := by
  rw [SevenFoldedCorrelation.hit_iff_word ha,if_pos]
  exact (stoppedIn_iff hQ _ Subset.rfl _).mpr (stopped_spec hQ _).1

private theorem event_left {q Q : ℕ} [NeZero q] (hQ : 1≤Q) (h2Q : 2*Q<q)
    (s : Finset (List ℕ)) (hs : s⊆admissibleWords Q) :
    sampleMass (units q) (fun a => readEnd false q Q a∈s)=unitAverage (step q Q s) := by
  rw [mass_units,unitAverage]
  apply congrArg (fun z : ℝ=>z/q.totient)
  apply sum_congr rfl
  intro u _
  have hu : u.val.val∈units q := ((reducedUnitEquiv q).symm u).property
  rw [GeneralStopped.step_eq_hit h2Q s hs u,SevenFoldedCorrelation.hit_iff_word hu,
    stoppedIn_iff hQ s hs]
  simp [readEnd]

private theorem right_event {q Q : ℕ} [NeZero q] (hQ : 1≤Q)
    (s : Finset (List ℕ)) (hs : s⊆admissibleWords Q) :
    sampleMass (units q) (fun a => readEnd true q Q a∈s)=endsProbability q Q (admissibleWords Q) s := by
  rw [mass_units,endsProbability]
  apply congrArg (fun z : ℝ => z/q.totient)
  calc
    _ = ∑ u : (ZMod q)ˣ, if stoppedIn Q (admissibleWords Q) (digits u.val.val q) ∧
        stoppedIn Q s (digits u.val.val q).reverse then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro u _
      simp only [stoppedIn_iff hQ _ Subset.rfl,stoppedIn_iff hQ s hs,(stopped_spec hQ _).1,true_and]
      simp [readEnd]
    _ = _ := by rw [←Finset.sum_filter]; simp

private theorem branch_full {q Q : ℕ} [NeZero q] (hQ : 1≤Q) (s : Finset (List ℕ)) (b : Bool) :
    branchProbability q Q (admissibleWords Q) s b=unitAverage (branchHit q Q s b) := by
  unfold branchProbability PrimePowerCorrelation.mean unitAverage
  apply congrArg (fun z : ℝ=>z/q.totient)
  calc
    _ = ∑ u : (ZMod q)ˣ,branchHit q Q s b (PrimePowerCorrelation.negInvEquiv q u).val := by
      apply sum_congr rfl
      intro u _
      have hu : u.val.val∈units q := ((reducedUnitEquiv q).symm u).property
      simp only [all_hit hQ hu,one_mul,PrimePowerCorrelation.negInvEquiv_val]
    _ = _ := (PrimePowerCorrelation.negInvEquiv q).sum_comp (fun u => branchHit q Q s b u.val)

theorem right_grid {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 1≤Q) (h2Q : 2*Q<q)
    (s : Finset (List ℕ)) (hs : s⊆admissibleWords Q) :
    |sampleMass (units q) (fun a => readEnd true q Q a∈s)-2*halfMass Q s|≤
      2*((admissibleWords Q).card*meshError q) := by
  rw [right_event hQ s hs,←SevenFoldedCorrelation.sameWordProbability_eq_ends hq h2Q _ _ hs,
    ←SevenFoldedCorrelation.foldedProbability_eq_sameWord hq,
    SevenFoldedCorrelation.foldedProbability_eq_sum hq,branch_full hQ,branch_full hQ]
  let A := fun b => unitAverage (branchHit q Q s b)-halfMass Q s
  have he : unitAverage (branchHit q Q s false)+unitAverage (branchHit q Q s true)-2*halfMass Q s=A false+A true := by dsimp [A]; ring
  rw [he,two_mul]
  exact (abs_add_le ..).trans (add_le_add (GeneralStopped.branch_average hq.le h2Q s hs false)
    (GeneralStopped.branch_average hq.le h2Q s hs true))

private theorem bound_tendsto {α : ℝ} (hα : 0≤α) (ha : α<1/2) :
    Tendsto (fun q => 2*((admissibleWords (cutoff α q)).card*meshError q)) atTop (𝓝 0) := by
  have h := (wordCatalogue_error_tendsto hα ha).const_mul 2
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun q => by unfold meshError; positivity) _ h
  filter_upwards with q
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hj : ((admissibleWords (cutoff α q)).card:ℝ)≤((3*⌊(q:ℝ)^α⌋₊+1:ℕ):ℝ)^2 := by
    exact_mod_cast admissibleWords_card_le (cutoff α q)
  apply mul_le_mul hj _ (by unfold meshError; positivity) (by positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Both stopped counts have a Poisson marginal at the same rate on every
sequence of integer denominators, with no joint distribution assumption. -/
theorem end_atoms (back : Bool) {α x : ℝ} (hα : 0<α) (ha : α<1/2) (hx : 0<x) (i : ℕ) :
    Tendsto (fun q => sampleMass (units q) (fun a => endCount back α x q a=i)) atTop
      (𝓝 (poissonMass (α*rate x) i)) := by
  let h : ℝ := if back then 1/2 else 1
  let γ : ℝ := if back then 2 else 1
  have hh : (h=1∧γ=1)∨(h=1/2∧γ=2) := by cases back <;> simp [h,γ]
  have hc := continuous_atoms hh hα hx i
  have hd : Tendsto (fun q => sampleMass (units q) (fun a => endCount back α x q a=i)-
      atom h γ (cutoff α q) (window x q+1) i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (bound_tendsto hα.le ha)
    filter_upwards [eventually_gt_atTop 2] with q hq
    letI : NeZero q := ⟨by omega⟩
    let Q := cutoff α q
    let S := level Q (window x q+1) i
    obtain ⟨hQ,_,h2Q⟩ := GeneralEntire.cutoff_geometry hα ha hq
    have he : (fun a => endCount back α x q a=i)=(fun a => readEnd back q Q a∈S) := by
      funext a
      exact propext (by simp [S,level,endCount,Q,readEnd,(stopped_spec hQ _).1])
    rw [Real.norm_eq_abs,he]
    cases back with
    | true => simpa only [h,γ,if_true,atom_half] using right_grid hq hQ h2Q S (level_sub ..)
    | false =>
      have hh := GeneralStopped.step_average (Q:=Q) hq.le S (level_sub ..)
      rw [←event_left hQ h2Q S (level_sub ..)] at hh
      change |sampleMass (units q) (fun a => readEnd false q Q a∈S)-atom 1 1 Q (window x q+1) i|≤_
      rw [atom_full]
      exact hh.trans (le_mul_of_one_le_left (by unfold meshError; positivity) (by norm_num))
  simpa only [sub_add_cancel,zero_add] using hd.add hc

end
end Dedekind.GeneralExceedance
