import Dedekind.SevenParityCut
import Dedekind.SevenOppositeMoments

/-! # Bounded tests of the two actual stopped words on each parity branch -/

open Finset Filter MeasureTheory
open scoped Classical Topology
namespace Dedekind.SevenParity
open SevenOppositeMoments (stopped stopped_spec stoppedIn_iff)
open SevenFoldedCorrelation (branchProbability halfMass)
open SevenStoppedCorrelation (mass cutoff)

noncomputable section

def selects (upper : Bool) (d : List ℕ) : Prop := if upper then Odd d.length else Even d.length

def branchMean (q Q : ℕ) (upper : Bool) (f g : List ℕ → ℝ) := average q fun a =>
  let d := digits a q
  if selects upper d then f (stopped Q d)*g (stopped Q d.reverse) else 0

def leftMean (Q : ℕ) (f : List ℕ → ℝ) := ∑ w∈admissibleWords Q,f w*stoppedWordLength Q w

def rightMean (Q : ℕ) (g : List ℕ → ℝ) := ∑ w∈admissibleWords Q,
  g w*volume.real (realStoppedCell Q w ∩ Set.Iic (1/2:ℝ))

private def atom (q Q : ℕ) (upper : Bool) (u v : List ℕ) := average q fun a =>
  let d := digits a q
  if selects upper d ∧ u=stopped Q d ∧ v=stopped Q d.reverse then 1 else 0

private theorem atomic_sum (q Q : ℕ) (upper : Bool) (s t : Finset (List ℕ)) (f g : List ℕ → ℝ) :
    (∑ w∈s,∑ v∈t,(f w*g v)*atom q Q upper w v) = average q (fun a => let d := digits a q
      if selects upper d ∧ stopped Q d∈s ∧ stopped Q d.reverse∈t then f (stopped Q d)*g (stopped Q d.reverse) else 0) := by
  unfold atom average
  simp_rw [←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
  apply congrArg (fun b : ℝ => b/(units q).card)
  rw [Finset.sum_comm (s:=s)]
  calc
    _ = ∑ v∈t, ∑ a∈units q, ∑ w∈s, (f w*g v)*(if selects upper (digits a q) ∧
          w=stopped Q (digits a q) ∧ v=stopped Q (digits a q).reverse then 1 else 0) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      by_cases hp : selects upper (digits a q)
      · simp only [hp,true_and]
        by_cases hw : stopped Q (digits a q)∈s <;> by_cases hv : stopped Q (digits a q).reverse∈t <;>
          simp [hw,hv,mul_ite,ite_and]
      · simp [hp]

private theorem atoms_rect {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 1≤Q) (hbig : 2*Q<q)
    (s t : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) (ht : t ⊆ admissibleWords Q) (upper : Bool) :
    (∑ w∈s, ∑ v∈t,atom q Q upper w v)=branchProbability q Q s t upper := by
  let F := fun a => if selects upper (digits a q) ∧ stopped Q (digits a q)∈s ∧
      stopped Q (digits a q).reverse∈t then (1:ℝ) else 0
  have htst : (∑ w∈s,∑ v∈t,atom q Q upper w v)=average q F := by
    simpa only [F,one_mul] using atomic_sum q Q upper s t (fun _=>1) (fun _=>1)
  rw [htst,average,branchProbability,PrimePowerCorrelation.mean,units_card_eq_totient]
  have hsum : (∑ u : (ZMod q)ˣ, F u.val.val)=∑ a∈units q,F a :=
    ((reducedUnitEquiv q).symm.sum_comp (fun a => F a.val)).trans (Finset.sum_coe_sort _ F)
  rw [←hsum]
  apply congrArg (fun b : ℝ => b/q.totient)
  apply sum_congr rfl
  intro u _
  have hu : u.val.val∈units q := ((reducedUnitEquiv q).symm u).property
  have hc := ZMod.val_coe_unit_coprime u
  have hpos : 0<u.val.val := by
    by_contra! h
    have h0 : u.val.val=0 := by omega
    simp [h0] at hc
    omega
  have hword := SevenFoldedCorrelation.stoppedIn_canonicalReverse_iff t ht (digits u.val.val q)
    (digits_canonical hpos u.val.val_lt).1 (by rwa [Continuant.digits_denominator hc])
  rw [SevenFoldedCorrelation.branchHit_at_partner hq,SevenFoldedCorrelation.hit_iff_word hu,
    SevenFoldedCorrelation.hit_iff_word (SevenFoldedCorrelation.folded_mem hq u),
    ReversedUnitWord.digits_folded_partner hq.le u,hword,stoppedIn_iff hQ _ hs,stoppedIn_iff hQ _ ht]
  change (if selects upper (digits u.val.val q) ∧ _ then (1:ℝ) else 0)=_
  unfold selects
  split_ifs <;> simp_all

private theorem right_mass_sum {Q : ℕ} (s : Finset (List ℕ)) (hs : s⊆admissibleWords Q) :
    (∑ w∈s, volume.real (realStoppedCell Q w ∩ Set.Iic (1/2:ℝ)))=halfMass Q s := by
  have hh := SevenOppositeMoments.half_sum s hs
  rw [←mul_sum] at hh
  linarith

private theorem avg_all (q Q : ℕ) (upper : Bool) (f g : List ℕ → ℝ) (hQ : 1≤Q) :
    (∑ w∈admissibleWords Q,∑ v∈admissibleWords Q,(f w*g v)*atom q Q upper w v) = branchMean q Q upper f g := by
  rw [atomic_sum,branchMean]
  congr 1
  funext a
  simp only [(stopped_spec hQ _).1,and_self,and_true]

private theorem weighted_product {ι κ : Type*} (S : Finset ι) (T : Finset κ) (f L : ι → ℝ) (g R : κ → ℝ) :
    (∑ w∈S,∑ v∈T,(f w*g v)*(L w*R v))=(∑ w∈S,f w*L w)*(∑ v∈T,g v*R v) := by
  rw [sum_mul_sum]
  exact sum_congr rfl (fun w _ => sum_congr rfl (fun v _ => by ring))

/-- Each of the two length-parity branches has the same product reference
measure; its right factor has mass one half. -/
theorem finite_branch_error {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 1≤Q) (hbig : 2*Q<q) (E : ℝ) (upper : Bool)
    (herr : ∀ s ⊆ admissibleWords Q,∀ t ⊆ admissibleWords Q,
      |branchProbability q Q s t upper-mass Q s*halfMass Q t|≤E)
    (f g : List ℕ → ℝ) (hf : ∀ w∈admissibleWords Q, f w∈Set.Icc 0 1) (hg : ∀ w∈admissibleWords Q, g w∈Set.Icc 0 1) :
    |branchMean q Q upper f g-leftMean Q f*rightMean Q g|≤E := by
  let A := admissibleWords Q
  let L := stoppedWordLength Q
  let R := fun w => volume.real (realStoppedCell Q w ∩ Set.Iic (1/2:ℝ))
  let K := fun w v => atom q Q upper w v - L w*R v
  have hc (s : Finset (List ℕ)) (hs : s ⊆ A) (t : Finset (List ℕ)) (ht : t ⊆ A) : |∑ w∈s,∑ v∈t,K w v|≤E := by
    simp only [K,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
    rw [atoms_rect hq hQ hbig _ _ hs ht,show (∑ v∈t,R v)=halfMass Q t from right_mass_sum t ht]
    exact herr s hs t ht
  have h := bounded_rectangle A A K E hc f g hf hg
  simp only [K,mul_sub,Finset.sum_sub_distrib] at h
  rw [avg_all q Q upper f g hQ,weighted_product A A f L g R] at h
  exact h

theorem eventually_branch_test {α : ℝ} (hα : 0≤α) (ha : α<1/2) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ upper (f g : List ℕ → ℝ), let Q := cutoff α n
      (∀ w∈admissibleWords Q,f w∈Set.Icc 0 1) → (∀ w∈admissibleWords Q,g w∈Set.Icc 0 1) →
      |branchMean (7^n) Q upper f g-leftMean Q f*rightMean Q g|≤176*((7:ℝ)^n)^(-η) := by
  obtain ⟨η,hη,he⟩ := SevenFoldedCorrelation.eventual_branch_error α hα ha
  have hs := (tendsto_rpow_atTop (by linarith : 0<1-α)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<7))
  refine ⟨η,hη,?_⟩
  filter_upwards [he,hs.eventually_gt_atTop 2,eventually_ge_atTop 1] with n hn hlarge hn1
  have hq : 2<(7:ℕ)^n := lt_of_lt_of_le (by decide : 2<7^1) (Nat.pow_le_pow_right (by decide) hn1)
  have hp : 0<(7:ℝ)^n := by positivity
  have hh : (2:ℝ)*(cutoff α n:ℝ)<(7:ℝ)^n := calc
    _ ≤ 2*((7:ℝ)^n)^α := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hp.le _)) (by norm_num)
    _ < ((7:ℝ)^n)^(1-α)*((7:ℝ)^n)^α := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hp _)
    _ = _ := by rw [←Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  intro upper f g
  dsimp only
  intro hf hg
  exact finite_branch_error hq (SevenOppositeMoments.cutoff_bounds hα ha n).1 (by exact_mod_cast hh) _ upper
    (fun s hs t ht => hn s t upper hs ht) f g hf hg

end
end Dedekind.SevenParity
