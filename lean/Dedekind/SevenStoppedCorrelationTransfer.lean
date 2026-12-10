import Dedekind.SevenStepProduct
import Dedekind.ReducedGridRay
import Dedekind.ReducedGridWordMeasure
import Dedekind.StoppedStep

/-! # Reduced numerators on the negative-inverse graph and stopped interval tests -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology Classical

namespace Dedekind.SevenStoppedCorrelation
open PrimePowerCorrelation (mean sample integral)

noncomputable section

/-- The least nonnegative representative of the negative modular inverse. -/
def inverseNumerator (q a : ℕ) : ℕ := (-((a : ZMod q)⁻¹)).val

def hit (q Q : ℕ) (s : Finset (List ℕ)) (a : ℕ) : ℝ :=
  if a ∈ s.biUnion (stoppedWordSample q Q) then 1 else 0

def pairedNumerators (q Q : ℕ) (s t : Finset (List ℕ)) : Finset ℕ :=
  (units q).filter fun a => a ∈ s.biUnion (stoppedWordSample q Q) ∧
    inverseNumerator q a ∈ t.biUnion (stoppedWordSample q Q)

def probability (q Q : ℕ) (s t : Finset (List ℕ)) : ℝ :=
  ((pairedNumerators q Q s t).card : ℝ) / q.totient

def mass (Q : ℕ) (s : Finset (List ℕ)) : ℝ := ∑ w ∈ s, stoppedWordLength Q w

def step (q Q : ℕ) (s : Finset (List ℕ)) (x : ZMod q) : ℝ :=
  StoppedStep.value Q s ((x.val : ℝ) / q)

theorem step_eq_sample (q Q : ℕ) (s : Finset (List ℕ)) :
    step q Q s = sample q (admissibleWords Q) (StoppedStep.coeff Q s) StoppedStep.left StoppedStep.right :=
  rfl

theorem mass_eq_integral {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    mass Q s = integral (admissibleWords Q) (StoppedStep.coeff Q s) StoppedStep.left StoppedStep.right :=
  (StoppedStep.mean_eq s hs).symm

theorem mass_mem_Icc {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    mass Q s ∈ Set.Icc (0 : ℝ) 1 := by
  change (∑ w ∈ s, stoppedWordLength Q w) ∈ _
  rw [← realStoppedFamily_volume s hs]
  refine ⟨measureReal_nonneg, ?_⟩
  have hsub : (⋃ w ∈ s, realStoppedCell Q w) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨w, hh⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hw, hm⟩ := Set.mem_iUnion.mp hh
    obtain ⟨hl,_,hr⟩ := wordEndpoints_bounds w (mem_admissibleWords.mp (hs hw)).1
    exact ⟨hl.trans_lt hm.1.1, hm.1.2.trans hr⟩
  simpa using (measureReal_mono (μ := volume) hsub (by simp [Real.volume_Ioc]))

private theorem sum_numerators (q : ℕ) [NeZero q] (f : ℕ → ℝ) :
    ∑ u : (ZMod q)ˣ, f u.val.val = ∑ a ∈ units q, f a := by
  calc
    _ = ∑ a : ↑(units q), f a.val :=
      (reducedUnitEquiv q).symm.sum_comp (fun a => f a.val)
    _ = _ := Finset.sum_coe_sort _ _

/-- Negative inversion permutes the actual reduced numerator sample. -/
theorem sum_negative_inverse (q : ℕ) [NeZero q] (f : ℕ → ℝ) :
    ∑ u : (ZMod q)ˣ, f (-(u⁻¹).val).val = ∑ a ∈ units q, f a := by
  rw [← sum_numerators q]
  exact Equiv.sum_comp (PrimePowerCorrelation.negInvEquiv q) (fun u => f u.val.val)

private theorem sum_indicator (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ a ∈ s, if p a then (1 : ℝ) else 0) = ((s.filter p).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

theorem probability_eq_mean (q Q : ℕ) [NeZero q] (s t : Finset (List ℕ)) :
    probability q Q s t =
      mean q (fun x => hit q Q s x.val) (fun y => hit q Q t y.val) := by
  unfold probability mean
  congr 1
  let F := fun a : ℕ => hit q Q s a * hit q Q t (inverseNumerator q a)
  have he (u : (ZMod q)ˣ) : inverseNumerator q u.val.val = (-(u⁻¹).val).val := by
    simp [inverseNumerator, ZMod.inv_coe_unit]
  calc
    ((pairedNumerators q Q s t).card : ℝ) = ∑ a ∈ units q, F a := by
      unfold pairedNumerators
      rw [← sum_indicator (units q) (fun a => a ∈ s.biUnion (stoppedWordSample q Q) ∧
        inverseNumerator q a ∈ t.biUnion (stoppedWordSample q Q))]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h₁ : a ∈ s.biUnion (stoppedWordSample q Q) <;>
        by_cases h₂ : inverseNumerator q a ∈ t.biUnion (stoppedWordSample q Q) <;>
        simp only [F,hit,h₁,h₂,if_true,if_false,and_true,and_false] <;> norm_num
    _ = ∑ u : (ZMod q)ˣ, F u.val.val := (sum_numerators q F).symm
    _ = _ := Finset.sum_congr rfl fun u _ => by simp [F,he]

private theorem numerator_error {q Q : ℕ} (hq : 0 < q) (s : Finset (List ℕ))
    (hs : s ⊆ admissibleWords Q) :
    (∑ a ∈ units q, |hit q Q s a - StoppedStep.value Q s ((a : ℝ)/q)|) ≤
      2 * ((admissibleWords Q).card : ℝ) := by
  let p := fun a : ℕ => StoppedStep.value Q s ((a : ℝ)/q) ≠ hit q Q s a
  calc
    _ = ∑ a ∈ units q, if p a then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rcases StoppedStep.value_zero_or_one s hs ((a : ℝ)/q) with h | h <;>
        by_cases he : a ∈ s.biUnion (stoppedWordSample q Q) <;>
          simp only [p,h,hit,he,if_true,if_false] <;> norm_num
    _ = _ := sum_indicator _ p
    _ ≤ _ := by
      have hn : ((units q).filter p).card ≤ 2 * (admissibleWords Q).card :=
        StoppedStep.sample_disagreements_card_le hq s hs
      exact_mod_cast hn

private theorem prod_error {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by ring_nf
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
        (mul_le_of_le_one_left (abs_nonneg _) hc)

theorem probability_step_error {q Q : ℕ} [NeZero q] (s t : Finset (List ℕ))
    (hs : s ⊆ admissibleWords Q) (ht : t ⊆ admissibleWords Q) :
    |probability q Q s t - mean q (step q Q s) (step q Q t)| ≤
      4 * ((admissibleWords Q).card : ℝ) / q.totient := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let F := fun (s : Finset (List ℕ)) (a : ℕ) => |hit q Q s a - StoppedStep.value Q s ((a : ℝ)/q)|
  rw [probability_eq_mean, mean, mean, ← sub_div, abs_div, abs_of_pos hφ]
  apply div_le_div_of_nonneg_right _ hφ.le
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, (F s u.val.val + F t (-(u⁻¹).val).val) := by
      apply Finset.sum_le_sum
      intro u _
      apply prod_error
      · unfold hit
        split_ifs <;> norm_num
      · have h := StoppedStep.value_mem_Icc s hs ((u.val.val : ℝ)/q)
        exact (abs_of_nonneg h.1).trans_le h.2
    _ = (∑ a ∈ units q, F s a) + ∑ a ∈ units q, F t a := by
      rw [Finset.sum_add_distrib, sum_numerators, sum_negative_inverse]
    _ ≤ _ := by linarith only [numerator_error hq s hs, numerator_error hq t ht]

/-- The independent cutoff in the two stopped words is the same power of the modulus. -/
def cutoff (α : ℝ) (n : ℕ) : ℕ := ⌊((7 : ℝ)^n)^α⌋₊

theorem catalogue_le (α : ℝ) (hα : 0 ≤ α) (n : ℕ) :
    ((admissibleWords (cutoff α n)).card : ℝ) ≤ 16 * ((7 : ℝ)^n)^(2*α) := by
  let q := (7 : ℝ)^n
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hp : 1 ≤ q^α := Real.one_le_rpow hq hα
  have hf : (cutoff α n : ℝ) ≤ q^α := Nat.floor_le (by positivity)
  have hc := admissibleWords_card_le (cutoff α n)
  calc
    _ ≤ (3*(cutoff α n : ℝ)+1)^2 := by exact_mod_cast hc
    _ ≤ (4*q^α)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = 16*q^(2*α) := by rw [two_mul,Real.rpow_add (by dsimp [q]; positivity)]; ring

theorem eventually_catalogue_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 2*α < β) :
    ∀ᶠ n : ℕ in atTop, ((admissibleWords (cutoff α n)).card : ℝ) ≤ ((7 : ℝ)^n)^β := by
  have hbig : Tendsto (fun n : ℕ => ((7 : ℝ)^n)^(β-2*α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [hbig.eventually_ge_atTop 16] with n hn
  calc
    _ ≤ 16*((7 : ℝ)^n)^(2*α) := catalogue_le α hα n
    _ ≤ ((7 : ℝ)^n)^(β-2*α) * ((7 : ℝ)^n)^(2*α) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

theorem endpoint_error_le {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    4*((admissibleWords (cutoff α n)).card : ℝ)/(7^n).totient ≤ 128*((7 : ℝ)^n)^(-(1-2*α)) := by
  let q := (7 : ℝ)^n
  have hq : 0 < q := by dsimp [q]; positivity
  have hφ : 0 < ((7^n).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by positivity))
  have hqφ : q ≤ 2*((7^n).totient : ℝ) := by
    dsimp [q]
    exact_mod_cast PrimePowerFlattening.half_totient n
  have hA := catalogue_le α hα n
  calc
    _ ≤ 4*(16*q^(2*α))/((7^n).totient : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hφ.le
    _ ≤ 128*q^(2*α)/q := by
      apply (div_le_div_iff₀ hφ hq).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hqφ (Real.rpow_nonneg hq.le (2*α))]
    _ = 128*q^(-(1-2*α)) := by
      rw [show -(1-2*α)=2*α-1 by ring, Real.rpow_sub hq, Real.rpow_one]
      ring

theorem endpoint_error_tendsto {α : ℝ} (hα : 0 ≤ α) (ha : α < 1/2) :
    Tendsto (fun n : ℕ => 4*((admissibleWords (cutoff α n)).card : ℝ)/(7^n).totient)
      atTop (𝓝 0) := by
  have hd : 0 < 1-2*α := by linarith
  have hdec : Tendsto (fun n : ℕ => ((7 : ℝ)^n)^(-(1-2*α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hcap := hdec.const_mul 128
  rw [mul_zero] at hcap
  exact squeeze_zero (fun _ => by positivity) (endpoint_error_le hα) hcap

end
end Dedekind.SevenStoppedCorrelation
