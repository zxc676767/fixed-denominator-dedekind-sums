import Dedekind.StoppedCounts
import Dedekind.SevenStoppedCorrelation

/-! # Joint factorial moments of the actual stopped large-digit counts -/

open Finset Filter
open scoped Classical Topology

namespace Dedekind.SevenStoppedMoments

open SevenStoppedCorrelation StoppedCounts PrimePowerCorrelation

noncomputable section

/-- Each count is taken in the actual stopped Euclidean word of its numerator. -/
def rational (q Q B C k l : ℕ) [NeZero q] : ℝ :=
  mean q (fun x => weight k (digitCount (wordAt q Q x.val) B))
    (fun y => weight l (digitCount (wordAt q Q y.val) C))

/-- The factorial moment of the count under Lebesgue measure on the real cylinders. -/
def continuous (Q B k : ℕ) : ℝ :=
  ∑ w ∈ admissibleWords Q, weight k (digitCount w B)*stoppedWordLength Q w

private theorem reconstruct {q Q B U a : ℕ} (hQ : 1≤Q) (ha : a ∈ units q)
    (hb : digitCount (wordAt q Q a) B ≤ U) (k : ℕ) :
    ∑ i ∈ range (U+1), weight k i*hit q Q (level Q B i) a =
      weight k (digitCount (wordAt q Q a) B) := by
  simp only [hit,mem_level_sample hQ ha,mul_ite,mul_one,mul_zero]
  simp [Finset.mem_range, Nat.lt_succ_iff.mpr hb]

private theorem continuous_eq_side (Q B U k : ℕ)
    (h : ∀ w ∈ admissibleWords Q, digitCount w B ≤ U) :
    continuous Q B k=side U k (fun i => mass Q (level Q B i)) := by
  unfold side mass level
  simp_rw [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w hw
  have hm : digitCount w B<U+1 := Nat.lt_succ_iff.mpr (h w hw)
  simp [mul_ite,hm,mem_range]

private theorem expand_graph (q : ℕ) [NeZero q] (I J : Finset ℕ)
    (c d : ℕ → ℝ) (F G : ℕ → ZMod q → ℝ) :
    mean q (fun x => ∑ i ∈ I, c i*F i x) (fun y => ∑ j ∈ J, d j*G j y) =
    ∑ i ∈ I, ∑ j ∈ J, (c i*d j)*mean q (F i) (G j) := by
  unfold mean
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [Finset.sum_div]
  simp_rw [← Finset.sum_div]
  apply congrArg (fun x : ℝ => x/(q.totient:ℝ))
  calc
    _ = ∑ u : (ZMod q)ˣ, ∑ i ∈ I, ∑ j ∈ J, (c i*d j)*(F i u.val*G j (-(u⁻¹).val)) := by
      apply sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, Finset.sum_mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      exact Finset.sum_comm

private theorem rational_eq_joint (q Q B C U k l : ℕ) [NeZero q] (hQ : 1≤Q)
    (hB : ∀ w ∈ admissibleWords Q, digitCount w B ≤ U)
    (hC : ∀ w ∈ admissibleWords Q, digitCount w C ≤ U) :
    rational q Q B C k l=joint U k l (fun i j => probability q Q (level Q B i) (level Q C j)) := by
  simp only [joint,probability_eq_mean]
  rw [← expand_graph]
  unfold rational mean
  congr 1
  apply sum_congr rfl
  intro u _
  have hu := ((reducedUnitEquiv q).symm u).property
  have hv := ((reducedUnitEquiv q).symm (negInvEquiv q u)).property
  change u.val.val ∈ units q at hu
  change (-(u⁻¹).val).val ∈ units q at hv
  dsimp only
  rw [reconstruct hQ hu (hB _ (wordAt_spec hQ hu).1) k,
    reconstruct hQ hv (hC _ (wordAt_spec hQ hv).1) l]

private theorem cutoff_bounds {α : ℝ} (hα : 0≤α) (ha : α<1/2) (n : ℕ) :
    1 ≤ cutoff α n ∧ cutoff α n ≤ 7^n := by
  have hq : 1≤(7:ℝ)^n := one_le_pow₀ (by norm_num)
  have hlo := Real.one_le_rpow hq hα
  have hhi := Real.rpow_le_rpow_of_exponent_le hq (show α≤1 by linarith)
  rw [Real.rpow_one] at hhi
  refine ⟨Nat.le_floor (by simpa using hlo),?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hq) α)).trans hhi

/-- At every fixed pair of factorial orders the unnormalised moments
factorise up to a vanishing additive error. The digit thresholds can grow
arbitrarily and can differ on the two sides. -/
theorem mixed_factorial_transfer {α : ℝ} (hα : 0≤α) (ha : α<1/2)
    (B C : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 2≤B n) (hC : ∀ᶠ n in atTop, 2≤C n)
    (k l : ℕ) :
    Tendsto (fun n : ℕ => rational (7^n) (cutoff α n) (B n) (C n) k l -
      continuous (cutoff α n) (B n) k*continuous (cutoff α n) (C n) l) atTop (𝓝 0) := by
  obtain ⟨η,hη,hp⟩ := eventual_probability_error α hα ha
  apply squeeze_zero_norm' _ (polynomial_times_power (k+l+2) hη)
  filter_upwards [hp,hB,hC] with n hn hb hc
  let Q := cutoff α n
  obtain ⟨hQ₁,hQ₂⟩ := cutoff_bounds hα ha n
  have heB := fun w (hw : w ∈ admissibleWords Q) => count_le_three_n hQ₂ hb hw
  have heC := fun w (hw : w ∈ admissibleWords Q) => count_le_three_n hQ₂ hc hw
  rw [Real.norm_eq_abs, rational_eq_joint _ _ _ _ (3*n) _ _ hQ₁ heB heC,
    continuous_eq_side _ _ _ k heB, continuous_eq_side _ _ _ l heC]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    joint_error (3*n) k l (fun i j => probability (7^n) Q (level Q (B n) i) (level Q (C n) j))
      (fun i => mass Q (level Q (B n) i)) (fun j => mass Q (level Q (C n) j))
      (fun i _ j _ => hn _ _ (level_sub _ _ i) (level_sub _ _ j))

end
end Dedekind.SevenStoppedMoments
