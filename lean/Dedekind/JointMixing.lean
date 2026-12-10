import Mathlib

/-!
# Counting ℓ² bounds after conditioning on coarse paths

Fine-coordinate laws on paths with a common coarse endpoint may be different.
Summing them preserves an ℓ² bound proportional to their total mass. All norms
here use counting measure, and all estimates are stated with squared norms.
-/

namespace Dedekind.JointMixing

/-- If every row has ℓ² norm at most `K` times its mass, the joint squared
norm is at most `K²` times the squared norm of the coarse marginal. -/
theorem joint_sumsq_of_rows {α β : Type*} (X : Finset α) (Y : Finset β)
    (P : α → β → ℝ) (m : α → ℝ) (K : ℝ)
    (hrow : ∀ x ∈ X, (∑ y ∈ Y, (P x y)^2) ≤ K^2 * (m x)^2) :
    (∑ x ∈ X, ∑ y ∈ Y, (P x y)^2) ≤ K^2 * ∑ x ∈ X, (m x)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hrow

/-- Finite Minkowski in the form needed for unnormalized path masses.
No division by `m i` is necessary, including when that mass vanishes. -/
theorem sum_path_rows_sumsq {ι β : Type*} (I : Finset ι) (Y : Finset β)
    (p : ι → β → ℝ) (m : ι → ℝ) (K : ℝ) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hp : ∀ i ∈ I, (∑ y ∈ Y, (p i y)^2) ≤ K^2 * (m i)^2) :
    (∑ y ∈ Y, (∑ i ∈ I, p i y)^2) ≤ K^2 * (∑ i ∈ I, m i)^2 := by
  have hpair (i j : ι) (hi : i ∈ I) (hj : j ∈ I) :
      (∑ y ∈ Y, p i y * p j y) ≤ K^2*m i*m j := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (sq_nonneg K) (hm i hi)) (hm j hj))
    calc
      _ ≤ (∑ y ∈ Y, (p i y)^2) * ∑ y ∈ Y, (p j y)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Y (p i) (p j)
      _ ≤ (K^2*(m i)^2) * (K^2*(m j)^2) :=
        mul_le_mul (hp i hi) (hp j hj) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  calc
    _ = ∑ y ∈ Y, ∑ i ∈ I, ∑ j ∈ I, p i y * p j y := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ i ∈ I, ∑ y ∈ Y, ∑ j ∈ I, p i y * p j y := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ y ∈ Y, p i y * p j y :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, K^2*m i*m j :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpair i j hi hj))
    _ = (∑ i ∈ I, K^2*m i) * ∑ j ∈ I, m j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← Finset.mul_sum, pow_two (∑ i ∈ I, m i), mul_assoc]

/-- Mass at endpoint `x` after adding all paths that map to it. -/
def coarseMass {ι α : Type*} [DecidableEq α] (I : Finset ι) (endpt : ι → α)
    (m : ι → ℝ) (x : α) : ℝ := ∑ i ∈ I.filter (fun j => endpt j = x), m i

/-- Joint mass at `(x,y)` obtained from the fine-coordinate masses on paths. -/
def jointMass {ι α β : Type*} [DecidableEq α] (I : Finset ι) (endpt : ι → α)
    (p : ι → β → ℝ) (x : α) (y : β) : ℝ :=
  ∑ i ∈ I.filter (fun j => endpt j = x), p i y

/-- These two aggregations do give the true coarse marginal whenever each path
row sums to its declared mass. -/
theorem sum_jointMass {ι α β : Type*} [DecidableEq α] (I : Finset ι) (Y : Finset β)
    (endpt : ι → α) (p : ι → β → ℝ) (m : ι → ℝ)
    (hmass : ∀ i ∈ I, ∑ y ∈ Y, p i y = m i) (x : α) :
    (∑ y ∈ Y, jointMass I endpt p x y) = coarseMass I endpt m x := by
  unfold jointMass coarseMass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i hi => hmass i (Finset.mem_filter.mp hi).1)

/-- Knowing the fine ℓ² estimate after conditioning on the entire path gives
the same bound after grouping paths by endpoint and then taking the joint norm. -/
theorem joint_sumsq_of_path_bounds {ι α β : Type*} [DecidableEq α]
    (I : Finset ι) (X : Finset α) (Y : Finset β) (endpt : ι → α)
    (p : ι → β → ℝ) (m : ι → ℝ) (K : ℝ) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hp : ∀ i ∈ I, (∑ y ∈ Y, (p i y)^2) ≤ K^2 * (m i)^2) :
    (∑ x ∈ X, ∑ y ∈ Y, (jointMass I endpt p x y)^2) ≤
      K^2 * ∑ x ∈ X, (coarseMass I endpt m x)^2 := by
  apply joint_sumsq_of_rows
  intro x _
  apply sum_path_rows_sumsq
  · exact fun i hi => hm i (Finset.mem_filter.mp hi).1
  · exact fun i hi => hp i (Finset.mem_filter.mp hi).1

/-- For conditional laws, only paths of positive mass need an ℓ² estimate.
Zero-weight paths may be assigned any fine-coordinate function. -/
theorem joint_sumsq_of_conditionals {ι α β : Type*} [DecidableEq α]
    (I : Finset ι) (X : Finset α) (Y : Finset β) (endpt : ι → α)
    (f : ι → β → ℝ) (w : ι → ℝ) (K : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hf : ∀ i ∈ I, 0 < w i → (∑ y ∈ Y, (f i y)^2) ≤ K^2) :
    (∑ x ∈ X, ∑ y ∈ Y, (jointMass I endpt (fun i y => w i*f i y) x y)^2) ≤
      K^2 * ∑ x ∈ X, (coarseMass I endpt w x)^2 := by
  apply joint_sumsq_of_path_bounds I X Y endpt _ w K hw
  intro i hi
  by_cases h : w i = 0
  · simp [h]
  · have hpos : 0 < w i := lt_of_le_of_ne (hw i hi) (Ne.symm h)
    simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_comm (K^2)]
    exact mul_le_mul_of_nonneg_left (hf i hi hpos) (sq_nonneg _)

/-- With normalized conditional laws on positive-mass paths, the right hand
side contains the actual row sums of the joint mass. There are no conditions
on the fine-coordinate function of a zero-mass path. -/
theorem joint_sumsq_vs_marginal {ι α β : Type*} [DecidableEq α]
    (I : Finset ι) (X : Finset α) (Y : Finset β) (endpt : ι → α)
    (f : ι → β → ℝ) (w : ι → ℝ) (K : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hnorm : ∀ i ∈ I, 0 < w i → (∑ y ∈ Y, f i y) = 1)
    (hf : ∀ i ∈ I, 0 < w i → (∑ y ∈ Y, (f i y)^2) ≤ K^2) :
    let P := jointMass I endpt (fun i y => w i*f i y)
    (∑ x ∈ X, ∑ y ∈ Y, (P x y)^2) ≤ K^2 * ∑ x ∈ X, (∑ y ∈ Y, P x y)^2 := by
  dsimp only
  have hmass (i : ι) (hi : i ∈ I) : (∑ y ∈ Y, w i*f i y) = w i := by
    by_cases h : w i = 0
    · simp [h]
    · rw [← Finset.mul_sum, hnorm i hi (lt_of_le_of_ne (hw i hi) (Ne.symm h)), mul_one]
  simp_rw [sum_jointMass I Y endpt _ w hmass]
  exact joint_sumsq_of_conditionals I X Y endpt f w K hw hf

end Dedekind.JointMixing
