import Dedekind.LevyReward

/-! # A bounded correction for the logarithmic Gauss increments -/

open Finset
namespace Dedekind.Levy

open Gauss
noncomputable section

def center : ℝ := gaussMean rewardMean
def smoothBound : ℝ := 52*∑' n, momentWeight n
def correctorBound : ℝ := 125*smoothBound

theorem smoothBound_nonneg : 0 ≤ smoothBound := by
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun n => by unfold momentWeight; positivity))

theorem correctorBound_nonneg : 0 ≤ correctorBound :=
  mul_nonneg (by norm_num) smoothBound_nonneg

/-- Total transient bias in the next `m` steps, when starting at `x`. -/
def correction (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, ((transfer^[j] rewardMean) x - center)

theorem correction_abs (m : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    |correction m x| ≤ correctorBound := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤124/125) (by norm_num)
  have hsum := hg.summable.sum_le_tsum (range m) (fun _ _ => by positivity)
  rw [hg.tsum_eq] at hsum
  have hr : (∑ j ∈ range m, (124/125:ℝ)^j) ≤ 125 := by norm_num at hsum ⊢; exact hsum
  calc
    _ ≤ ∑ j ∈ range m, |(transfer^[j] rewardMean) x - center| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ range m, (124/125:ℝ)^j*smoothBound :=
      sum_le_sum fun j _ => iterate_sub_gaussMean_le smoothBound_nonneg rewardMean_lip j hx
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hr smoothBound_nonneg

private theorem bounded_transition {f : ℝ → ℝ} {x C : ℝ} (hx : x ∈ Gauss.unitInterval)
    (h : ∀ y ∈ Gauss.unitInterval, |f y| ≤ C) :
    Summable (fun n => weight n x*f (branch n x)) := by
  apply Summable.of_norm_bounded ((weights_hasSum hx.1).summable.mul_right C)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg n hx.1)]
  exact mul_le_mul_of_nonneg_left (h _ (branch_mem n hx.1)) (weight_nonneg n hx.1)

private theorem correction_average (m : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    HasSum (fun n => weight n x*correction m (branch n x))
      (correction (m+1) x - (rewardMean x - center)) := by
  induction m with
  | zero => simpa [correction] using (hasSum_zero (β:=ℕ) (α:=ℝ))
  | succ m ih =>
    let f := transfer^[m] rewardMean
    have hn : 0 ≤ (124/125:ℝ)^m*smoothBound := mul_nonneg (by positivity) smoothBound_nonneg
    have hbounded := (iterate_transfer_lipschitz smoothBound_nonneg rewardMean_lip m).bounded hn
    have hav : HasSum (fun n => weight n x*f (branch n x)) (transfer f x) :=
      (bounded_transition hx hbounded).hasSum
    have hc := (weights_hasSum hx.1).mul_right center
    have h := ih.add (hav.sub hc)
    convert h using 1
    · ext n
      simp [correction, sum_range_succ, f]
      ring
    · simp [correction, sum_range_succ, Function.iterate_succ_apply', f]
      ring

def increment (m n : ℕ) (x : ℝ) : ℝ :=
  Real.log (den n x) - center + correction m (branch n x) - correction (m+1) x

theorem increment_average (m : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    HasSum (fun n => weight n x * increment m n x) 0 := by
  have hrew : HasSum (fun n => weight n x * Real.log (den n x)) (rewardMean x) := by
    rw [rewardMean_eq]; exact (reward_summable hx).hasSum
  have h := (((hrew.sub ((weights_hasSum hx.1).mul_right center)).add (correction_average m hx)).sub
    ((weights_hasSum hx.1).mul_right (correction (m+1) x)))
  convert h using 1
  · ext n
    simp [increment]
    ring
  · ring

def driftBound : ℝ := |center|+2*correctorBound
def varianceBound : ℝ := 100*(∑' n, momentWeight n)+2*driftBound^2

theorem varianceBound_nonneg : 0 ≤ varianceBound := by
  have hs : 0 ≤ ∑' n, momentWeight n := tsum_nonneg (fun n => by unfold momentWeight; positivity)
  dsimp [varianceBound]
  positivity

private theorem increment_square_bound (m n : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    weight n x * (increment m n x)^2 ≤
      100*momentWeight n + weight n x*(2*driftBound^2) := by
  let l := Real.log (den n x)
  let d := -center+correction m (branch n x)-correction (m+1) x
  have hd : |d| ≤ driftBound := by
    calc
      _ ≤ |-center+correction m (branch n x)| + |correction (m+1) x| := abs_sub ..
      _ ≤ (|-center|+|correction m (branch n x)|)+|correction (m+1) x| :=
        add_le_add_right (abs_add_le ..) _
      _ ≤ _ := by rw [abs_neg]; unfold driftBound
                  linarith [correction_abs m (branch_mem n hx.1), correction_abs (m+1) hx]
  have hd2 : d^2 ≤ driftBound^2 := by
    calc
      _ = |d|^2 := (sq_abs d).symm
      _ ≤ _ := by gcongr
  have he : increment m n x = l+d := by simp [increment,l,d]; ring
  have hz : (increment m n x)^2 ≤ 2*l^2+2*driftBound^2 := by rw [he]; nlinarith [sq_nonneg (l-d)]
  have ha := mul_le_mul_of_nonneg_left hz (weight_nonneg n hx.1)
  have hsq := square_reward_le n hx
  change weight n x*l^2 ≤ 50*momentWeight n at hsq
  linarith

private theorem increment_square_sum (m : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    Summable (fun n => weight n x*(increment m n x)^2) ∧
      (∑' n, weight n x*(increment m n x)^2) ≤ varianceBound := by
  have hb := (momentWeight_summable.mul_left 100).add ((weights_hasSum hx.1).summable.mul_right (2*driftBound^2))
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg n hx.1) (sq_nonneg _))
    (fun n => increment_square_bound m n hx) hb
  refine ⟨hs,(hs.tsum_le_tsum (fun n => increment_square_bound m n hx) hb).trans_eq ?_⟩
  change (∑' n, (100*momentWeight n+weight n x*(2*driftBound^2))) = _
  rw [(momentWeight_summable.mul_left _).tsum_add ((weights_hasSum hx.1).summable.mul_right _),
    tsum_mul_right, tsum_mul_left, (weights_hasSum hx.1).tsum_eq]
  simp [varianceBound]

/-- The complete one-step square estimate dominates every finite choice of digits. -/
theorem shifted_square (N m : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) (s t : ℝ) (ht : 0 ≤ t) :
    ∑ n ∈ range N, weight n x*((s+increment m n x)^2+t) ≤ s^2+varianceBound+t := by
  obtain ⟨hs,hV⟩ := increment_square_sum m hx
  let V := ∑' n, weight n x*(increment m n x)^2
  have h := (((weights_hasSum hx.1).mul_right (s^2+t)).add
    ((increment_average m hx).mul_left (2*s))).add hs.hasSum
  have hav : HasSum (fun n => weight n x*((s+increment m n x)^2+t)) (s^2+V+t) := by
    convert h using 1
    · ext n
      ring
    · dsimp [V]; ring
  have hp (n : ℕ) : 0 ≤ weight n x*((s+increment m n x)^2+t) :=
    mul_nonneg (weight_nonneg n hx.1) (add_nonneg (sq_nonneg _) ht)
  calc
    _ ≤ ∑' n, weight n x*((s+increment m n x)^2+t) :=
      hav.summable.sum_le_tsum (range N) (fun n _ => hp n)
    _ = _ := hav.tsum_eq
    _ ≤ _ := by change V ≤ varianceBound at hV; linarith

end
end Dedekind.Levy
