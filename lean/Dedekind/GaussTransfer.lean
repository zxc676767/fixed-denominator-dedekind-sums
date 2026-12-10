import Mathlib

/-!
# The Gauss transfer operator on the unit interval

Digit `n+1` has inverse branch `1/(n+1+x)`. Its normalized Gauss
weight is the difference of two explicit tail probabilities. Completing
the partial sum by a point mass at zero keeps every cutoff stochastic.
-/

open Filter Finset Set
open scoped Topology BigOperators

namespace Dedekind.Gauss

noncomputable section

abbrev unitInterval : Set ℝ := Icc 0 1

def den (n : ℕ) (x : ℝ) : ℝ := (n : ℝ) + 1 + x
def branch (n : ℕ) (x : ℝ) : ℝ := 1 / den n x
def tail (n : ℕ) (x : ℝ) : ℝ := (1+x) / den n x
def weight (n : ℕ) (x : ℝ) : ℝ := tail n x - tail (n+1) x

/-- Finite Markov operator with its remaining probability placed at zero. -/
def cut (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ range N, weight n x * f (branch n x)) + tail N x * f 0

/-- Normalized Gauss–Kuzmin transfer operator. -/
def transfer (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, weight n x * f (branch n x)

/-- Lipschitz bound restricted to the interval where the inverse branches live. -/
def Lip (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |f x - f y| ≤ L * |x-y|

theorem den_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < den n x := by
  unfold den
  positivity

private theorem den_succ (n : ℕ) (x : ℝ) : den (n+1) x = den n x + 1 := by
  simp [den]
  ring

theorem branch_mem (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : branch n x ∈ unitInterval := by
  refine ⟨div_nonneg zero_le_one (den_pos n hx).le, (div_le_one (den_pos n hx)).2 ?_⟩
  unfold den
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem weight_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight n x := by
  unfold weight tail
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_left (by linarith) (den_pos n hx)
  rw [den_succ]
  linarith

private theorem tail_zero {x : ℝ} (hx : 0 ≤ x) : tail 0 x = 1 := by
  simp [tail, den, show 1+x ≠ 0 by linarith]

private theorem tail_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    tail n x ≤ tail n y := by
  apply (div_le_div_iff₀ (den_pos n hx) (den_pos n (hx.trans hxy))).mpr
  unfold den
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hxy)]

private theorem branch_anti (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    branch n y ≤ branch n x :=
  div_le_div_of_nonneg_left zero_le_one (den_pos n hx) (by unfold den; linarith)

private theorem branch_step (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    branch (n+1) x ≤ branch n x := by
  apply div_le_div_of_nonneg_left zero_le_one (den_pos n hx)
  rw [den_succ]
  linarith

theorem sum_weights (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ range N, weight n x) = 1 - tail N x := by
  induction N with
  | zero => simp [tail_zero hx]
  | succ n ih => rw [sum_range_succ, ih]; unfold weight; ring

private theorem tail_vanishes (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => tail n x) atTop (𝓝 0) := by
  have hD : Tendsto (fun n : ℕ => den n x) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    unfold den
    linarith
  simpa [tail, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hD).const_mul (1+x)

theorem weights_hasSum {x : ℝ} (hx : 0 ≤ x) : HasSum (fun n => weight n x) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => weight_nonneg n hx) 1).mpr
  simp_rw [sum_weights _ hx]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tail_vanishes x hx)

theorem cut_tendsto {f : ℝ → ℝ} {B x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ z ∈ unitInterval, |f z| ≤ B) :
    Tendsto (fun N => cut N f x) atTop (𝓝 (transfer f x)) := by
  have hs : Summable (fun n : ℕ => weight n x * f (branch n x)) := by
    apply Summable.of_norm_bounded ((weights_hasSum hx).summable.mul_right B)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg n hx)]
    exact mul_le_mul_of_nonneg_left (hf _ (branch_mem n hx)) (weight_nonneg n hx)
  simpa [cut, transfer] using hs.hasSum.tendsto_sum_nat.add ((tail_vanishes x hx).mul_const (f 0))

/-- An ordered family of tail differences controls every decreasing test. -/
private theorem partial_summation (D v : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n)
    (hv : ∀ n, v (n+1) ≤ v n) (N : ℕ) :
    (∑ n ∈ range N, (D n - D (n+1))*v n) + D N * v N ≤ D 0 * v 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [mul_le_mul_of_nonneg_left (hv n) (hD (n+1))]

/-- The cut kernels reverse the stochastic order on the unit interval. -/
theorem cut_antitone (N : ℕ) {f : ℝ → ℝ} (hf : MonotoneOn f unitInterval) :
    AntitoneOn (cut N f) unitInterval := by
  intro x hx y hy hxy
  let v (n : ℕ) := f (branch n x)
  let D (n : ℕ) := tail n y - tail n x
  have hD (n : ℕ) : 0 ≤ D n := sub_nonneg.mpr (tail_mono n hx.1 hxy)
  have hv (n : ℕ) : v (n+1) ≤ v n := hf (branch_mem _ hx.1) (branch_mem _ hx.1) (branch_step _ hx.1)
  have h0 : D 0 = 0 := by simp [D, tail_zero hx.1, tail_zero hy.1]
  have hbase : f 0 ≤ v N := hf (by simp [unitInterval]) (branch_mem N hx.1) (branch_mem N hx.1).1
  have h := partial_summation D v hD hv N
  rw [h0, zero_mul] at h
  have hle : (∑ n ∈ range N, weight n y * f (branch n y)) ≤
      ∑ n ∈ range N, weight n y * v n :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (hf (branch_mem _ hy.1) (branch_mem _ hx.1) (branch_anti _ hx.1 hxy)) (weight_nonneg _ hy.1)
  have eq : (∑ n ∈ range N, (D n - D (n+1))*v n) =
      (∑ n ∈ range N, weight n y * v n) - ∑ n ∈ range N, weight n x * v n := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold D weight
    ring
  rw [eq] at h
  have hn := mul_le_mul_of_nonneg_left hbase (hD N)
  change (∑ n ∈ range N, weight n y * f (branch n y)) + tail N y * f 0 ≤
    (∑ n ∈ range N, weight n x * v n) + tail N x * f 0
  dsimp only [D] at hn h
  linarith

/-- Divided difference for the unnormalized first moment of one branch. -/
private def slope (n : ℕ) (a b : ℝ) : ℝ :=
  (a*b - (n : ℝ)^2) / (((n : ℝ)+a)^2 * ((n : ℝ)+b)^2)

private theorem slope_tail {a b : ℝ} (ha : a ∈ Set.Icc 1 2) (hb : b ∈ Set.Icc 1 2)
    {n : ℕ} (hn : 2 ≤ n) : slope n a b ≤ 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hab : a*b ≤ 2*2 := mul_le_mul ha.2 hb.2 (by linarith [hb.1]) (by norm_num)
  have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) hn'
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

private theorem slope_initial {a b : ℝ} (ha : a ∈ Set.Icc 1 2) (hb : b ∈ Set.Icc 1 2) :
    (∑ n ∈ range 4, slope n a b) ≤ 124/125 := by
  have ha' : 0 < a := by linarith [ha.1]
  have hb' : 0 < b := by linarith [hb.1]
  have hab : 0 < a*b := mul_pos ha' hb'
  have hab1 : 1 ≤ a*b := by simpa using mul_le_mul ha.1 hb.1 (by norm_num) ha'.le
  have hab4 : a*b ≤ 2*2 := mul_le_mul ha.2 hb.2 hb'.le (by norm_num)
  have hzero : slope 0 a b = 1/(a*b) := by
    simp only [slope, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add]
    field_simp
  have hmajor : a*b ≤ (1+a)^2*(1+b)^2 := by
    have h₁ : a ≤ (1+a)^2 := by nlinarith [sq_nonneg a]
    have h₂ : b ≤ (1+b)^2 := by nlinarith [sq_nonneg b]
    exact mul_le_mul h₁ h₂ hb'.le (sq_nonneg _)
  have hone : slope 1 a b ≤ (a*b-1)/(a*b) := by
    simpa [slope] using div_le_div_of_nonneg_left (sub_nonneg.mpr hab1) hab hmajor
  have hfirst : slope 0 a b + slope 1 a b ≤ 1 := calc
    _ ≤ 1/(a*b) + (a*b-1)/(a*b) := by rw [hzero]; linarith
    _ = 1 := by field_simp; ring
  have hda : (3+a)^2 ≤ 25 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 8+a by linarith)]
  have hdb : (3+b)^2 ≤ 25 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 8+b by linarith)]
  have hden : (3+a)^2*(3+b)^2 ≤ 625 := by
    exact (mul_le_mul hda hdb (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hthree : slope 3 a b ≤ -(1/125) := by
    unfold slope
    norm_num only [Nat.cast_ofNat, Nat.reducePow]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have htwo := slope_tail ha hb (show 2 ≤ 2 by decide)
  simpa only [sum_range_succ, sum_range_zero, zero_add] using
    (show slope 0 a b + slope 1 a b + slope 2 a b + slope 3 a b ≤ 124/125 by linarith)

private theorem sum_slope_le {a b : ℝ} (ha : a ∈ Set.Icc 1 2) (hb : b ∈ Set.Icc 1 2)
    {N : ℕ} (hN : 4 ≤ N) : (∑ n ∈ range N, slope n a b) ≤ 124/125 := by
  induction N, hN using Nat.le_induction with
  | base => exact slope_initial ha hb
  | succ n hn ih => rw [sum_range_succ]; linarith [slope_tail ha hb (n := n) (by omega)]

private theorem cut_id_formula (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cut N id x = (∑ n ∈ range N, (1+x)/(den n x)^2) - (1-tail N x) := by
  unfold cut
  simp only [id_eq, mul_zero, add_zero]
  rw [← sum_weights N hx, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have hp := den_pos n hx
  have hs : den n x + 1 ≠ 0 := by linarith
  unfold weight tail branch
  rw [den_succ]
  field_simp [hp.ne', hs]
  ring

private theorem moment_diff (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+x)/(den n x)^2 - (1+y)/(den n y)^2 = (y-x)*slope n (1+x) (1+y) := by
  unfold slope den
  have hfirst : 0 < (n:ℝ) + 1 + x := den_pos n hx
  have hsecond : 0 < (n:ℝ) + 1 + y := den_pos n hy
  simp only [← add_assoc]
  field_simp [hfirst.ne', hsecond.ne']
  ring

/-- A strictly contractive first moment. Its bound holds uniformly even at
the endpoints; the fourth branch supplies the explicit gap. -/
theorem cut_id_sub_le {N : ℕ} (hN : 4 ≤ N) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hxy : x ≤ y) :
    cut N id x - cut N id y ≤ (124/125)*(y-x) := by
  have ha : 1+x ∈ Set.Icc 1 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb : 1+y ∈ Set.Icc 1 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsum : (∑ n ∈ range N, (1+x)/(den n x)^2) - ∑ n ∈ range N, (1+y)/(den n y)^2 =
      (y-x)*∑ n ∈ range N, slope n (1+x) (1+y) := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl (fun n _ => moment_diff n hx.1 hy.1)
  rw [cut_id_formula N hx.1, cut_id_formula N hy.1]
  have h := mul_le_mul_of_nonneg_left (sum_slope_le ha hb hN) (sub_nonneg.mpr hxy)
  linarith [tail_mono N hx.1 hxy]

private theorem cut_add (N : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    cut N (fun t => f t + g t) x = cut N f x + cut N g x := by
  simp only [cut, mul_add, sum_add_distrib]
  ring

private theorem cut_sub (N : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    cut N (fun t => f t - g t) x = cut N f x - cut N g x := by
  simp only [cut, mul_sub, sum_sub_distrib]
  ring

private theorem cut_mul_id (N : ℕ) (L x : ℝ) :
    cut N (fun t => L*t) x = L*cut N id x := by
  simp only [cut, id_eq, mul_zero, add_zero, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem cut_lip_ordered {L : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L) (hf : Lip L f)
    {N : ℕ} (hN : 4 ≤ N) {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval)
    (hxy : x ≤ y) : |cut N f x - cut N f y| ≤ (124/125*L)*(y-x) := by
  have hmono₁ : MonotoneOn (fun z => f z + L*z) unitInterval := by
    intro a ha b hb hab
    have h := (abs_le.mp (hf a ha b hb)).2
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    linarith
  have hmono₂ : MonotoneOn (fun z => L*z - f z) unitInterval := by
    intro a ha b hb hab
    have h := (abs_le.mp (hf a ha b hb)).1
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    linarith
  have hp := cut_antitone N hmono₁ hx hy hxy
  have hm := cut_antitone N hmono₂ hx hy hxy
  simp only [cut_add, cut_mul_id] at hp
  simp only [cut_sub, cut_mul_id] at hm
  have hmean := mul_le_mul_of_nonneg_left (cut_id_sub_le hN hx hy hxy) hL
  rw [abs_le]
  constructor <;> linarith

theorem cut_lipschitz {L : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L) (hf : Lip L f)
    {N : ℕ} (hN : 4 ≤ N) : Lip (124/125*L) (cut N f) := by
  intro x hx y hy
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact cut_lip_ordered hL hf hN hx hy h
  · rw [abs_sub_comm (cut N f x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact cut_lip_ordered hL hf hN hy hx h

theorem Lip.bounded {L : ℝ} {f : ℝ → ℝ} (hf : Lip L f) (hL : 0 ≤ L) :
    ∀ z ∈ unitInterval, |f z| ≤ |f 0| + L := by
  intro z hz
  have h := hf z hz 0 (by simp [unitInterval])
  rw [sub_zero, abs_of_nonneg hz.1] at h
  have h' := abs_sub_abs_le_abs_sub (f z) (f 0)
  linarith [mul_le_mul_of_nonneg_left hz.2 hL]

/-- One actual infinite transfer step contracts the Lipschitz seminorm. -/
theorem transfer_lipschitz {L : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L) (hf : Lip L f) :
    Lip (124/125*L) (transfer f) := by
  intro x hx y hy
  apply le_of_tendsto ((cut_tendsto hx.1 (hf.bounded hL)).sub (cut_tendsto hy.1 (hf.bounded hL))).abs
  filter_upwards [eventually_ge_atTop (4:ℕ)] with N hN
  exact cut_lipschitz hL hf hN x hx y hy

/-- Exponential oscillation decay for the genuine Gauss transfer operator. -/
theorem iterate_transfer_lipschitz {L : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L) (hf : Lip L f)
    (k : ℕ) : Lip ((124/125)^k*L) (transfer^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    convert transfer_lipschitz (by positivity : 0 ≤ (124/125 : ℝ)^k*L) ih using 1
    ring

end
end Dedekind.Gauss
