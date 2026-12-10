import Dedekind.PrefixWeights

/-! # The logarithmic one-step reward of the actual Gauss inverse branches -/

open Set Filter
open scoped Topology

namespace Dedekind.Levy

open Gauss
noncomputable section

def momentWeight (n : ℕ) : ℝ := 1 / (((n:ℝ)+1) * Real.sqrt ((n:ℝ)+1))

theorem momentWeight_summable : Summable momentWeight := by
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-(3/2:ℝ))) 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num))
  apply hs.congr
  intro n
  have hp : 0 < ((n:ℝ)+1) := by positivity
  simp only [Nat.cast_add, Nat.cast_one]
  rw [Real.rpow_neg hp.le]
  unfold momentWeight
  rw [one_div, Real.sqrt_eq_rpow, show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add hp, Real.rpow_one]

private theorem log_den_bounds (n : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    0 ≤ Real.log (den n x) ∧ Real.log (den n x) ≤ 5*Real.sqrt (Real.sqrt ((n:ℝ)+1)) := by
  let b : ℝ := (n:ℝ)+1
  have hb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hb0 : 0 < b := by linarith
  have hs : 1 ≤ Real.sqrt b := by exact (Real.one_le_sqrt).mpr hb
  have ht : 1 ≤ Real.sqrt (Real.sqrt b) := (Real.one_le_sqrt).mpr hs
  have h1 : 1 ≤ den n x := by change 1 ≤ b+x; linarith [hx.1]
  have h2 : den n x ≤ 2*b := by change b+x ≤ 2*b; linarith [hx.2]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (Real.sqrt b))
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hb0.le] at hlog
  have h2log := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  refine ⟨Real.log_nonneg h1, ?_⟩
  calc
    _ ≤ Real.log (2*b) := Real.log_le_log (by linarith) h2
    _ = Real.log 2 + Real.log b := Real.log_mul (by norm_num) hb0.ne'
    _ ≤ 5*Real.sqrt (Real.sqrt b) := by linarith

private theorem inverse_weight_bound (n : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    weight n x ≤ 2/(((n:ℝ)+1)^2) := by
  let b : ℝ := (n:ℝ)+1
  have hb : 0 < b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hdx : b ≤ den n x := by change b ≤ b+x; linarith [hx.1]
  have hprod : b*b ≤ den n x*(den n x+1) :=
    mul_le_mul hdx (by linarith) hb.le (den_pos n hx.1).le
  rw [weight_closed n hx.1]
  change (1+x)/(den n x*(den n x+1)) ≤ 2/b^2
  apply (div_le_div_iff₀ (by have := den_pos n hx.1; positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg b)]

theorem square_reward_le (n : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    weight n x * (Real.log (den n x))^2 ≤ 50 * momentWeight n := by
  let b : ℝ := (n:ℝ)+1
  have hb : 0 < b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨hlo,hhi⟩ := log_den_bounds n hx
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ht : (Real.sqrt (Real.sqrt b))^2 = Real.sqrt b := Real.sq_sqrt hs.le
  have hp : Real.log (den n x)^2 ≤ 25*Real.sqrt b := by
    calc
      _ ≤ (5*Real.sqrt (Real.sqrt b))^2 := by gcongr
      _ = _ := by nlinarith only [ht]
  calc
    _ ≤ (2/b^2)*(25*Real.sqrt b) :=
      mul_le_mul (inverse_weight_bound n hx) hp (sq_nonneg _) (by positivity)
    _ = _ := by
      change (2/b^2)*(25*Real.sqrt b) = 50*(1/(b*Real.sqrt b))
      field_simp
      nlinarith [Real.sq_sqrt hb.le]

private theorem log_den_lip (n : ℕ) : Lip 1 (fun x => Real.log (den n x)) := by
  have hone (x : ℝ) (hx : x ∈ Gauss.unitInterval) : 1 ≤ den n x := by
    unfold den
    linarith [Nat.cast_nonneg (α:=ℝ) n, hx.1]
  have h (x y : ℝ) (hx : x ∈ Gauss.unitInterval) (hy : y ∈ Gauss.unitInterval) :
      Real.log (den n x) - Real.log (den n y) ≤ |x-y| := by
    have hdx := den_pos n hx.1
    have hdy := den_pos n hy.1
    rw [← Real.log_div hdx.ne' hdy.ne']
    calc
      _ ≤ den n x / den n y - 1 := Real.log_le_sub_one_of_pos (div_pos hdx hdy)
      _ = (x-y)/den n y := by
        field_simp
        simp [den]
      _ ≤ |x-y| := (div_le_iff₀ hdy).mpr
        ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (hone y hy)))
  intro x hx y hy
  rw [one_mul, abs_le]
  exact ⟨by have ht := h y x hy hx; rw [abs_sub_comm y x] at ht; linarith,
    h x y hx hy⟩

private theorem weight_lip (n : ℕ) : Lip (10/(((n:ℝ)+1)^2)) (weight n) := by
  obtain ⟨C,hC,r,hr,s,hs,he⟩ := cylinder_shape [n]
  have he' (x : ℝ) (hx : x ∈ Gauss.unitInterval) : weight n x = C*shape r s x := by
    simpa [cylinderWeight,reverseWeight] using he x hx
  have hz : (0:ℝ) ∈ Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hval : weight n 0 = C := by simpa [shape] using he' 0 hz
  have hc := inverse_weight_bound n hz
  rw [hval] at hc
  intro x hx y hy
  rw [he' x hx, he' y hy, ← mul_sub, abs_mul, abs_of_pos hC]
  calc
    _ ≤ C*(5*|x-y|) := mul_le_mul_of_nonneg_left (shape_lip hr hs x hx y hy) hC.le
    _ ≤ (10/(((n:ℝ)+1)^2))*|x-y| := by
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ (2/(((n:ℝ)+1)^2))*5 := mul_le_mul_of_nonneg_right hc (by norm_num)
        _ = _ := by ring

theorem reward_lip_term (n : ℕ) :
    Lip (52*momentWeight n) (fun x => weight n x * Real.log (den n x)) := by
  let b : ℝ := (n:ℝ)+1
  have hb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hb0 : 0 < b := by linarith
  have hs : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr hb
  have hs0 : 0 < Real.sqrt b := by linarith
  have ht : Real.sqrt (Real.sqrt b) ≤ Real.sqrt b := (Real.sqrt_le_left hs0.le).mpr
    (by nlinarith [Real.sq_sqrt hb0.le, mul_nonneg hs0.le (sub_nonneg.mpr hs)])
  intro x hx y hy
  let l := fun x => Real.log (den n x)
  have hlog : |l x| ≤ 5*Real.sqrt b := by
    rw [abs_of_nonneg (log_den_bounds n hx).1]
    exact (log_den_bounds n hx).2.trans (by linarith)
  have hweight : |weight n y| ≤ 2/b^2 := by
    rw [abs_of_nonneg (weight_nonneg n hy.1)]
    exact inverse_weight_bound n hy
  have ha := mul_le_mul (weight_lip n x hx y hy) hlog (abs_nonneg _)
    ((abs_nonneg _).trans (weight_lip n x hx y hy))
  have hdiff : |l x-l y| ≤ |x-y| := by simpa [l] using log_den_lip n x hx y hy
  have hc := mul_le_mul hweight hdiff (abs_nonneg _) (by positivity : 0 ≤ 2/b^2)
  change |weight n x*l x-weight n y*l y| ≤ _
  rw [show weight n x*l x-weight n y*l y = (weight n x-weight n y)*l x +
    weight n y*(l x-l y) by ring]
  calc
    _ ≤ |(weight n x-weight n y)*l x| + |weight n y*(l x-l y)| := abs_add_le ..
    _ ≤ (10/b^2*|x-y|)*(5*Real.sqrt b) + (2/b^2)*|x-y| := by
      simp only [abs_mul]; exact add_le_add ha hc
    _ ≤ (52*momentWeight n)*|x-y| := by
      have he : 52*momentWeight n = 52*Real.sqrt b/b^2 := by
        change 52*(1/(b*Real.sqrt b)) = 52*Real.sqrt b/b^2
        field_simp
        nlinarith [Real.sq_sqrt hb0.le]
      rw [he]
      calc
        _ = ((50*Real.sqrt b+2)/b^2)*|x-y| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)) (abs_nonneg _)

def rewardMean : ℝ → ℝ := transfer (fun x => -Real.log x)

theorem rewardMean_eq (x : ℝ) : rewardMean x = ∑' n, weight n x*Real.log (den n x) := by
  simp [rewardMean, transfer, branch]

theorem square_reward_summable {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    Summable (fun n => weight n x*(Real.log (den n x))^2) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg n hx.1) (sq_nonneg _))
    (fun n => square_reward_le n hx) (momentWeight_summable.mul_left 50)

theorem reward_summable {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    Summable (fun n => weight n x*Real.log (den n x)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg n hx.1) (log_den_bounds n hx).1)
    ?_ ((weights_hasSum hx.1).summable.add (square_reward_summable hx))
  intro n
  have hh : Real.log (den n x) ≤ 1+(Real.log (den n x))^2 := by nlinarith [sq_nonneg (Real.log (den n x)-1)]
  simpa [mul_add] using mul_le_mul_of_nonneg_left hh (weight_nonneg n hx.1)

theorem rewardMean_lip : Lip (52*∑' n, momentWeight n) rewardMean := by
  intro x hx y hy
  rw [rewardMean_eq, rewardMean_eq, ← (reward_summable hx).tsum_sub (reward_summable hy)]
  let f (n : ℕ) := weight n x*Real.log (den n x)-weight n y*Real.log (den n y)
  have hs : Summable f := (reward_summable hx).sub (reward_summable hy)
  calc
    _ ≤ ∑' n, |f n| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n, (52*momentWeight n)*|x-y| := hs.abs.tsum_le_tsum
      (fun n => reward_lip_term n x hx y hy) ((momentWeight_summable.mul_left 52).mul_right _)
    _ = _ := by rw [tsum_mul_right, tsum_mul_left]

end
end Dedekind.Levy
