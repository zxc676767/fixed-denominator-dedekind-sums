import Dedekind.LevyConcentration

/-! # Finite-horizon martingale correction for alternating truncated Gauss digits -/

open Finset
open scoped Classical BigOperators

namespace Dedekind.GaussAlternating
open Gauss
noncomputable section

def amount (B b : ℕ) : ℝ := if b≤B then b else 0
def rewardMean (B : ℕ) (x : ℝ) : ℝ := ∑ n∈range B, weight n x*((n:ℝ)+1)
def size (B : ℕ) : ℝ := Real.sqrt (2*(B:ℝ))
def bound (B : ℕ) : ℝ := 631*size B
def variance (B : ℕ) : ℝ := 4*(B:ℝ)+8*(bound B)^2

theorem size_nonneg (B : ℕ) : 0≤size B := Real.sqrt_nonneg _
theorem bound_nonneg (B : ℕ) : 0≤bound B := mul_nonneg (by norm_num) (size_nonneg B)
theorem variance_nonneg (B : ℕ) : 0≤variance B := by unfold variance; positivity
theorem size_sq (B : ℕ) : (size B)^2=2*(B:ℝ) := Real.sq_sqrt (by positivity)

private theorem square_at_digit (n : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) :
    weight n x*((n:ℝ)+1)^2 ≤ 2 := by
  let b := (n:ℝ)+1
  have hb : 0<b := by dsimp [b]; positivity
  have hd : b≤den n x := by change b≤b+x; linarith [hx.1]
  have hp : b*b≤den n x*(den n x+1) :=
    mul_le_mul hd (by linarith) hb.le (den_pos n hx.1).le
  rw [weight_closed n hx.1]
  change (1+x)/(den n x*(den n x+1))*b^2≤2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by have := den_pos n hx.1; positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg b)]

private theorem digit_sums (B : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) :
    HasSum (fun n => weight n x*amount B (n+1)) (rewardMean B x) ∧
    ∃ V:ℝ, V≤2*B ∧ HasSum (fun n => weight n x*(amount B (n+1))^2) V := by
  have hf (n : ℕ) (hn : n∉range B) : amount B (n+1)=0 := by
    simp only [mem_range] at hn
    simp [amount,show ¬n+1≤B by omega]
  have ha (n : ℕ) (hn : n∈range B) : amount B (n+1)=(n:ℝ)+1 := by
    simp [amount,show n+1≤B from mem_range.mp hn]
  have h₁ : HasSum (fun n => weight n x*amount B (n+1)) (∑ n∈range B, weight n x*amount B (n+1)) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hf n hn])
  have h₂ : HasSum (fun n => weight n x*(amount B (n+1))^2) (∑ n∈range B, weight n x*(amount B (n+1))^2) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hf n hn])
  refine ⟨?_,_,?_,h₂⟩
  · convert h₁ using 1
    apply sum_congr rfl
    intro n hn
    rw [ha n hn]
  · calc
      _ ≤ ∑ _n∈range B, (2:ℝ) := sum_le_sum fun n hn => by rw [ha n hn]; exact square_at_digit n hx
      _ = _ := by simp; ring

private theorem mean_le (B : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) : rewardMean B x ≤ size B := by
  have hA : ∑ n∈range B, weight n x ≤ 1 := by
    simpa [(weights_hasSum hx.1).tsum_eq] using
      (weights_hasSum hx.1).summable.sum_le_tsum (range B) (fun n _ => weight_nonneg n hx.1)
  have hV : (∑ n∈range B, weight n x*((n:ℝ)+1)^2) ≤ 2*(B:ℝ) := by
    calc
      _ ≤ ∑ _n∈range B, (2:ℝ) := sum_le_sum fun n _ => square_at_digit n hx
      _ = _ := by simp; ring
  have hh : 2*size B*rewardMean B x ≤
      (∑ n∈range B, weight n x*((n:ℝ)+1)^2)+(∑ n∈range B, weight n x)*(size B)^2 := by
    rw [rewardMean,mul_sum,sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro n _
    nlinarith [mul_nonneg (weight_nonneg n hx.1) (sq_nonneg ((n:ℝ)+1-size B))]
  by_cases hz : B=0
  · simp [hz,rewardMean,size]
  · have hp : 0<size B := Real.sqrt_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)))
    have hl := mul_le_mul_of_nonneg_right hA (sq_nonneg (size B))
    nlinarith only [hh,hl,hV,size_sq B,hp]

private theorem term_lip (n : ℕ) : Lip (5*weight n 0) (weight n) := by
  obtain ⟨C,hC,r,hr,s,hs,he⟩ := cylinder_shape [n]
  have he' (x : ℝ) (hx : x∈Gauss.unitInterval) : weight n x=C*shape r s x := by
    simpa [cylinderWeight,reverseWeight] using he x hx
  have hval : weight n 0=C := by simpa [shape] using he' 0 (by simp [Gauss.unitInterval])
  intro x hx y hy
  rw [hval,he' x hx,he' y hy,←mul_sub,abs_mul,abs_of_pos hC]
  exact (mul_le_mul_of_nonneg_left (shape_lip hr hs x hx y hy) hC.le).trans_eq (by ring)

private theorem mean_lip (B : ℕ) : Lip (5*size B) (rewardMean B) := by
  intro x hx y hy
  rw [rewardMean,rewardMean,←sum_sub_distrib]
  calc
    _ ≤ ∑ n∈range B, |weight n x*((n:ℝ)+1)-weight n y*((n:ℝ)+1)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ n∈range B, weight n 0*((n:ℝ)+1)*(5*|x-y|) := by
      apply sum_le_sum
      intro n _
      rw [←sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
      exact (mul_le_mul_of_nonneg_right (term_lip n x hx y hy) (by positivity)).trans_eq (by ring)
    _ = rewardMean B 0*(5*|x-y|) := by rw [← sum_mul]; rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mean_le B (by simp [Gauss.unitInterval])) (by positivity)).trans_eq (by ring)

def future (B m : ℕ) (x : ℝ) : ℝ :=
  ∑ j∈range m, (-1:ℝ)^j*(transfer^[j] (rewardMean B)) x

private theorem sign_sum (m : ℕ) : |∑ j∈range m, (-1:ℝ)^j|≤1 := by
  have h (k : ℕ) : (∑ j∈range k, (-1:ℝ)^j)= (1-(-1:ℝ)^k)/2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h,abs_div]
  have hp : |(-1:ℝ)^m|=1 := by rw [abs_pow]; norm_num
  calc
    _ ≤ (|1|+|(-1:ℝ)^m|)/|2| := div_le_div_of_nonneg_right (abs_sub ..) (abs_nonneg _)
    _ = _ := by rw [hp]; norm_num

theorem future_abs (B m : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) : |future B m x|≤bound B := by
  let g := rewardMean B
  let μ := gaussMean g
  let L := 5*size B
  have hL : 0≤L := mul_nonneg (by norm_num) (size_nonneg _)
  have h0 : (0:ℝ)∈Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hmean : |μ|≤6*size B := by
    have h := iterate_sub_gaussMean_le hL (mean_lip B) 0 h0
    change |(transfer^[0] g) 0-μ|≤(124/125:ℝ)^0*L at h
    simp only [pow_zero,one_mul,Function.iterate_zero, id_eq] at h
    have hgp : 0≤g 0 := sum_nonneg (fun n _ => mul_nonneg (weight_nonneg n h0.1) (by positivity))
    have hh := abs_le.mp h
    exact abs_le.mpr ⟨by dsimp [L] at *; linarith [size_nonneg B],by
      have hg : g 0≤size B := mean_le B h0
      dsimp [L] at hh; linarith⟩
  have hr := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤124/125) (by norm_num)
  have hsum := hr.summable.sum_le_tsum (range m) (fun _ _ => by positivity)
  rw [hr.tsum_eq] at hsum
  have hgeo : (∑ j∈range m, (124/125:ℝ)^j)≤125 := by norm_num at hsum ⊢; exact hsum
  have he : future B m x = (∑ j∈range m, (-1:ℝ)^j*((transfer^[j] g) x-μ))+
      (∑ j∈range m, (-1:ℝ)^j)*μ := by simp only [future,g,sum_mul,mul_sub,sum_sub_distrib,sub_add_cancel]
  rw [he]
  calc
    _ ≤ (∑ j∈range m, |(-1:ℝ)^j*((transfer^[j] g) x-μ)|)+|(∑ j∈range m, (-1:ℝ)^j)*μ| :=
      (abs_add_le ..).trans (add_le_add_right (abs_sum_le_sum_abs ..) _)
    _ ≤ (∑ j∈range m, (124/125:ℝ)^j*L)+1*(6*size B) := by
      apply add_le_add
      · apply sum_le_sum
        intro j _
        simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
          iterate_sub_gaussMean_le hL (mean_lip B) j hx
      · rw [abs_mul]; exact mul_le_mul (sign_sum _) hmean (abs_nonneg _) zero_le_one
    _ ≤ _ := by rw [←sum_mul]; have h := mul_le_mul_of_nonneg_right hgeo hL; dsimp [bound,L] at *; linarith

private theorem next_iterate (B j : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) :
    HasSum (fun n => weight n x*(transfer^[j] (rewardMean B)) (branch n x))
      ((transfer^[j+1] (rewardMean B)) x) := by
  have hL := mul_nonneg (by norm_num : (0:ℝ)≤5) (size_nonneg B)
  have hb := (iterate_transfer_lipschitz hL (mean_lip B) j).bounded (mul_nonneg (by positivity) hL)
  have hS : Summable (fun n => weight n x*(transfer^[j] (rewardMean B)) (branch n x)) := by
    apply Summable.of_norm_bounded ((weights_hasSum hx.1).summable.mul_right _)
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg n hx.1)]
    exact mul_le_mul_of_nonneg_left (hb _ (branch_mem n hx.1)) (weight_nonneg n hx.1)
  rw [Function.iterate_succ_apply']
  exact hS.hasSum

theorem future_average (B m : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) :
    HasSum (fun n => weight n x*future B m (branch n x)) (rewardMean B x-future B (m+1) x) := by
  induction m with
  | zero => simpa [future] using (hasSum_zero (β:=ℕ) (α:=ℝ))
  | succ m ih =>
    have h := ih.add ((next_iterate B m hx).mul_left ((-1:ℝ)^m))
    convert h using 1
    · ext n; simp [future,sum_range_succ]; ring
    · simp only [future,sum_range_succ,pow_succ]; ring

def increment (B m n : ℕ) (x : ℝ) : ℝ :=
  amount B (n+1) - future B m (branch n x) - future B (m+1) x

theorem increment_mean (B m : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) :
    HasSum (fun n => weight n x*increment B m n x) 0 := by
  have h := (((digit_sums B hx).1.sub (future_average B m hx)).sub
    ((weights_hasSum hx.1).mul_right (future B (m+1) x)))
  convert h using 1
  · ext n; simp [increment]; ring
  · ring

theorem increment_second (B m : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval) :
    ∃ V:ℝ, V≤variance B ∧ HasSum (fun n => weight n x*(increment B m n x)^2) V := by
  obtain ⟨U,hU,hu⟩ := (digit_sums B hx).2
  let C := 8*(bound B)^2
  have hdom := (hu.mul_left 2).add ((weights_hasSum hx.1).mul_right C)
  have hle (n : ℕ) : weight n x*(increment B m n x)^2 ≤
      2*(weight n x*(amount B (n+1))^2)+weight n x*C := by
    let a := amount B (n+1)
    let d := future B m (branch n x)+future B (m+1) x
    have hd : |d|≤2*bound B := (abs_add_le ..).trans (by
      linarith [future_abs B m (branch_mem n hx.1),future_abs B (m+1) hx])
    have hsq : d^2≤(2*bound B)^2 := by
      rw [←sq_abs d]; gcongr
    have hi : (increment B m n x)^2 ≤ 2*a^2+C := by
      change (a-future B m (branch n x)-future B (m+1) x)^2≤_
      dsimp [d] at hsq; dsimp [C]
      nlinarith only [hsq,sq_nonneg (a+future B m (branch n x)+future B (m+1) x)]
    exact (mul_le_mul_of_nonneg_left hi (weight_nonneg n hx.1)).trans_eq (by dsimp [a]; ring)
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg n hx.1) (sq_nonneg _))
    hle hdom.summable
  refine ⟨_,(hs.tsum_le_tsum hle hdom.summable).trans (hdom.tsum_eq.trans_le ?_),hs.hasSum⟩
  dsimp [variance,C]
  linarith

end
end Dedekind.GaussAlternating
