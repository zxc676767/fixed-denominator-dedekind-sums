import Dedekind.StoppedStep
import Dedekind.GaussContinuantTail

/-! # Counting large digits in the actual prefix stopped by its continuant -/

open Finset Filter
open scoped Classical Topology

namespace Dedekind.StoppedCounts

noncomputable section

def wordAt (q Q a : ℕ) : List ℕ :=
  if h : ∃ w ∈ admissibleWords Q, a ∈ stoppedWordSample q Q w then h.choose else []

theorem wordAt_spec {q Q a : ℕ} (hQ : 1 ≤ Q) (ha : a ∈ units q) :
    wordAt q Q a ∈ admissibleWords Q ∧ a ∈ stoppedWordSample q Q (wordAt q Q a) := by
  have hu := ha
  rw [← stoppedWords_cover_units q Q hQ,mem_biUnion] at hu
  simpa only [wordAt,dif_pos hu] using hu.choose_spec

/-- The selected word is an actual Euclidean prefix, maximal among those whose
denominator is at most Q. -/
theorem wordAt_is_prefix {q Q a : ℕ} (hQ : 1≤Q) (ha : a ∈ units q) :
    wordAt q Q a <+: digits a q := by
  exact (mem_filter.mp (mem_sdiff.mp (wordAt_spec hQ ha).2).1).2

theorem wordAt_eq_of_mem {q Q a : ℕ} {w : List ℕ} (hQ : 1≤Q) (ha : a ∈ units q)
    (hw : w ∈ admissibleWords Q) (hs : a ∈ stoppedWordSample q Q w) : wordAt q Q a=w := by
  by_contra hne
  obtain ⟨hu,hv⟩ := wordAt_spec hQ ha
  exact Finset.disjoint_left.mp
    (stoppedSamples_disjoint (admissibleWords Q) (Subset.rfl) hu hw hne) hv hs

def level (Q B i : ℕ) : Finset (List ℕ) :=
  (admissibleWords Q).filter (fun w => digitCount w B=i)

theorem level_sub (Q B i : ℕ) : level Q B i ⊆ admissibleWords Q := filter_subset ..

theorem mem_level_sample {q Q a : ℕ} (hQ : 1≤Q) (ha : a ∈ units q) (B i : ℕ) :
    a ∈ (level Q B i).biUnion (stoppedWordSample q Q) ↔ digitCount (wordAt q Q a) B=i := by
  constructor
  · intro h
    obtain ⟨w,hw,hs⟩ := mem_biUnion.mp h
    obtain ⟨had,hd⟩ := mem_filter.mp hw
    rwa [wordAt_eq_of_mem hQ ha had hs]
  · intro h
    obtain ⟨ha',hs⟩ := wordAt_spec hQ ha
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨ha',h⟩,hs⟩

theorem count_pow_le (w : List ℕ) (hw : ∀ b ∈ w, 0<b) {B : ℕ} (hB : 2≤B) :
    2^(digitCount w B) ≤ Continuant.K w := by
  apply le_trans _ (Gauss.digit_product_le_continuant w)
  induction w with
  | nil => simp [digitCount]
  | cons b w ih =>
    have ht := ih (fun c hc => hw c (by simp [hc]))
    by_cases hb : B≤b
    · simp only [digitCount,if_pos hb,pow_add,pow_one,List.prod_cons]
      exact Nat.mul_le_mul (hB.trans hb) ht
    · simp only [digitCount,if_neg hb,zero_add,List.prod_cons]
      exact ht.trans (Nat.le_mul_of_pos_left _ (hw b (by simp)))

theorem count_le_three_n {n Q B : ℕ} (hQ : Q ≤ 7^n) (hB : 2≤B)
    {w : List ℕ} (hw : w ∈ admissibleWords Q) : digitCount w B ≤ 3*n := by
  obtain ⟨hp,hK⟩ := mem_admissibleWords.mp hw
  have h := (count_pow_le w hp hB).trans (hK.trans hQ)
  have he : 7^n ≤ 2^(3*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h.trans he)

def weight (k i : ℕ) : ℝ := i.descFactorial k

/-- Finite mixed factorial moment written in terms of the joint count histogram. -/
def joint (U k l : ℕ) (p : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (U+1), ∑ j ∈ range (U+1), weight k i*weight l j*p i j

def side (U k : ℕ) (m : ℕ → ℝ) : ℝ := ∑ i ∈ range (U+1), weight k i*m i

theorem joint_error (U k l : ℕ) (p : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) {E : ℝ}
    (h : ∀ i≤U, ∀ j≤U, |p i j-a i*b j|≤E) :
    |joint U k l p-side U k a*side U l b| ≤ ((U:ℝ)+1)^(k+l+2)*E := by
  let A := range (U+1)
  let V := (U:ℝ)+1
  have hV : 0≤V := by dsimp [V]; positivity
  have hw (m i : ℕ) (hi : i ∈ A) : |weight m i| ≤ V^m := by
    have hi' : i≤U := by have := mem_range.mp hi; omega
    have hv : (i:ℝ)≤V := by dsimp [V]; exact_mod_cast (show i ≤ U+1 by omega)
    rw [abs_of_nonneg (show 0≤weight m i from Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (Nat.descFactorial_le_pow i m)).trans
      (by simpa using pow_le_pow_left₀ (Nat.cast_nonneg i) hv m)
  have heq : joint U k l p-side U k a*side U l b =
      ∑ i ∈ A, ∑ j ∈ A, (weight k i*weight l j)*(p i j-a i*b j) := by
    unfold joint side
    rw [Finset.sum_mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [heq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i ∈ A, ∑ _j ∈ A, (V^k*V^l)*E := by
      apply sum_le_sum
      intro i hi
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (hw k i hi) (hw l j hj) (abs_nonneg _) (pow_nonneg hV _))
        (h i (by have := mem_range.mp hi; omega) j (by have := mem_range.mp hj; omega))
        (abs_nonneg _) (mul_nonneg (pow_nonneg hV _) (pow_nonneg hV _))
    _ = _ := by
      simp [A,V,pow_add]
      ring

theorem polynomial_times_power (k : ℕ) {η : ℝ} (hη : 0<η) :
    Tendsto (fun n : ℕ => ((3*n:ℝ)+1)^k*(176*((7:ℝ)^n)^(-η))) atTop (𝓝 0) := by
  let r := (7:ℝ)^(-η)
  have hr : 0≤r := by dsimp [r]; positivity
  have hr' : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη)
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr').const_mul (176*(4:ℝ)^k)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have heq : ((7:ℝ)^n)^(-η)=r^n := by
    rw [← Real.rpow_natCast (7:ℝ) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast r n]
    dsimp [r]
    rw [← Real.rpow_mul (by norm_num),mul_comm]
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hb : ((3*n:ℝ)+1)^k ≤ (4*(n:ℝ))^k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  rw [heq]
  calc
    _ ≤ (4*(n:ℝ))^k*(176*r^n) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [mul_pow]; ring

end
end Dedekind.StoppedCounts
