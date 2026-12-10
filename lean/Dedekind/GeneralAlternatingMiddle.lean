import Dedekind.GeneralExceedanceMiddle
import Dedekind.GeneralExceedanceScale
import Dedekind.GaussAlternatingRational

/-! # The signed contribution between the two sifted deep cuts -/

open Filter Finset Real
open scoped Topology Classical
namespace Dedekind.GeneralAlternating
open Continuant GeneralExceedance SevenOppositeMoments
open GaussAlternating (amount signed signed_triangle signed_reverse)
noncomputable section

def innerCap (q : ℕ) := 2*(size q)^8
def splitDigit (q : ℕ) := (size q).sqrt+1
def middleNoise (q : ℕ) : ℝ := (splitDigit q:ℝ)*(clock (innerCap q):ℝ)

private theorem amount_abs (B b : ℕ) : |amount B b|≤B := by
  by_cases h : b≤B <;> simp [amount,h]

private theorem signed_short (B : ℕ) (w : List ℕ) : |signed B w| ≤ w.length*(B:ℝ) := by
  induction w with
  | nil => simp [signed]
  | cons b w ih =>
    rw [signed,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_sub ..).trans ((add_le_add (amount_abs B b) ih).trans_eq (by ring))

private theorem signed_by_count (B T : ℕ) (w : List ℕ) :
    |signed B w|≤(digitCount w T:ℝ)*B+w.length*(T:ℝ) := by
  induction w with
  | nil => simp [signed,digitCount]
  | cons b w ih =>
    rw [signed,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (abs_sub ..).trans
    by_cases ht : T≤b
    · simp only [digitCount,if_pos ht,Nat.cast_add,Nat.cast_one]
      linarith [amount_abs B b,Nat.cast_nonneg (α:=ℝ) T]
    · have hh : |amount B b|≤T := by
        by_cases hb : b≤B <;> simp [amount,hb,show b≤T by omega]
      simp only [digitCount,if_neg ht,zero_add]
      linarith

theorem inner_digit_count {q : ℕ} (hs : 0<size q) {v : List ℕ} (hp : ∀ b∈v,0<b)
    (hK : K v < innerCap q) : digitCount v (splitDigit q) ≤ 17 := by
  have h₀ := Nat.lt_succ_sqrt' (size q)
  change size q < (splitDigit q)^2 at h₀
  have h₂ : 2≤splitDigit q := by
    unfold splitDigit
    have := Nat.le_sqrt.mpr (show 1*1≤size q by omega)
    omega
  have hpow : innerCap q ≤ (splitDigit q)^17 := calc
    _ ≤ 2*((splitDigit q)^2)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₀.le _)
    _ ≤ (splitDigit q)*((splitDigit q)^2)^8 := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring
  by_contra! hh
  exact hK.not_ge (hpow.trans ((Nat.pow_le_pow_right (by omega : 0<splitDigit q)
    (by omega : 17≤digitCount v (splitDigit q))).trans (digit_power_le _ hp _)))

theorem signed_deep_cut {q : ℕ} (hs : 0<size q) (hQ : 1≤depth q) (hdeep : (depth q)^2<q)
    (d : List ℕ) (hd : ∀ b∈d,0<b) (hden : K d=q) (B : ℕ) :
    |signed B d| ≤ |signed B (stopped (depth q) d)|+|signed B (stopped (depth q) d.reverse)|+
      19*(B:ℝ)+middleNoise q := by
  obtain ⟨mid,he,hm⟩ := deep_split d hd hQ (hden ▸ hdeep)
  let l := stopped (depth q) d
  let r := stopped (depth q) d.reverse
  change d=l++mid++r.reverse at he
  have hb : |signed B d| ≤ |signed B l|+|signed B mid|+|signed B r| := by
    have hh := signed_triangle B (l++mid) r.reverse
    rw [←he,signed_reverse] at hh
    simp only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,one_mul] at hh
    linarith [signed_triangle B l mid]
  have hm' : |signed B mid| ≤ 19*(B:ℝ)+middleNoise q := by
    rcases hm with h | ⟨b,v,c,hm,hprod⟩
    · have hl : (mid.length:ℝ)≤1 := by exact_mod_cast h
      have hn : 0 ≤ middleNoise q := by unfold middleNoise; positivity
      linarith [signed_short B mid,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) B),
        Nat.cast_nonneg (α:=ℝ) B]
    · have hK : K v < innerCap q := by
        apply Nat.lt_of_mul_lt_mul_left (a:=(depth q+1)^2)
        rw [hden] at hprod
        exact hprod.trans_lt (depth_cross hs)
      have hv : ∀ a∈v,0<a := fun a ha => hd a (by rw [he,hm]; simp [ha])
      have hc := inner_digit_count hs hv hK
      have hl := length_le_clock hv hK.le
      have hm₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg (α:=ℝ) B)
      norm_num at hm₁
      have hm₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg (α:=ℝ) (splitDigit q))
      have hvb := signed_by_count B (splitDigit q) v
      have hbb := amount_abs B b
      have hcc := amount_abs B c
      have hec : |signed B [c]|=|amount B c| := by simp [signed]
      have ha := signed_triangle B v [c]
      rw [hec] at ha
      rw [hm,signed]
      apply (abs_sub ..).trans
      unfold middleNoise
      linarith [mul_comm (splitDigit q:ℝ) (clock (innerCap q):ℝ)]
  change |signed B d|≤|signed B l|+|signed B r|+19*(B:ℝ)+middleNoise q
  linarith

end
end Dedekind.GeneralAlternating
