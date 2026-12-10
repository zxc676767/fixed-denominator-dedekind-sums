import Dedekind.SiftedSample
import Dedekind.ExceedanceSplit

/-! # True rational continued-fraction cylinders under the deep uniform sieve -/

open Finset
namespace Dedekind.Sifted
open Continuant
noncomputable section

theorem word_interval (q : ℕ) (hq : 2≤q) (w : List ℕ) (hw : ∀ b∈w,0<b) :
    ∃ A H : ℕ, wordSample q w⊆coprimes A H q ∧ (H:ℝ)≤q*wordMass 0 w+2 := by
  let l := (wordEndpoints w).1
  let r := (wordEndpoints w).2
  let a := ⌊(q:ℝ)*l⌋₊
  let b := ⌊(q:ℝ)*r⌋₊
  let A := a-1
  have hlr := wordEndpoints_bounds w hw
  have hl : 0≤l := hlr.1
  have hq' : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hab : a≤b := Nat.floor_mono (mul_le_mul_of_nonneg_left hlr.2.1.le hq'.le)
  have hA : A≤b := (Nat.sub_le _ _).trans hab
  refine ⟨A,b-A,?_,?_⟩
  · intro n hn
    obtain ⟨hu,hpre⟩ := mem_filter.mp hn
    obtain ⟨hr,hcop⟩ := mem_filter.mp hu
    have hnq := mem_range.mp hr
    have hnpos : 0<n := by
      by_contra! h
      have he : n=0 := by omega
      rw [he,Nat.coprime_zero_left] at hcop
      omega
    obtain ⟨hlo,hhi⟩ := (word_prefix_sandwich w hw (Nat.cast_pos.mp hq') hnq.le).2 hpre
    have ha' : (a:ℝ)≤n := (Nat.floor_le (mul_nonneg hq'.le hl)).trans
      (by simpa [mul_comm] using (le_div_iff₀ hq').mp hlo)
    have hb' : n≤b := Nat.le_floor (by simpa [mul_comm] using (div_le_iff₀ hq').mp hhi)
    have ha'' : a≤n := Nat.cast_le.mp ha'
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨by dsimp [A]; omega,by omega⟩,hcop⟩
  · rw [Nat.cast_sub hA,wordMass_zero]
    change (b:ℝ)-(A:ℝ)≤q*(r-l)+2
    have hb : (b:ℝ)≤q*r := Nat.floor_le (mul_nonneg hq'.le (hl.trans hlr.2.1.le))
    have ha : (q:ℝ)*l<(a:ℝ)+1 := Nat.lt_floor_add_one _
    have hA' : a≤A+1 := by dsimp [A]; omega
    have he : (a:ℝ)≤(A:ℝ)+1 := by exact_mod_cast hA'
    linarith

/-- The constant is independent of q, the word, and the position of its cell. -/
theorem cylinder_uniform {q X : ℕ} (hq : 2≤q) (hX : 0<X) (hlog : Real.log q≤X)
    (hlarge : 2≤Real.log X) {w : List ℕ} (hw : ∀ b∈w,0<b)
    (hK : 2*X^8*(K w)^2≤q) :
    ((wordSample q w).card:ℝ)/(units q).card ≤ 36*wordMass 0 w := by
  have hq' : 0<q := by omega
  have hqr : (0:ℝ)<q := Nat.cast_pos.mpr hq'
  have hk : (0:ℝ)<K w := Nat.cast_pos.mpr (K_pos_of_digits w hw)
  have hprev : word w 0 1≤K w := by
    have he : K (w++[1])=K w+word w 0 1 := by simp [K,word_append,word,step,Matrix.mul_apply,Fin.sum_univ_two]
    have := K_append_digit_le w 1 hw
    omega
  have hh : (X:ℝ)^8 ≤ q*wordMass 0 w := by
    rw [wordMass_zero,wordEndpoints_length w hw,mul_one_div,le_div_iff₀ (by positivity)]
    have hp : (word w 0 1:ℝ)≤K w := by exact_mod_cast hprev
    have he : 2*(X:ℝ)^8*(K w:ℝ)^2≤q := by exact_mod_cast hK
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hk.le) (pow_nonneg (Nat.cast_nonneg X) 8)
    nlinarith only [he,hm]
  obtain ⟨A,H,hs,hH⟩ := word_interval q hq w hw
  have hc := (Nat.cast_le.mpr (card_le_card hs) : ((wordSample q w).card:ℝ)≤(coprimes A H q).card).trans
    (interval_bound A H hq' hX hlog hlarge)
  have hφ : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq')
  have hXr : (1:ℝ)≤X := by exact_mod_cast hX
  have hone := one_le_pow₀ (n:=8) hXr
  have hcoeff : 4*((H:ℝ)+6*(X:ℝ)^8)≤36*(q*wordMass 0 w) := by linarith
  rw [units_card_eq_totient,div_le_iff₀ hφ]
  apply hc.trans
  rw [div_le_iff₀ hqr]
  exact (mul_le_mul_of_nonneg_right hcoeff hφ.le).trans_eq (by ring)

end
end Dedekind.Sifted
