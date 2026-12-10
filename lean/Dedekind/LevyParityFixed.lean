import Dedekind.LevyParityLimit
import Dedekind.LevyAnyStoppedPGF

/-! # Fixed-length alternating Poisson tests on the full and lower-half interval -/
open Finset Filter MeasureTheory
open scoped Topology
namespace Dedekind.ParityPGF
open Gauss
noncomputable section

def wordTest (c d : Profile) (w : List ℕ) : ℝ := test w (factor c) (factor d)

theorem fixed_full (B m : ℕ) (c d : Profile) :
    WordTest.fixed 1 1 B m (wordTest c d)=finite B m c d 0 := by
  apply sum_congr rfl
  intro w hw
  rw [StoppedPGF.clipped_full w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1),one_mul,wordTest]

theorem fixed_half (B m : ℕ) {c d : Profile} (hB : 1≤B) (h1 : factor c 1=1) :
    WordTest.fixed (1/2) 2 B m (wordTest c d)=2*finite B m c d 0-finite B (m-1) d c 1 := by
  cases m with
  | zero => norm_num [WordTest.fixed,finite,wordTest,test,digitWords,realWordCell,wordEndpoints,wordMass,Set.Ioc_inter_Iic]
  | succ m =>
    let s (n : ℕ) := ∑ w∈digitWords B m,wordTest c d ((n+1)::w)*wordMass 0 ((n+1)::w)
    have hfull : finite B (m+1) c d 0=∑ n∈range B,s n := Levy.sum_digitWords_cons ..
    have hzero : s 0=(1/2:ℝ)*finite B m d c 1 := by
      unfold s finite
      rw [mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [wordMass_cons 0 w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)
        (by simp [Gauss.unitInterval])]
      norm_num [wordTest,test,h1,weight_closed,branch,den]
      ring
    have hpart : WordTest.fixed (1/2) 2 B (m+1) (wordTest c d) =
        ∑ n∈range B,(if n=0 then 0 else 2*s n) := by
      unfold WordTest.fixed
      rw [Levy.sum_digitWords_cons]
      apply sum_congr rfl
      intro n _
      by_cases hn : n=0
      · rw [if_pos hn]
        apply sum_eq_zero
        intro w hw
        rw [StoppedPGF.lower_cell n w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1),if_pos hn]
        ring
      · rw [if_neg hn]
        unfold s
        rw [mul_sum]
        apply sum_congr rfl
        intro w hw
        rw [StoppedPGF.lower_cell n w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1),if_neg hn]
        ring
    have he : (∑ n∈range B,(if n=0 then 0 else 2*s n))+2*s 0=2*∑ n∈range B,s n := by
      have hn : 0∈range B := mem_range.mpr (by omega)
      calc
        _ = (∑ n∈range B,(if n=0 then 0 else 2*s n))+∑ n∈range B,(if n=0 then 2*s 0 else 0) := by simp [hn]
        _ = _ := by
          conv_rhs => rw [mul_sum]
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro n _
          by_cases he : n=0 <;> simp [he]
    rw [hpart,hfull,Nat.add_sub_cancel]
    linarith

theorem fixed_profile_limit {h γ : ℝ} (hh : (h=1∧γ=1) ∨ (h=1/2∧γ=2))
    (I m : ℕ → ℕ) (c d : ℕ → Profile) (hI : Tendsto I atTop atTop) (hm : Tendsto m atTop atTop)
    (hG : ∀ᶠ j in atTop, Good (I j) (c j) ∧ Good (I j) (d j)) {t u v : ℝ}
    (ht : Tendsto (fun j => (m j:ℝ)/((I j:ℝ)+1)) atTop (𝓝 t))
    (hc : Tendsto (fun j => ((I j:ℝ)+1)*penalty (c j)) atTop (𝓝 u))
    (hd : Tendsto (fun j => ((I j:ℝ)+1)*penalty (d j)) atTop (𝓝 v)) :
    Tendsto (fun j => WordTest.fixed h γ (StoppedPGF.alphabet (m j)) (m j) (wordTest (c j) (d j))) atTop
      (𝓝 (Real.exp (-(t*(u+v)/2)))) := by
  let B := fun j => StoppedPGF.alphabet (m j)
  have ha := finite_profile_limit I B m c d hI hG ht hc hd (StoppedPGF.alphabet_error hm)
    (r:=0) (by simp [Gauss.unitInterval])
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [B,fixed_full] using ha
  · have he : Tendsto (fun j => ((m j-1:ℕ):ℝ)*(2/((B j:ℝ)+1))) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => by positivity) _ (StoppedPGF.alphabet_error hm)
      exact fun _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    have hb := finite_profile_limit I B (fun j => m j-1) d c hI (hG.mono fun _ hg => hg.symm)
      (StoppedPGF.pred_ratio I m hI ht) hd hc he (r:=1) (by simp [Gauss.unitInterval])
    rw [add_comm v u] at hb
    have htot := (ha.const_mul 2).sub hb
    rw [show 2*Real.exp (-(t*(u+v)/2))-Real.exp (-(t*(u+v)/2))=Real.exp (-(t*(u+v)/2)) by ring] at htot
    apply htot.congr'
    filter_upwards [hG,hI.eventually_ge_atTop 1] with j hg hj
    have hB : 1≤B j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.succ_ne_zero _))
    exact (fixed_half _ _ hB (factor_small hg.1 hj)).symm

end
end Dedekind.ParityPGF
