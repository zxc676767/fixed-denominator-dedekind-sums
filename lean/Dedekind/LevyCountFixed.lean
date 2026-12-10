import Dedekind.LevyCountKernel
import Dedekind.StoppedMaximumFixed

/-! # Fixed-time exceedance PGFs in full and half Lebesgue intervals -/

open Filter Finset MeasureTheory
open scoped Topology
namespace Dedekind.StoppedPGF
open Gauss StoppedMaximum
noncomputable section

def fixed (h γ : ℝ) (B N m : ℕ) (z : ℝ) : ℝ :=
  ∑ w ∈ digitWords B m, mark N z w*(γ*volume.real (realWordCell w ∩ Set.Iic h))

def side (h γ : ℝ) (Q N : ℕ) (z : ℝ) : ℝ :=
  ∑ w ∈ admissibleWords Q, z^(digitCount w (N+1))*
    (γ*volume.real (realStoppedCell Q w ∩ Set.Iic h))

theorem clipped_full (w : List ℕ) (hw : ∀ b ∈ w, 0<b) :
    volume.real (realWordCell w ∩ Set.Iic (1:ℝ)) = wordMass 0 w := by
  have ht := wordEndpoints_bounds w hw
  rw [Set.inter_eq_left.mpr (fun x hx => hx.2.trans ht.2.2)]
  simpa [wordLengthMass] using realWordCell_volume w hw

theorem fixed_full (B N m : ℕ) (z : ℝ) : fixed 1 1 B N m z = finitePGF B N z m 0 := by
  apply sum_congr rfl
  intro w hw
  rw [clipped_full w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1),one_mul]

theorem lower_cell (n : ℕ) (w : List ℕ) (hw : ∀ b ∈ w, 0<b) :
    volume.real (realWordCell ((n+1)::w) ∩ Set.Iic (1/2:ℝ)) =
      if n=0 then 0 else wordMass 0 ((n+1)::w) := by
  have hp : ∀ b ∈ (n+1)::w, 0<b := by simpa using hw
  by_cases hn : n=0
  · subst n
    have he : realWordCell ((0+1)::w) ∩ Set.Iic (1/2:ℝ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hh⟩
      have ht := realWordCell_subset_of_prefix (w:=[1]) (v:=1::w) ⟨w,rfl⟩ hp hx
      have hlo : (1/2:ℝ)<x := by norm_num [realWordCell,wordEndpoints] at ht; exact ht.1
      exact (not_lt_of_ge hh) hlo
    rw [he,if_pos rfl]
    simp
  · have hbound : (2:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
    have he := (wordEndpoints_bounds w hw).1
    have hsub : realWordCell ((n+1)::w) ⊆ Set.Iic (1/2:ℝ) := by
      intro x hx
      have hx' := hx.2
      change x ≤ 1/(((n+1:ℕ):ℝ)+(wordEndpoints w).1) at hx'
      push_cast at hx'
      exact hx'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    rw [Set.inter_eq_left.mpr hsub,if_neg hn,realWordCell_volume _ hp]
    simp [wordLengthMass]

theorem fixed_half (B N m : ℕ) (hB : 1≤B) (hN : 1≤N) (z : ℝ) :
    fixed (1/2) 2 B N m z = 2*finitePGF B N z m 0-finitePGF B N z (m-1) 1 := by
  cases m with
  | zero =>
    norm_num [fixed,finitePGF,mark,digitCount,digitWords,realWordCell,wordEndpoints,wordMass,
      Set.Ioc_inter_Iic]
  | succ m =>
    let s (n : ℕ) := ∑ w ∈ digitWords B m, mark N z ((n+1)::w)*wordMass 0 ((n+1)::w)
    have hfull : finitePGF B N z (m+1) 0 = ∑ n ∈ range B, s n := Levy.sum_digitWords_cons ..
    have hzero : s 0 = (1/2:ℝ)*finitePGF B N z m 1 := by
      unfold s finitePGF
      rw [mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [wordMass_cons 0 w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)
        (by simp [Gauss.unitInterval]),mark_cons]
      norm_num [show 0<N by omega, weight_closed, branch, den]
      ring
    have hpart : fixed (1/2) 2 B N (m+1) z = ∑ n ∈ range B, (if n=0 then 0 else 2*s n) := by
      unfold fixed
      rw [Levy.sum_digitWords_cons]
      apply sum_congr rfl
      intro n _
      by_cases hn : n=0
      · rw [if_pos hn]
        apply sum_eq_zero
        intro w hw
        rw [lower_cell n w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1),if_pos hn]
        ring
      · rw [if_neg hn]
        unfold s
        rw [mul_sum]
        apply sum_congr rfl
        intro w hw
        rw [lower_cell n w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1),if_neg hn]
        ring
    have he : (∑ n ∈ range B, (if n=0 then 0 else 2*s n)) + 2*s 0 = 2*∑ n ∈ range B, s n := by
      have hn : 0 ∈ range B := mem_range.mpr (by omega)
      calc
        _ = (∑ n ∈ range B, (if n=0 then 0 else 2*s n))+
            ∑ n ∈ range B, (if n=0 then 2*s 0 else 0) := by simp [hn]
        _ = _ := by
          conv_rhs => rw [mul_sum]
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro n _
          by_cases hz : n=0 <;> simp [hz]
    rw [hpart,hfull,Nat.add_sub_cancel]
    linarith

theorem point_limit (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) {t r z : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ)/((N n:ℝ)+1)) atTop (𝓝 t))
    (hz : z∈Gauss.unitInterval) (hr : r∈Gauss.unitInterval) :
    Tendsto (fun n => digitPGF (N n) z (m n) r) atTop (𝓝 (Real.exp (-((1-z)*t/Real.log 2)))) := by
  have hd : Tendsto (fun n : ℕ => (N n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => (N n:ℝ)) (fun n => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have he : Tendsto (fun n => digitPGF (N n) z (m n) r-gaussMean (digitPGF (N n) z (m n)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => (125:ℝ)/((N n:ℝ)+1)) _ (tendsto_const_nhds.div_atTop hd)
    filter_upwards [hN.eventually_ge_atTop 4] with n hn
    simpa using iterate_sub_gaussMean_le (show 0≤(125:ℝ)/((N n:ℝ)+1) by positivity)
      (digitPGF_lip hn hz (m n)) 0 hr
  simpa using he.add (gauss_digit_poisson_pgf N m hN hm hz)

def alphabet (m : ℕ) : ℕ := (m+1)^2

theorem alphabet_error {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (m n:ℝ)*(2/((alphabet (m n):ℝ)+1))) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => (m n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => (m n:ℝ)) (fun n => by linarith) (tendsto_natCast_atTop_atTop.comp hm)
  apply squeeze_zero (fun n => by positivity) _ ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hd)
  intro n
  rw [mul_div_assoc']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold alphabet
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (m n)]

theorem finite_limit (B N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) {t r z : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ)/((N n:ℝ)+1)) atTop (𝓝 t))
    (hB : Tendsto (fun n => (m n:ℝ)*(2/((B n:ℝ)+1))) atTop (𝓝 0))
    (hz : z∈Gauss.unitInterval) (hr : r∈Gauss.unitInterval) :
    Tendsto (fun n => finitePGF (B n) (N n) z (m n) r) atTop (𝓝 (Real.exp (-((1-z)*t/Real.log 2)))) := by
  have he := squeeze_zero (fun n => (finitePGF_error (B n) (N n) (m n) hz hr).1)
    (fun n => (finitePGF_error (B n) (N n) (m n) hz hr).2) hB
  simpa only [sub_sub_cancel,sub_zero] using (point_limit N m hN hm hz hr).sub he

end
end Dedekind.StoppedPGF
