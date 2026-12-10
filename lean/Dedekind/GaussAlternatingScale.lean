import Dedekind.GaussAlternatingRational

/-! # Uniform negligibility of whole-word signed small jumps along seven powers -/

open Filter Finset
open scoped Classical Topology

namespace Dedekind.GaussAlternating
noncomputable section

def smallJumpProbability (q : ℕ) (ε t : ℝ) : ℝ :=
  let L := Real.log (q:ℝ)
  let B := ⌊ε*L⌋₊
  PricingMedian.sampleMass (units q) (fun a => t < |signed B (digits a q)/L|)

private theorem sample_mono {q : ℕ} {f g : ℕ → Prop} (h : ∀ a, f a → g a) :
    PricingMedian.sampleMass (units q) f ≤ PricingMedian.sampleMass (units q) g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show (units q).filter f ⊆ (units q).filter g from
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,h a (mem_filter.mp ha).2⟩)

/-- The thresholded alternating sum uses every digit of the actual rational.
The estimate is uniform even before taking a denominator limit. -/
theorem seven_small_jump_bound {n : ℕ} (hn : 1≤n) {ε t : ℝ}
    (hε : 0≤ε) (ht : 0<t) (hcut : ε≤t/2) :
    smallJumpProbability (7^n) ε t ≤ (504000000000/Real.log 7)*ε/t^2 := by
  let L := Real.log ((7^n:ℕ):ℝ)
  let B := ⌊ε*L⌋₊
  let s := t*L/4
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hL : L=(n:ℝ)*Real.log 7 := by simp [L,Real.log_pow]
  have hnp : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hLp : 0<L := hL ▸ mul_pos hnp h7
  have hs : 0<s := by dsimp [s]; positivity
  have hB : (B:ℝ)≤ε*L := Nat.floor_le (mul_nonneg hε hLp.le)
  have hthreshold : 2*s+B≤t*L := by
    have hh := mul_le_mul_of_nonneg_right hcut hLp.le
    dsimp [s]; linarith
  have hsub : smallJumpProbability (7^n) ε t ≤
      PricingMedian.sampleMass (units (7^n)) (fun a => 2*s+B < |signed B (digits a (7^n))|) := by
    apply sample_mono
    intro a ha
    change t < |signed B (digits a (7^n))/L| at ha
    rw [abs_div,abs_of_pos hLp] at ha
    exact hthreshold.trans_lt ((lt_div_iff₀ hLp).mp ha)
  have hmain := (mul_le_mul_of_nonneg_right hsub (sq_nonneg s)).trans (seven_tail hn B hs.le)
  have hsize : 6*(n:ℝ)+1≤7*(n:ℝ) := by
    have h' : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hh : smallJumpProbability (7^n) ε t*s^2 ≤ 4500000000*(7*(n:ℝ))*(ε*L) :=
    hmain.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsize (by norm_num)) hB
      (Nat.cast_nonneg _) (by positivity))
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  apply (le_of_mul_le_mul_right (a:=s^2) _ (sq_pos_of_pos hs))
  calc
    _ = (smallJumpProbability (7^n) ε t*s^2)*t^2 := by ring
    _ ≤ (4500000000*(7*(n:ℝ))*(ε*L))*t^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by dsimp [s]; rw [hL]; field_simp [h7.ne']; ring

/-- Uniform-in-n formulation of the small-jump condition for stable convergence. -/
theorem seven_small_jump_vanish {t ρ : ℝ} (ht : 0<t) (hρ : 0<ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ, 1≤n → smallJumpProbability (7^n) ε t < ρ := by
  let C : ℝ := 504000000000/Real.log 7
  have hlim : Tendsto (fun ε : ℝ => C*ε/t^2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => C*ε/t^2) := by fun_prop
    simpa only [mul_zero,zero_div] using h.continuousAt (x:=0) |>.tendsto
  have hf : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε<t/2 ∧ C*ε/t^2<ρ :=
    ((gt_mem_nhds (half_pos ht)).and (hlim.eventually_lt_const hρ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hf,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with ε hh he n hn
  exact (seven_small_jump_bound hn he.le ht hh.1.le).trans_lt hh.2

end
end Dedekind.GaussAlternating
