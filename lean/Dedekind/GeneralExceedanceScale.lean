import Dedekind.SiftedCylinder

/-! # Deep-cut parameters for full words with arbitrary fixed denominator -/
open Filter
open scoped Topology
namespace Dedekind.GeneralExceedance
open Continuant
noncomputable section

def size (q : ℕ) : ℕ := ⌈Real.log (q:ℝ)⌉₊
def depth (q : ℕ) : ℕ := (q/(2*(size q)^8)).sqrt
def clock (q : ℕ) : ℕ := 2*Nat.log 2 q+1
def threshold (x : ℝ) (q : ℕ) : ℕ := ⌊x*Real.log (q:ℝ)⌋₊+1

theorem log_tendsto : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem size_tendsto : Tendsto size atTop atTop := tendsto_nat_ceil_atTop.comp log_tendsto

theorem length_le_clock {w : List ℕ} {q : ℕ} (hp : ∀ b∈w,0<b) (hK : K w≤q) : w.length≤clock q := by
  have h := Nat.le_log_of_pow_le (by decide : 1<2) ((ExceedanceTree.length_growth w hp).trans hK)
  unfold clock
  omega

theorem depth_square (q : ℕ) : 2*(size q)^8*(depth q)^2≤q := by
  calc
    _ ≤ (2*(size q)^8)*(q/(2*(size q)^8)) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ ≤ _ := Nat.mul_div_le _ _

theorem depth_cross {q : ℕ} (hs : 0<size q) : q<(depth q+1)^2*(2*(size q)^8) :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_sqrt' _)

theorem size_upper {q : ℕ} (hq : 1≤Real.log (q:ℝ)) : (size q:ℝ)≤2*Real.log (q:ℝ) := by
  have h := Nat.ceil_lt_add_one (Real.log_natCast_nonneg q)
  change (⌈Real.log (q:ℝ)⌉₊:ℝ)≤_
  linarith

theorem eventual_depth : ∀ᶠ q : ℕ in atTop, 7≤q ∧ 0<size q ∧ 2≤Real.log (size q) ∧
    1≤depth q ∧ 2*depth q<q ∧ (depth q)^2<q := by
  have hratio : Tendsto (fun q : ℕ => (Real.log (q:ℝ))^8/(q:ℝ)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hlogs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp size_tendsto)
  filter_upwards [eventually_ge_atTop 7,size_tendsto.eventually_gt_atTop 0,hlogs.eventually_ge_atTop 2,
    log_tendsto.eventually_ge_atTop 1,hratio.eventually_lt_const (by norm_num : (0:ℝ)<1/512)] with q hq hs hl hg hr
  have hqpos : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hx := pow_le_pow_left₀ (Nat.cast_nonneg (size q)) (size_upper hg) 8
  have hh := (div_lt_iff₀ hqpos).mp hr
  have hu : 2*(size q)^8≤q := by
    exact_mod_cast (show 2*(size q:ℝ)^8≤(q:ℝ) by nlinarith only [hx,hh])
  have hc : 1≤depth q := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by positivity : 0<2*(size q)^8)).mpr (by simpa using hu))
  have hs₁ : 1≤(size q)^8 := Nat.one_le_pow _ _ hs
  have hsq := depth_square q
  have hbound : 2*(depth q)^2≤q := (Nat.mul_le_mul_right ((depth q)^2) (show 2≤2*(size q)^8 by omega)).trans hsq
  have hlin : 2*depth q<q := by
    by_cases hd : depth q≤1
    · omega
    · nlinarith [Nat.zero_le ((depth q-2)^2)]
  exact ⟨hq,hs,hl,hc,hlin,by nlinarith⟩

theorem eventual_cross_scale {x : ℝ} (hx : 0<x) :
    ∀ᶠ q : ℕ in atTop, 2*(size q)^8≤(threshold x q)^9 := by
  have hbig := (log_tendsto.const_mul_atTop hx).eventually_ge_atTop (2*(2/x)^8)
  filter_upwards [hbig,log_tendsto.eventually_ge_atTop 1] with q hlarge hlog
  let B := threshold x q
  have hB : x*Real.log q<(B:ℝ) := by simpa [B,threshold] using Nat.lt_floor_add_one (x*Real.log (q:ℝ))
  have hX : (size q:ℝ)≤(2/x)*B := (size_upper hlog).trans (by
    have hh' := mul_le_mul_of_nonneg_left hB.le (show 0≤2/x by positivity)
    convert hh' using 1
    field_simp)
  have he := pow_le_pow_left₀ (Nat.cast_nonneg (size q)) hX 8
  have hs : 2*(2/x)^8≤(B:ℝ) := hlarge.trans hB.le
  have hnum : 2*(size q:ℝ)^8≤(B:ℝ)^9 := calc
    _ ≤ 2*((2/x)*(B:ℝ))^8 := by linarith
    _ = (2*(2/x)^8)*(B:ℝ)^8 := by ring
    _ ≤ (B:ℝ)*(B:ℝ)^8 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring
  exact_mod_cast hnum

theorem clock_bound {q : ℕ} (hq : 0<q) (hlog : 1≤Real.log (q:ℝ)) :
    (clock q:ℝ)≤(2/Real.log 2+1)*Real.log q := by
  have hh : ((Nat.log 2 q:ℕ):ℝ)*Real.log 2≤Real.log q := by
    have he := Real.log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hq.ne'))
    simpa using he
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ht := (le_div_iff₀ h2).mpr hh
  change ((2*Nat.log 2 q+1:ℕ):ℝ)≤_
  push_cast
  calc
    _ ≤ 2*(Real.log q/Real.log 2)+Real.log q := add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) hlog
    _ = _ := by ring

end
end Dedekind.GeneralExceedance
