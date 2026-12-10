import Dedekind.StoppedMaximumGeometry
import Dedekind.PrefixScale

/-! # Lévy concentration above and below a denominator stopping time -/

open Filter Finset
open scoped Topology

namespace Dedekind.StoppedMaximum
open Continuant
open SevenStoppedCorrelation (cutoff)

noncomputable section

def logQ (n : ℕ) : ℝ := Real.log ((7:ℝ)^n)
def window (c : ℝ) (n : ℕ) : ℕ := ⌊c*logQ n⌋₊
def chi : ℝ := Real.pi^2/(12*Real.log 2)

theorem chi_pos : 0 < chi := by unfold chi; positivity

theorem logQ_tendsto : Tendsto logQ atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<7))

theorem window_tendsto {c : ℝ} (hc : 0<c) : Tendsto (window c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (logQ_tendsto.const_mul_atTop hc)

theorem window_div_log {c : ℝ} (hc : 0<c) :
    Tendsto (fun n => (window c n : ℝ)/logQ n) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc.le).comp logQ_tendsto

theorem window_ratio {c x : ℝ} (hc : 0<c) (hx : 0<x) :
    Tendsto (fun n => (window c n : ℝ)/((window x n : ℝ)+1)) atTop (𝓝 (c/x)) := by
  have hd : Tendsto (fun n : ℕ => ((window x n : ℝ)+1)/logQ n) atTop (𝓝 x) := by
    simpa only [add_div,add_zero] using (window_div_log hx).add (logQ_tendsto.const_div_atTop (1:ℝ))
  refine ((window_div_log hc).div hd hx.ne').congr' ?_
  filter_upwards [logQ_tendsto.eventually_gt_atTop 0] with n hn
  change (window c n : ℝ)/logQ n/(((window x n : ℝ)+1)/logQ n)=(window c n : ℝ)/((window x n : ℝ)+1)
  field_simp [hn.ne']

private theorem clock_ratio (α : ℝ) {c : ℝ} (hc : 0<c) :
    Tendsto (fun n => α*logQ n/(window c n : ℝ)) atTop (𝓝 (α/c)) := by
  have hr := (tendsto_const_nhds (x:=α)).div (window_div_log hc) hc.ne'
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  change α/((window c n : ℝ)/logQ n)=α*logQ n/(window c n : ℝ)
  rw [div_div_eq_mul_div]

def Concentrates : Prop := ∀ ε : ℝ, 0<ε → ∀ η : ℝ, 0<η →
  ∀ᶠ m : ℕ in atTop, ∀ S : Finset (List ℕ),
    (∀ w ∈ S, w.length = m) → (∀ w ∈ S, ∀ b ∈ w, 0<b) →
    (∀ w ∈ S, ε*m ≤ |Real.log (K w:ℝ) - m*chi|) → ∑ w ∈ S, wordMass 0 w ≤ η

private theorem tail_mass {T : ℕ → Finset (List ℕ)} {m : ℕ → ℕ}
    (hc : Concentrates) (hm : Tendsto m atTop atTop)
    (hword : ∀ n w, w∈T n → w.length=m n ∧ ∀ b∈w, 0<b)
    (hgap : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ w ∈ T n,
      ε*m n ≤ |Real.log (K w:ℝ) - m n*chi|) :
    Tendsto (fun n => ∑ w ∈ T n, wordMass 0 w) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hgap'⟩ := hgap
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact Eventually.of_forall fun n => hz.trans_le (sum_nonneg fun w hw => by
      rw [wordMass_zero]
      exact sub_nonneg.mpr (wordEndpoints_bounds w (hword n w hw).2).2.1.le)
  · intro η hη
    filter_upwards [hm.eventually (hc ε hε (η/2) (half_pos hη)),hgap'] with n hn hg
    exact (hn _ (fun w hw => (hword n w hw).1) (fun w hw => (hword n w hw).2) hg).trans_lt (half_lt_self hη)

theorem slow_mass_tendsto (hc : Concentrates) (α : ℝ) {c : ℝ} (hp : 0<c) (ht : α/c<chi)
    (N : ℕ → ℕ) :
    Tendsto (fun n => ∑ w ∈ slow (cutoff α n) (N n) (window c n), wordMass 0 w) atTop (𝓝 0) := by
  apply tail_mass hc (window_tendsto hp)
  · intro n w hw
    obtain ⟨hl,hh⟩ := (mem_digitWords _ _ _).mp (mem_filter.mp hw).1
    exact ⟨hl,fun b hb => (hh b hb).1⟩
  let ε := (chi-α/c)/2
  have hε : 0<ε := half_pos (sub_pos.mpr ht)
  have hζ : α/c<chi-ε := by dsimp [ε]; linarith
  refine ⟨ε,hε,?_⟩
  filter_upwards [(clock_ratio α hp).eventually_lt_const hζ,(window_tendsto hp).eventually_gt_atTop 0]
    with n hn hm
  intro w hw
  have hw' := (mem_digitWords _ _ _).mp (mem_filter.mp hw).1
  have hK : (K w:ℝ) ≤ ((7:ℝ)^n)^α :=
    (Nat.cast_le.mpr (mem_filter.mp hw).2).trans (Nat.floor_le (by positivity))
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (K_pos_of_digits w (fun b hb => (hw'.2 b hb).1))) hK
  rw [Real.log_rpow (by positivity)] at hlog
  change Real.log (K w:ℝ) ≤ α * logQ n at hlog
  have ht' := (div_lt_iff₀ (Nat.cast_pos.mpr hm)).mp hn
  exact le_trans (by nlinarith only [ht',hlog] : ε*(window c n:ℝ) ≤ -(Real.log (K w:ℝ)-(window c n:ℝ)*chi))
    (neg_le_abs _)

theorem fast_mass_tendsto (hc : Concentrates) (α : ℝ) {c : ℝ} (hp : 0<c) (ht : chi<α/c)
    (N : ℕ → ℕ) :
    Tendsto (fun n => ∑ w ∈ fast (cutoff α n) (N n) (window c n), wordMass 0 w) atTop (𝓝 0) := by
  apply tail_mass hc (window_tendsto hp)
  · intro n w hw
    obtain ⟨hl,hh⟩ := (mem_digitWords _ _ _).mp (mem_filter.mp hw).1
    exact ⟨hl,fun b hb => (hh b hb).1⟩
  let ε := (α/c-chi)/2
  have hε : 0<ε := half_pos (sub_pos.mpr ht)
  have hζ : chi+ε<α/c := by dsimp [ε]; linarith
  refine ⟨ε,hε,?_⟩
  filter_upwards [(clock_ratio α hp).eventually_const_lt hζ,(window_tendsto hp).eventually_gt_atTop 0]
    with n hn hm
  intro w hw
  have hK : ((7:ℝ)^n)^α < (K w:ℝ) := by
    by_contra! hh
    exact (not_le_of_gt (mem_filter.mp hw).2) (Nat.le_floor hh)
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by positivity) α) hK
  rw [Real.log_rpow (by positivity)] at hlog
  change α*logQ n < Real.log (K w:ℝ) at hlog
  have ht' := (lt_div_iff₀ (Nat.cast_pos.mpr hm)).mp hn
  exact le_trans (by nlinarith only [ht',hlog] : ε*(window c n:ℝ) ≤ Real.log (K w:ℝ)-(window c n:ℝ)*chi)
    (le_abs_self _)

end
end Dedekind.StoppedMaximum
