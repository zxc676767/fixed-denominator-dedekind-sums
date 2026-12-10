import Dedekind.LevyCountComparison
import Dedekind.LevyTime

/-! # The probability generating function of all large digits before the denominator cutoff -/

open Finset MeasureTheory Filter
open scoped Topology
namespace Dedekind.StoppedPGF

open StoppedMaximum
open SevenStoppedCorrelation (cutoff)
noncomputable section

theorem pred_ratio (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) {t : ℝ}
    (h : Tendsto (fun n => (m n:ℝ)/((N n:ℝ)+1)) atTop (𝓝 t)) :
    Tendsto (fun n => ((m n-1:ℕ):ℝ)/((N n:ℝ)+1)) atTop (𝓝 t) := by
  have hd : Tendsto (fun n : ℕ => (N n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => (N n:ℝ)) (fun n => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have hsmall : Tendsto (fun n => (1:ℝ)/((N n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.sub hsmall) h
  · intro n
    dsimp
    rw [←one_div,←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn : m n ≤ m n-1+1 := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hn)
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem fixed_limit {h γ : ℝ} (hh : (h=1 ∧ γ=1) ∨ (h=1/2 ∧ γ=2))
    (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hm : Tendsto m atTop atTop) {t z : ℝ}
    (ht : Tendsto (fun n => (m n:ℝ)/((N n:ℝ)+1)) atTop (𝓝 t)) (hz : z∈Gauss.unitInterval) :
    Tendsto (fun n => fixed h γ (alphabet (m n)) (N n) (m n) z) atTop
      (𝓝 (Real.exp (-((1-z)*t/Real.log 2)))) := by
  let B := fun n => alphabet (m n)
  have ha := finite_limit B N m hN ht (alphabet_error hm) hz (r:=0) (by simp [Gauss.unitInterval])
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [B,fixed_full] using ha
  · have he : Tendsto (fun n => ((m n-1:ℕ):ℝ)*(2/((B n:ℝ)+1))) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => by positivity) _ (alphabet_error hm)
      intro n
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    have hb := finite_limit B N (fun n => m n-1) hN (pred_ratio N m hN ht) he hz (r:=1) (by simp [Gauss.unitInterval])
    have hc := (ha.const_mul 2).sub hb
    rw [show 2*Real.exp (-((1-z)*t/Real.log 2))-Real.exp (-((1-z)*t/Real.log 2)) =
      Real.exp (-((1-z)*t/Real.log 2)) by ring] at hc
    apply hc.congr'
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hB1 : 1 ≤ B n := by
      change 1 ≤ (m n + 1)^2
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.succ_ne_zero _))
    exact (fixed_half _ _ _ hB1 hn z).symm

theorem full_dictionary {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => volume.real (cylinders (digitWords (alphabet (m n)) (m n)))) atTop (𝓝 1) := by
  let B := fun n => alphabet (m n)
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono (f:=m) (fun n => by dsimp [B,alphabet]; nlinarith) hm
  have hr : Tendsto (fun n => (m n:ℝ)/((B n:ℝ)+1)) atTop (𝓝 0) := by
    have he := (alphabet_error hm).div_const 2
    convert he using 1
    · ext n; dsimp [B]; ring
    · norm_num
  have he (n : ℕ) : cylinders (digitWords (B n) (m n)) ∩ Set.Iic (1:ℝ) =
      cylinders (digitWords (B n) (m n)) :=
    Set.inter_eq_left.mpr (fun _ hx => (cylinders_sub Subset.rfl hx).2)
  simpa only [clipped,he,one_mul,neg_zero,zero_div,Real.exp_zero] using full_fixed_law B m hB 0 hr

theorem lower_near {a : ℝ} (ha : 0<a) {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝 a, P c) :
    ∃ c, c<a ∧ 0<c ∧ P c := by
  have hg : ∀ᶠ c in 𝓝[<] a, 0<c ∧ P c := ((lt_mem_nhds ha).and h).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ c in 𝓝[<] a, c<a := self_mem_nhdsWithin
  exact (hp.and hg).exists

theorem upper_near {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝 a, P c) :
    ∃ c, a<c ∧ P c := by
  have hg : ∀ᶠ c in 𝓝[>] a, P c := h.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ c in 𝓝[>] a, a<c := self_mem_nhdsWithin
  exact (hp.and hg).exists

theorem side_limit {h γ : ℝ} (hh : (h=1 ∧ γ=1) ∨ (h=1/2 ∧ γ=2))
    {α x z : ℝ} (hα : 0<α) (hx : 0<x) (hz : z∈Gauss.unitInterval) :
    Tendsto (fun n => side h γ (cutoff α n) (window x n) z) atTop
      (𝓝 (Real.exp (-((1-z)*(α/chi/x)/Real.log 2)))) := by
  let a := α/chi
  have ha : 0<a := div_pos hα chi_pos
  have hγ : 0≤γ := by rcases hh with h | h <;> rw [h.2] <;> norm_num
  have hQ (n : ℕ) : 1 ≤ cutoff α n := by
    have hq : 1 ≤ (7:ℝ)^n := one_le_pow₀ (by norm_num)
    exact Nat.le_floor (by simpa using Real.one_le_rpow hq hα.le)
  have hL : Concentrates := fun _ hε _ hη => Levy.continuant_concentration hε hη
  have hcont : Continuous (fun c : ℝ => Real.exp (-((1-z)*(c/x)/Real.log 2))) := by fun_prop
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨c,hc,hprob⟩ := upper_near ((hcont.continuousAt (x:=a)).tendsto.eventually_const_lt hv)
    have hcpos : 0<c := ha.trans hc
    have hratio : α/c<chi := (div_lt_iff₀ hcpos).mpr (by
      have hh := (div_lt_iff₀ chi_pos).mp hc
      linarith only [hh,mul_comm c chi])
    let B := fun n => alphabet (window c n)
    have htest := fixed_limit hh (window x) (window c) (window_tendsto hx) (window_tendsto hcpos)
      (window_ratio hcpos hx) hz
    have herr := (slow_mass_tendsto hL α hcpos hratio B).const_mul γ
    have hlow := htest.sub herr
    simp only [mul_zero,sub_zero] at hlow
    filter_upwards [(tendsto_order.mp hlow).1 v hprob] with n hn
    apply hn.trans_le
    rw [side_scaled h γ, fixed_scaled h γ,←mul_sub]
    exact mul_le_mul_of_nonneg_left (lower_comparison h (hQ n) _ _ _ hz) hγ
  · intro v hv
    obtain ⟨c,hc,hcpos,hprob⟩ := lower_near ha ((hcont.continuousAt (x:=a)).tendsto.eventually_lt_const hv)
    have hratio : chi<α/c := (lt_div_iff₀ hcpos).mpr (by
      have hh := (lt_div_iff₀ chi_pos).mp hc
      linarith only [hh,mul_comm c chi])
    let B := fun n => alphabet (window c n)
    have hf := fixed_limit hh (window x) (window c) (window_tendsto hx) (window_tendsto hcpos)
      (window_ratio hcpos hx) hz
    have herr := (fast_mass_tendsto hL α hcpos hratio B).const_mul γ
    have hmissing := ((full_dictionary (window_tendsto hcpos)).const_sub 1).const_mul γ
    have hu := (hf.add hmissing).add herr
    simp only [sub_self,mul_zero,add_zero] at hu
    filter_upwards [hu.eventually_lt_const hprob] with n hn
    apply lt_of_le_of_lt _ hn
    rw [side_scaled h γ,fixed_scaled h γ,←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (upper_comparison h _ _ _ _ hz) hγ

theorem side_full {α x z : ℝ} (hα : 0<α) (hx : 0<x) (hz : z∈Gauss.unitInterval) :
    Tendsto (fun n => side 1 1 (cutoff α n) (window x n) z) atTop
      (𝓝 (Real.exp (-((1-z)*(α/chi/x)/Real.log 2)))) :=
  side_limit (Or.inl ⟨rfl,rfl⟩) hα hx hz

theorem side_half {α x z : ℝ} (hα : 0<α) (hx : 0<x) (hz : z∈Gauss.unitInterval) :
    Tendsto (fun n => side (1/2) 2 (cutoff α n) (window x n) z) atTop
      (𝓝 (Real.exp (-((1-z)*(α/chi/x)/Real.log 2)))) :=
  side_limit (Or.inr ⟨rfl,rfl⟩) hα hx hz

end
end Dedekind.StoppedPGF
