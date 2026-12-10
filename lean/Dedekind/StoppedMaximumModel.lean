import Dedekind.StoppedMaximumScale

/-! # Passing from deterministic time to the true one-sided denominator stop -/

open Filter Finset MeasureTheory
open scoped Topology

namespace Dedekind.StoppedMaximum
open SevenStoppedCorrelation (cutoff)

noncomputable section

def FixedLaw (h γ : ℝ) : Prop := ∀ (N m : ℕ → ℕ), Tendsto N atTop atTop → ∀ t : ℝ,
  Tendsto (fun n => (m n : ℝ)/((N n : ℝ)+1)) atTop (𝓝 t) →
  Tendsto (fun n => γ*clipped h (cylinders (digitWords (N n) (m n)))) atTop
    (𝓝 (Real.exp (-t/Real.log 2)))

def survival (c x : ℝ) := Real.exp (-(c/x)/Real.log 2)

private theorem almost_all (hlaw : FixedLaw 1 1) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ B : ℕ → ℕ, Tendsto (fun n => volume.real (cylinders (digitWords (B n) (m n)))) atTop (𝓝 1) := by
  let B := fun n => (m n+1)^2
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono (f := m) (fun n => by dsimp [B]; nlinarith) hm
  have hd : Tendsto (fun n => (m n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n => (m n:ℝ)) (fun n => by linarith) (tendsto_natCast_atTop_atTop.comp hm)
  have hr : Tendsto (fun n => (m n:ℝ)/((B n:ℝ)+1)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by positivity) _ ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hd)
    intro n
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [B]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (m n)]
  have he (n : ℕ) : cylinders (digitWords (B n) (m n)) ∩ Set.Iic (1:ℝ) =
      cylinders (digitWords (B n) (m n)) :=
    Set.inter_eq_left.mpr (fun x hx => (cylinders_sub (Subset.rfl) hx).2)
  refine ⟨B,?_⟩
  simpa only [clipped,he,one_mul,neg_zero,zero_div,Real.exp_zero] using hlaw B m hB 0 hr

private theorem nearby_right {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝 a, P c) :
    ∃ c, a<c ∧ P c := by
  have h' : ∀ᶠ c in 𝓝[>] a, P c := h.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ c in 𝓝[>] a, a<c := self_mem_nhdsWithin
  exact (hp.and h').exists

private theorem nearby_left {a : ℝ} (ha : 0<a) {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝 a, P c) :
    ∃ c, c<a ∧ 0<c ∧ P c := by
  have h' : ∀ᶠ c in 𝓝[<] a, 0<c ∧ P c := ((lt_mem_nhds ha).and h).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ c in 𝓝[<] a, c<a := self_mem_nhdsWithin
  exact (hp.and h').exists

/-- The time of the one-sided denominator stop, in units of log q, is
sandwiched between arbitrary deterministic times on opposite sides of α/χ. -/
theorem stopped_survival_of_laws (hlevy : Concentrates) {h γ : ℝ} (hγ : 0≤γ)
    (hfixed : FixedLaw h γ) (hfull : FixedLaw 1 1) {α x : ℝ} (hα : 0<α) (hx : 0<x) :
    Tendsto (fun n => γ*clipped h (stoppedRegion (cutoff α n) (window x n))) atTop
      (𝓝 (survival (α/chi) x)) := by
  let a := α/chi
  have ha : 0<a := div_pos hα chi_pos
  have hQ (n : ℕ) : 1≤cutoff α n := by
    have hq : 1≤(7:ℝ)^n := one_le_pow₀ (by norm_num)
    exact Nat.le_floor (by simpa using Real.one_le_rpow hq hα.le)
  have hcont : Continuous (fun c => survival c x) := by unfold survival; fun_prop
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨c,hc,hprob⟩ := nearby_right ((hcont.continuousAt (x:=a)).tendsto.eventually_const_lt hz)
    have hcpos : 0<c := ha.trans hc
    have hratio : α/c<chi := (div_lt_iff₀ hcpos).mpr (by
      have h' := (div_lt_iff₀ chi_pos).mp hc
      linarith only [h',mul_comm c chi])
    have htest := hfixed (window x) (window c) (window_tendsto hx) _ (window_ratio hcpos hx)
    have herr := (slow_mass_tendsto hlevy α hcpos hratio (window x)).const_mul γ
    have hlow := htest.sub herr
    simp only [mul_zero,sub_zero] at hlow
    filter_upwards [(tendsto_order.mp hlow).1 z hprob] with n hn
    apply hn.trans_le
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (lower_comparison h (hQ n) (window x n) (window c n)) hγ
  · intro z hz
    obtain ⟨c,hc,hcpos,hprob⟩ := nearby_left ha ((hcont.continuousAt (x:=a)).tendsto.eventually_lt_const hz)
    have hratio : chi<α/c := (lt_div_iff₀ hcpos).mpr (by
      have h' := (lt_div_iff₀ chi_pos).mp hc
      linarith only [h',mul_comm c chi])
    obtain ⟨B,hB⟩ := almost_all hfull (window_tendsto hcpos)
    have htest := hfixed (window x) (window c) (window_tendsto hx) _ (window_ratio hcpos hx)
    have herr := (fast_mass_tendsto hlevy α hcpos hratio B).const_mul γ
    have hup := (htest.add ((hB.const_sub 1).const_mul γ)).add herr
    simp only [sub_self,mul_zero,add_zero] at hup
    filter_upwards [hup.eventually_lt_const hprob] with n hn
    apply lt_of_le_of_lt _ hn
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (upper_comparison h (cutoff α n) (window x n) (window c n) (B n)) hγ

end
end Dedekind.StoppedMaximum
