import Dedekind.LevyStoppedPGF

/-! # The one-sided real stopped PGF for arbitrary growing scales -/

open Finset Filter
open scoped Topology
namespace Dedekind.StoppedPGF
open Continuant StoppedMaximum
noncomputable section

private theorem bad_words {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (S : ℕ → Finset (List ℕ))
    (hd : ∀ j w, w∈S j → w.length=m j ∧ ∀ b∈w, 0<b)
    {ε : ℝ} (hε : 0<ε) (he : ∀ᶠ j in atTop, ∀ w∈S j,
      ε*m j ≤ |Real.log (K w)-m j*chi|) :
    Tendsto (fun j => ∑ w∈S j,wordMass 0 w) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact .of_forall fun j => hr.trans_le (sum_nonneg fun w hw => Levy.positive_wordMass
      (by simp [Gauss.unitInterval]) w (hd j w hw).2)
  · intro η hη
    filter_upwards [hm.eventually (Levy.continuant_concentration hε (half_pos hη)),he] with j hj hh
    exact (hj _ (fun w hw => (hd j w hw).1) (fun w hw => (hd j w hw).2) hh).trans_lt (half_lt_self hη)

theorem slow_any (Q B m : ℕ → ℕ) (hm : Tendsto m atTop atTop) {d : ℝ}
    (hr : Tendsto (fun j => Real.log (Q j)/(m j:ℝ)) atTop (𝓝 d)) (hd : d<chi) :
    Tendsto (fun j => ∑ w∈slow (Q j) (B j) (m j),wordMass 0 w) atTop (𝓝 0) := by
  let ε := (chi-d)/2
  have hε : 0<ε := half_pos (sub_pos.mpr hd)
  apply bad_words hm _ (fun j w hw => by
    have hh := (mem_digitWords _ _ _).mp (mem_filter.mp hw).1
    exact ⟨hh.1,fun b hb => (hh.2 b hb).1⟩) hε
  have hbound : d<chi-ε := by dsimp [ε]; linarith
  filter_upwards [hr.eventually_lt_const hbound,hm.eventually_gt_atTop 0] with j hj hm'
  intro w hw
  have hp (b : ℕ) (hb : b∈w) : 0<b := ((mem_digitWords _ _ _).mp (mem_filter.mp hw).1).2 b hb |>.1
  have hK := Real.log_le_log (Nat.cast_pos.mpr (K_pos_of_digits w hp)) (Nat.cast_le.mpr (mem_filter.mp hw).2)
  have hh := (div_lt_iff₀ (Nat.cast_pos.mpr hm')).mp hj
  exact (by nlinarith only [hh,hK] : ε*m j ≤ -(Real.log (K w)-(m j:ℝ)*chi)).trans (neg_le_abs _)

theorem fast_any (Q B m : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) (hm : Tendsto m atTop atTop)
    {d : ℝ} (hr : Tendsto (fun j => Real.log (Q j)/(m j:ℝ)) atTop (𝓝 d)) (hd : chi<d) :
    Tendsto (fun j => ∑ w∈fast (Q j) (B j) (m j),wordMass 0 w) atTop (𝓝 0) := by
  let ε := (d-chi)/2
  have hε : 0<ε := half_pos (sub_pos.mpr hd)
  apply bad_words hm _ (fun j w hw => by
    have hh := (mem_digitWords _ _ _).mp (mem_filter.mp hw).1
    exact ⟨hh.1,fun b hb => (hh.2 b hb).1⟩) hε
  have hbound : chi+ε<d := by dsimp [ε]; linarith
  filter_upwards [hr.eventually_const_lt hbound,hm.eventually_gt_atTop 0,hQ.eventually_gt_atTop 0] with j hj hm' hq
  intro w hw
  have hK := Real.log_lt_log (Nat.cast_pos.mpr hq) (Nat.cast_lt.mpr (mem_filter.mp hw).2)
  have hh := (lt_div_iff₀ (Nat.cast_pos.mpr hm')).mp hj
  exact (by nlinarith only [hh,hK] : ε*m j ≤ Real.log (K w)-(m j:ℝ)*chi).trans (le_abs_self _)

def clock (N : ℕ → ℕ) (c : ℝ) (j : ℕ) := ⌊c*((N j:ℝ)+1)⌋₊

theorem clock_scale (N Q : ℕ → ℕ) (hN : Tendsto N atTop atTop) {c t : ℝ} (hc : 0<c)
    (ht : Tendsto (fun j => Real.log (Q j)/((N j:ℝ)+1)) atTop (𝓝 t)) :
    Tendsto (clock N c) atTop atTop ∧
    Tendsto (fun j => (clock N c j:ℝ)/((N j:ℝ)+1)) atTop (𝓝 c) ∧
    Tendsto (fun j => Real.log (Q j)/(clock N c j:ℝ)) atTop (𝓝 (t/c)) := by
  have hden : Tendsto (fun j => (N j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun j => (N j:ℝ)) (fun _ => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have hratio : Tendsto (fun j => (clock N c j:ℝ)/((N j:ℝ)+1)) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc.le).comp hden
  refine ⟨tendsto_nat_floor_atTop.comp (hden.const_mul_atTop hc),hratio,(ht.div hratio hc.ne').congr' ?_⟩
  filter_upwards with j
  change Real.log (Q j)/((N j:ℝ)+1)/((clock N c j:ℝ)/((N j:ℝ)+1))=Real.log (Q j)/(clock N c j:ℝ)
  rw [div_div_div_cancel_right₀ (by positivity : (N j:ℝ)+1 ≠ 0)]

/-- No relation to a discrete denominator is required of the cutoff `Q`.
If `log Q/(N+1) → t>0`, the PGF of the count of digits strictly above `N`
converges on both the full interval and its normalized lower half. -/
theorem side_limit_arbitrary {h γ : ℝ} (hh : (h=1 ∧ γ=1) ∨ (h=1/2 ∧ γ=2))
    (Q N : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) (hN : Tendsto N atTop atTop) {t z : ℝ}
    (ht0 : 0<t) (ht : Tendsto (fun j => Real.log (Q j)/((N j:ℝ)+1)) atTop (𝓝 t))
    (hz : z∈Gauss.unitInterval) :
    Tendsto (fun j => side h γ (Q j) (N j) z) atTop
      (𝓝 (Real.exp (-((1-z)*(t/chi)/Real.log 2)))) := by
  let a := t/chi
  have ha : 0<a := div_pos ht0 chi_pos
  have hγ : 0≤γ := by rcases hh with h | h <;> rw [h.2] <;> norm_num
  have hcont : Continuous (fun c : ℝ => Real.exp (-((1-z)*c/Real.log 2))) := by fun_prop
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨c,hc,hprob⟩ := upper_near ((hcont.continuousAt (x:=a)).tendsto.eventually_const_lt hv)
    have hcpos : 0<c := ha.trans hc
    have hratio : t/c<chi := (div_lt_iff₀ hcpos).mpr (by
      have h' := (div_lt_iff₀ chi_pos).mp hc
      linarith only [h',mul_comm c chi])
    obtain ⟨hm,htime,hd⟩ := clock_scale N Q hN hcpos ht
    let m := clock N c
    let B := fun j => alphabet (m j)
    have hfit := fixed_limit hh N m hN hm htime hz
    have he := (slow_any Q B m hm hd hratio).const_mul γ
    have h := hfit.sub he
    simp only [mul_zero,sub_zero] at h
    filter_upwards [(tendsto_order.mp h).1 v hprob,hQ.eventually_ge_atTop 1] with j hj hq
    apply hj.trans_le
    rw [side_scaled _ γ,fixed_scaled _ γ,←mul_sub]
    exact mul_le_mul_of_nonneg_left (lower_comparison _ hq _ _ _ hz) hγ
  · intro v hv
    obtain ⟨c,hc,hcpos,hprob⟩ := lower_near ha ((hcont.continuousAt (x:=a)).tendsto.eventually_lt_const hv)
    have hratio : chi<t/c := (lt_div_iff₀ hcpos).mpr (by
      have h' := (lt_div_iff₀ chi_pos).mp hc
      linarith only [h',mul_comm c chi])
    obtain ⟨hm,htime,hd⟩ := clock_scale N Q hN hcpos ht
    let m := clock N c
    let B := fun j => alphabet (m j)
    have hfit := fixed_limit hh N m hN hm htime hz
    have he := (fast_any Q B m hQ hm hd hratio).const_mul γ
    have hm' := ((full_dictionary hm).const_sub 1).const_mul γ
    have h := (hfit.add hm').add he
    simp only [sub_self,mul_zero,add_zero] at h
    filter_upwards [h.eventually_lt_const hprob] with j hj
    apply lt_of_le_of_lt _ hj
    rw [side_scaled _ γ,fixed_scaled _ γ,←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (upper_comparison _ _ _ _ _ hz) hγ

end
end Dedekind.StoppedPGF
