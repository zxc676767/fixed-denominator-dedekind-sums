import Dedekind.GeneralEntireTransfer
import Dedekind.SevenParityProfiles

/-! # Real continuous and full rational digit profiles along a denominator sequence -/

open Filter
open scoped Topology
namespace Dedekind.GeneralEntire
open GeneralStopped (cutoff)
open StoppedMaximum (chi)
open ParityPGF (RealProfile Valid rate factor wordTest Good penalty)
noncomputable section

def scaled (c : RealProfile) (q : ℕ) : ParityPGF.Profile := c.map fun p => (window p.1 q,p.2)

theorem log_tendsto : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem window_tendsto {x : ℝ} (hx : 0<x) : Tendsto (window x) atTop atTop :=
  tendsto_nat_floor_atTop.comp (log_tendsto.const_mul_atTop hx)

theorem window_scale {x : ℝ} (hx : 0<x) :
    Tendsto (fun q : ℕ => ((window x q:ℝ)+1)/Real.log (q:ℝ)) atTop (𝓝 x) := by
  have hf := (tendsto_nat_floor_mul_div_atTop hx.le).comp log_tendsto
  simpa only [window,add_div,add_zero] using hf.add (log_tendsto.const_div_atTop (1:ℝ))

theorem cutoff_ratio {α x : ℝ} (hα : 0<α) (hx : 0<x) : Tendsto (cutoff α) atTop atTop ∧
    Tendsto (fun q : ℕ => Real.log (cutoff α q)/((window x q:ℝ)+1)) atTop (𝓝 (α/x)) := by
  let F := fun q : ℕ => (q:ℝ)^α
  have hF : Tendsto F atTop atTop := (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  refine ⟨tendsto_nat_floor_atTop.comp hF,?_⟩
  have hf : Tendsto (fun j : ℕ => (⌊F j⌋₊:ℝ)/F j) atTop (𝓝 1) := by
    simpa using (tendsto_nat_floor_mul_div_atTop (by norm_num : (0:ℝ)≤1)).comp hF
  have hlog : Tendsto (fun j : ℕ => Real.log ((⌊F j⌋₊:ℝ)/F j)) atTop (𝓝 0) := by
    simpa using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hf
  have hn : Tendsto (fun q : ℕ => Real.log (cutoff α q)/Real.log (q:ℝ)) atTop (𝓝 α) := by
    have ht := (hlog.div_atTop log_tendsto).add (tendsto_const_nhds (x:=α))
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [log_tendsto.eventually_gt_atTop 0,hF.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with q hl hfj hq
    have hp : 0<(q:ℝ) := by exact_mod_cast hq
    have hf' : 0<F q := zero_lt_one.trans_le hfj
    have hfl : 1≤⌊F q⌋₊ := Nat.le_floor (by simpa using hfj)
    have hfl' : (⌊F q⌋₊:ℝ)≠0 := (Nat.cast_pos.mpr hfl).ne'
    change Real.log ((⌊F q⌋₊:ℝ)/F q)/Real.log (q:ℝ)+α=Real.log (⌊F q⌋₊:ℝ)/Real.log (q:ℝ)
    rw [Real.log_div hfl' hf'.ne',show Real.log (F q)=α*Real.log (q:ℝ) from Real.log_rpow hp α]
    field_simp [hl.ne']
    ring
  apply (hn.div (window_scale hx) hx.ne').congr'
  filter_upwards [log_tendsto.eventually_gt_atTop 0] with q hq
  exact div_div_div_cancel_right₀ hq.ne' ..

theorem scaled_good {x : ℝ} {c : RealProfile} (hc : Valid x c) (q : ℕ) : Good (window x q) (scaled c q) := by
  intro p hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right (hc b hb).1 (Real.log_natCast_nonneg q)),(hc b hb).2⟩

theorem log_hole {y : ℝ} (hy : 0<y) :
    Tendsto (fun q : ℕ => Real.log (q:ℝ)*Gauss.holeMass (window y q)) atTop (𝓝 (1/(y*Real.log 2))) := by
  have h := ((window_scale hy).inv₀ hy.ne').mul (Gauss.holeMass_asymptotic.comp (window_tendsto hy))
  convert h using 1
  · ext q
    dsimp
    field_simp [show (window y q:ℝ)+1≠0 by positivity]
  · congr 1
    ring

theorem log_penalty {x : ℝ} (hx : 0<x) {c : RealProfile} (hc : Valid x c) :
    Tendsto (fun q : ℕ => Real.log (q:ℝ)*penalty (scaled c q)) atTop (𝓝 (rate c)) := by
  induction c with
  | nil => simp [scaled,rate,penalty]
  | cons p c ih =>
    rcases p with ⟨y,z⟩
    have hy := hx.trans_le (hc (y,z) (by simp)).1
    have h := ((ih fun p hp => hc p (by simp [hp])).const_mul z).add ((log_hole hy).const_mul (1-z))
    convert h using 1
    · ext q; simp [scaled,penalty]; ring
    · congr 1; simp only [rate]; ring

theorem window_penalty {x : ℝ} (hx : 0<x) {c : RealProfile} (hc : Valid x c) :
    Tendsto (fun q : ℕ => ((window x q:ℝ)+1)*penalty (scaled c q)) atTop (𝓝 (x*rate c)) := by
  apply ((window_scale hx).mul (log_penalty hx hc)).congr'
  filter_upwards [log_tendsto.eventually_gt_atTop 0] with q hq
  field_simp [hq.ne']

/-- The continuum stopped-word profile uses the actual real logarithm of
each denominator, with no assumption about its factorization. -/
theorem side_profile {h γ : ℝ} (hh : (h=1∧γ=1) ∨ (h=1/2∧γ=2))
    {x α : ℝ} (hx : 0<x) (hα : 0<α) {c d : RealProfile} (hc : Valid x c) (hd : Valid x d) :
    Tendsto (fun q : ℕ => SevenParity.sideTest h γ (cutoff α q) (factor (scaled c q)) (factor (scaled d q))) atTop
      (𝓝 (Real.exp (-(α/chi*(rate c+rate d)/2)))) := by
  obtain ⟨hQ,ht⟩ := cutoff_ratio hα hx
  have hh' := ParityPGF.side_profile_limit hh (cutoff α) (window x) (scaled c) (scaled d) hQ (window_tendsto hx)
    (.of_forall fun q => ⟨scaled_good hc q,scaled_good hd q⟩) (div_pos hα hx) ht (window_penalty hx hc) (window_penalty hx hd)
  convert hh' using 2
  congr 2
  field_simp [hx.ne']

theorem entire_profile (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hB : BranchControl q)
    {x : ℝ} (hx : 0<x) (c d : RealProfile) (hc : Valid x c) (hd : Valid x d) :
    Tendsto (fun n => average (q n) (fun a => wordTest (scaled c (q n)) (scaled d (q n)) (digits a (q n))))
      atTop (𝓝 (Real.exp (-(6*Real.log 2/Real.pi^2)*(rate c+rate d)))) := by
  let F := fun n => factor (scaled c (q n))
  let G := fun n => factor (scaled d (q n))
  let L := fun α => Real.exp (-(α/chi*(rate c+rate d)/2))
  have h := entire_of_reference q hq hB hx F G (fun n => ParityPGF.factor_range (scaled_good hc (q n)))
    (fun n => ParityPGF.factor_range (scaled_good hd (q n)))
    (fun n b hb => ⟨ParityPGF.factor_small (scaled_good hc (q n)) (by omega),ParityPGF.factor_small (scaled_good hd (q n)) (by omega)⟩)
    (fun α => (L α)^2) (by dsimp [L]; fun_prop) (fun α hα _ => by
      have h₁ := (side_profile (Or.inl ⟨rfl,rfl⟩) hx hα hc hd).comp hq
      have h₂ := (side_profile (Or.inr ⟨rfl,rfl⟩) hx hα hd hc).comp hq
      have h₃ := (side_profile (Or.inr ⟨rfl,rfl⟩) hx hα hc hd).comp hq
      rw [add_comm (rate d) (rate c)] at h₂
      have ht := h₁.mul ((h₂.div_const 2).add (h₃.div_const 2))
      have he (y : ℝ) : y*(y/2+y/2)=y^2 := by ring
      simpa only [he] using ht)
  have he : (L (1/2))^2=Real.exp (-(6*Real.log 2/Real.pi^2)*(rate c+rate d)) := by
    unfold L chi
    rw [sq,←Real.exp_add]
    congr 1
    field_simp [Real.pi_ne_zero,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  simpa only [he] using h

end
end Dedekind.GeneralEntire
