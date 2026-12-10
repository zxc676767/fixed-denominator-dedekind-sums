import Dedekind.GeneralFoldedLimit
import Dedekind.StoppedMaximumFixed
import Dedekind.LevyTime
import Dedekind.PrefixMaximum

/-! # Fixed-time cylinder probabilities after truncation at an arbitrary denominator power -/

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace Dedekind.GeneralPrefix
open Continuant
open GeneralStopped (cutoff)
open StoppedMaximum (chi cylinders clipped fast FixedLaw)

noncomputable section

def window (c : ℝ) (q : ℕ) : ℕ := ⌊c*Real.log (q:ℝ)⌋₊

theorem log_tendsto : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem window_tendsto {c : ℝ} (hc : 0<c) : Tendsto (window c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (log_tendsto.const_mul_atTop hc)

private theorem window_clock {c : ℝ} (hc : 0<c) :
    Tendsto (fun q : ℕ => (window c q:ℝ)/Real.log q) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc.le).comp log_tendsto

theorem window_ratio {c x : ℝ} (hc : 0<c) (hx : 0<x) :
    Tendsto (fun q => (window c q:ℝ)/((window x q:ℝ)+1)) atTop (𝓝 (c/x)) := by
  have hd : Tendsto (fun q : ℕ => ((window x q : ℝ)+1)/Real.log q) atTop (𝓝 x) := by
    simpa only [add_div,add_zero] using (window_clock hx).add (log_tendsto.const_div_atTop (1:ℝ))
  refine ((window_clock hc).div hd hx.ne').congr' ?_
  filter_upwards [log_tendsto.eventually_gt_atTop 0] with q hq
  change (window c q:ℝ)/Real.log q/(((window x q:ℝ)+1)/Real.log q) = _
  field_simp [hq.ne']

/-- Uniform Lévy concentration removes words crossing q^α by the prescribed
time. The finite digit bounds may grow arbitrarily fast. -/
theorem fast_mass {c α : ℝ} (hc : 0<c) (hgap : c*chi<α) (N : ℕ → ℕ) :
    Tendsto (fun q => ∑ w ∈ fast (cutoff α q) (N q) (window c q), wordMass 0 w)
      atTop (𝓝 0) := by
  let ε := (α/c-chi)/2
  have hclock : Tendsto (fun q : ℕ => α*Real.log q/(window c q:ℝ)) atTop (𝓝 (α/c)) := by
    have h := (tendsto_const_nhds (x:=α)).div (window_clock hc) hc.ne'
    apply h.congr (fun q => ?_)
    change α/((window c q:ℝ)/Real.log q) = α*Real.log q/(window c q:ℝ)
    rw [div_div_eq_mul_div]
  have ht : chi<α/c := (lt_div_iff₀ hc).mpr (by linarith only [hgap,mul_comm chi c])
  have hp : 0<ε := half_pos (sub_pos.mpr ht)
  have hζ : chi+ε<α/c := by dsimp [ε]; linarith
  apply tendsto_order.mpr
  constructor
  · intro z hz
    refine Eventually.of_forall fun q => hz.trans_le (sum_nonneg fun w hw => ?_)
    rw [wordMass_zero]
    exact sub_nonneg.mpr (wordEndpoints_bounds w
      (fun b hb => (((mem_digitWords _ _ _).mp (mem_filter.mp hw).1).2 b hb).1)).2.1.le
  · intro η hη
    filter_upwards [(window_tendsto hc).eventually (Levy.continuant_concentration hp (half_pos hη)),
      hclock.eventually_const_lt hζ,(window_tendsto hc).eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with q hlevy hratio hm hq
    apply lt_of_le_of_lt _ (half_lt_self hη)
    apply hlevy _ (fun w hw => ((mem_digitWords _ _ _).mp (mem_filter.mp hw).1).1)
      (fun w hw b hb => (((mem_digitWords _ _ _).mp (mem_filter.mp hw).1).2 b hb).1)
    intro w hw
    have hK : (q:ℝ)^α < K w := by
      by_contra! h
      exact (not_le_of_gt (mem_filter.mp hw).2) (Nat.le_floor h)
    have hqp : 0<(q:ℝ) := Nat.cast_pos.mpr hq
    have hk := Real.log_lt_log (Real.rpow_pos_of_pos hqp α) hK
    rw [Real.log_rpow hqp] at hk
    have ht' := (lt_div_iff₀ (Nat.cast_pos.mpr hm)).mp hratio
    change ε*(window c q:ℝ) ≤ |Real.log (K w:ℝ)-(window c q:ℝ)*chi|
    exact le_trans (by nlinarith only [ht',hk] :
      ε*(window c q:ℝ) ≤ Real.log (K w:ℝ)-(window c q:ℝ)*chi) (le_abs_self _)

private theorem clip_bounds (h : ℝ) (Q N m : ℕ) :
    clipped h (cylinders (digitWords N m)) - volume.real (cylinders (fast Q N m)) ≤
      clipped h (cylinders (kept N m Q)) ∧
    clipped h (cylinders (kept N m Q)) ≤ clipped h (cylinders (digitWords N m)) := by
  let A := cylinders (digitWords N m)
  let S := cylinders (kept N m Q)
  let F := cylinders (fast Q N m)
  let I := Set.Ioc (0:ℝ) 1
  have hA : A⊆I := StoppedMaximum.cylinders_sub (Subset.rfl)
  have hS : S⊆A := by
    intro x hx
    obtain ⟨w,hw,hs⟩ := (show ∃ w∈kept N m Q, x∈realWordCell w by simpa [S,cylinders] using hx)
    exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨(mem_filter.mp hw).1,hs⟩⟩
  have hF : F⊆I := StoppedMaximum.cylinders_sub (filter_subset ..)
  have hsplit : A∩Set.Iic h ⊆ (S∩Set.Iic h)∪F := by
    rintro x ⟨hx,hh⟩
    obtain ⟨w,hw,hx⟩ := (show ∃ w∈digitWords N m, x∈realWordCell w by simpa [A,cylinders] using hx)
    by_cases hk : K w≤Q
    · exact Or.inl ⟨Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hw,hk⟩,hx⟩⟩,hh⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hw,lt_of_not_ge hk⟩,hx⟩⟩)
  have hu : volume I ≠ ⊤ := by simp [I]
  have hh := (measureReal_mono (μ:=volume) hsplit (measure_ne_top_of_subset
    (Set.union_subset (Set.inter_subset_left.trans (hS.trans hA)) hF) hu)).trans (measureReal_union_le ..)
  exact ⟨sub_le_iff_le_add.mpr hh, measureReal_mono (μ:=volume) (Set.inter_subset_inter_left _ hS)
    (measure_ne_top_of_subset (Set.inter_subset_left.trans hA) hu)⟩

/-- The fixed-time extreme-value limit with the denominator truncated at
q^α holds for Lebesgue measure and, with its normalization, on the lower half. -/
theorem clipped_kept_limit {c α h γ t : ℝ} (hc : 0<c) (hgap : c*chi<α)
    (hγ : 0≤γ) (hlaw : FixedLaw h γ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun q => (window c q:ℝ)/((N q:ℝ)+1)) atTop (𝓝 t)) :
    Tendsto (fun q => γ*clipped h (cylinders (kept (N q) (window c q) (cutoff α q)))) atTop
      (𝓝 (Real.exp (-t/Real.log 2))) := by
  have hmain := hlaw N (window c) hN t hr
  have hf : Tendsto (fun q => volume.real (cylinders (fast (cutoff α q) (N q) (window c q)))) atTop
      (𝓝 0) := by
    apply (fast_mass hc hgap N).congr (fun q => ?_)
    exact (StoppedMaximum.volume_cylinders (show fast (cutoff α q) (N q) (window c q) ⊆
      digitWords (N q) (window c q) from filter_subset ..)).symm
  have hlo := hmain.sub (hf.const_mul γ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero,sub_zero] using hlo) hmain
  · intro q
    simpa only [mul_sub] using mul_le_mul_of_nonneg_left
      (clip_bounds h (cutoff α q) (N q) (window c q)).1 hγ
  · intro q
    exact mul_le_mul_of_nonneg_left (clip_bounds _ _ _ _).2 hγ

end
end Dedekind.GeneralPrefix
