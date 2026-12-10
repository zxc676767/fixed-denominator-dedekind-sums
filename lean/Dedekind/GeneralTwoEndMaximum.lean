import Dedekind.GeneralPrefixGeometry
import Dedekind.GeneralPrefixLevy

/-! # Simultaneous maxima of both actual Euclidean digit windows at all denominators -/

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace Dedekind.GeneralPrefix
open GeneralStopped (cutoff)
open StoppedMaximum (chi cylinders clipped)
open SevenTwoEndMaximum (endsCDF)

noncomputable section

/-- Two arbitrary digit bounds with prescribed limiting ratios to the window.
Both prefixes must be present and have denominator at most q^α. -/
theorem bounded_pair_limit {c α t u : ℝ} (hc : 0<c) (hgap : c*chi<α) (hα : α<1/16)
    (N T : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (fun q => (window c q:ℝ)/((N q:ℝ)+1)) atTop (𝓝 t))
    (hs : Tendsto (fun q => (window c q:ℝ)/((T q:ℝ)+1)) atTop (𝓝 u)) :
    Tendsto (fun q => prefixMass q (cutoff α q) (window c q) (N q) (T q)) atTop
      (𝓝 (Real.exp (-t/Real.log 2)*Real.exp (-u/Real.log 2))) := by
  let Q := cutoff α
  let m := window c
  let X := fun q => cylinders (kept (N q) (m q) (Q q))
  let Y := fun q => cylinders (kept (T q) (m q) (Q q))
  have ha : 0≤α := (mul_pos hc StoppedMaximum.chi_pos).trans hgap |>.le
  have hX (q : ℕ) : X q ∩ Set.Iic (1:ℝ) = X q := Set.inter_eq_left.mpr
    (fun _ h => (StoppedMaximum.cylinders_sub (show kept (N q) (m q) (Q q) ⊆ digitWords (N q) (m q)
      from filter_subset ..) h).2)
  have hx := clipped_kept_limit hc hgap (by norm_num : (0:ℝ)≤1)
    StoppedMaximum.full_fixed_law N hN hr
  have hy := clipped_kept_limit hc hgap (by norm_num : (0:ℝ)≤2)
    StoppedMaximum.half_fixed_law T hT hs
  change Tendsto (fun q => 1*clipped 1 (X q)) atTop _ at hx
  change Tendsto (fun q => 2*clipped (1/2) (Y q)) atTop _ at hy
  simp only [clipped,hX,one_mul] at hx
  obtain ⟨A,η,_,hη,hbound⟩ := GeneralStopped.eventual_ends_error α ha hα
  have hdec : Tendsto (fun q : ℕ => (q:ℝ)^(-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun q => prefixMass q (Q q) (m q) (N q) (T q) -
      volume.real (X q)*(2*clipped (1/2) (Y q))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hdec.const_mul A)
    filter_upwards [hbound,eventually_ge_atTop (1:ℕ)] with q hb hq
    letI : NeZero q := ⟨by omega⟩
    have hqr : (1:ℝ)≤q := by exact_mod_cast hq
    have hQ : 1≤Q q := Nat.le_floor (by simpa using Real.one_le_rpow hqr ha)
    have hh := hb _ _ (selected_sub (Q q) (N q) (m q)) (selected_sub (Q q) (T q) (m q))
    change |_ - _ * (2*volume.real (_ ∩ Set.Iic (1/2:ℝ)))| ≤ _ at hh
    rw [selected_region hQ, selected_region hQ] at hh
    simpa only [Real.norm_eq_abs,prefixMass_eq,clipped,X,Y] using hh
  simpa only [sub_add_cancel,zero_add] using herr.add (hx.mul hy)

private def wide (c : ℝ) (q : ℕ) : ℕ := (window c q+1)^2

private theorem wide_limits {c : ℝ} (hc : 0<c) :
    Tendsto (wide c) atTop atTop ∧
    Tendsto (fun q => (window c q:ℝ)/((wide c q:ℝ)+1)) atTop (𝓝 0) := by
  have hm := window_tendsto hc
  have hd : Tendsto (fun q => (window c q:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun q => (window c q:ℝ)) (fun _ => by linarith)
      (tendsto_natCast_atTop_atTop.comp hm)
  refine ⟨tendsto_atTop_mono (f:=window c) (fun q => by dsimp [wide]; nlinarith) hm,?_⟩
  apply squeeze_zero (fun q => by positivity) _
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hd)
  intro q
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  dsimp [wide]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (window c q)]

/-- For every sequence of integer denominators tending to infinity, the two
maxima of the first and last floor(c log q) digits of the *same* fraction
have independent Fréchet limits. Numerators are uniform among reduced residues. -/
theorem two_end_maximum_cdf (c x y : ℝ) (hc : 0<c) (hc' : c<1/(16*chi))
    (hx : 0<x) (hy : 0<y) :
    Tendsto (fun q : ℕ => endsCDF q ⌊c*Real.log (q:ℝ)⌋₊
      (x*Real.log (q:ℝ)) (y*Real.log (q:ℝ))) atTop
      (𝓝 (Real.exp (-c/(x*Real.log 2))*Real.exp (-c/(y*Real.log 2)))) := by
  have hh := (lt_div_iff₀ (mul_pos (by norm_num) StoppedMaximum.chi_pos)).mp hc'
  obtain ⟨α,hgap,hα⟩ := exists_between (show c*chi<1/16 by linarith only [hh,mul_assoc c 16 chi,mul_comm (16:ℝ) c])
  have hl := bounded_pair_limit hc hgap hα (window x) (window y)
    (window_tendsto hx) (window_tendsto hy) (window_ratio hc hx) (window_ratio hc hy)
  obtain ⟨hB,hsmall⟩ := wide_limits hc
  have hg := bounded_pair_limit hc hgap hα (wide c) (wide c) hB hB hsmall hsmall
  simp only [neg_zero,zero_div,Real.exp_zero,one_mul] at hg
  have hu := (hl.add (tendsto_const_nhds (x:=(1:ℝ)))).sub hg
  rw [add_sub_cancel_right] at hu
  have bounds := fun q : ℕ => finite_window_bounds (q:=q) (Q:=cutoff α q) (m:=window c q) (B:=wide c q)
    (x:=x*Real.log (q:ℝ)) (y:=y*Real.log (q:ℝ))
  let P := fun q => prefixMass q (cutoff α q) (window c q) (window x q) (window y q)
  let G := fun q => prefixMass q (cutoff α q) (window c q) (wide c q) (wide c q)
  let A := fun q => endsCDF q (window c q) (x*Real.log (q:ℝ)) (y*Real.log (q:ℝ))
  have both : ∀ᶠ q : ℕ in atTop, P q≤A q ∧ A q≤P q+1-G q := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    have hn := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast hq)
    exact bounds q (by omega) (mul_nonneg hx.le hn) (mul_nonneg hy.le hn)
  have H := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  simpa only [window,div_mul_eq_div_div,neg_div] using H

end
end Dedekind.GeneralPrefix
