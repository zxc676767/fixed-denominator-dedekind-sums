import Mathlib

/-! # Logarithmic window and truncation scales for fixed-denominator prefixes -/

open Filter Topology
namespace Dedekind

/-- The logarithmic prefix and digit cutoff have limiting ratio `c/x`.
At the same time a denominator truncation with exponent strictly below one half
leaves a vanishing mass of omitted cylinders. -/
theorem prefix_scale (c x : ℝ) (hc : 0<c) (hsmall : 4*c*Real.log 3<1) (hx : 0<x) :
    let m (q : ℕ) := ⌊c*Real.log (q:ℝ)⌋₊
    let N (q : ℕ) := ⌊x*Real.log (q:ℝ)⌋₊
    let α : ℝ := 1/4+c*Real.log 3
    0≤α ∧ α<1/2 ∧ Tendsto N atTop atTop ∧
      Tendsto (fun q => (m q:ℝ)/((N q:ℝ)+1)) atTop (𝓝 (c/x)) ∧
      Tendsto (fun q => (3:ℝ)^(m q)/Real.sqrt ((q:ℝ)^α)) atTop (𝓝 0) := by
  let m (q : ℕ) := ⌊c*Real.log (q:ℝ)⌋₊
  let N (q : ℕ) := ⌊x*Real.log (q:ℝ)⌋₊
  let α : ℝ := 1/4+c*Real.log 3
  change 0≤α ∧ α<1/2 ∧ Tendsto N atTop atTop ∧
    Tendsto (fun q => (m q:ℝ)/((N q:ℝ)+1)) atTop (𝓝 (c/x)) ∧
    Tendsto (fun q => (3:ℝ)^(m q)/Real.sqrt ((q:ℝ)^α)) atTop (𝓝 0)
  have h3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hα : 0≤α := by dsimp [α]; positivity
  have hα' : α<1/2 := by dsimp [α]; linarith
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (hlog.const_mul_atTop hx)
  refine ⟨hα,hα',hN,?_,?_⟩
  · have hm : Tendsto (fun q : ℕ => (m q:ℝ)/Real.log (q:ℝ)) atTop (𝓝 c) :=
      (tendsto_nat_floor_mul_div_atTop hc.le).comp hlog
    have hn : Tendsto (fun q : ℕ => (N q:ℝ)/Real.log (q:ℝ)) atTop (𝓝 x) :=
      (tendsto_nat_floor_mul_div_atTop hx.le).comp hlog
    have hd : Tendsto (fun q : ℕ => ((N q:ℝ)+1)/Real.log (q:ℝ)) atTop (𝓝 x) := by
      simpa only [add_div,add_zero] using hn.add (hlog.const_div_atTop (1:ℝ))
    apply (hm.div hd hx.ne').congr'
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq' : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
    change (m q:ℝ)/Real.log (q:ℝ)/(((N q:ℝ)+1)/Real.log (q:ℝ))=(m q:ℝ)/((N q:ℝ)+1)
    field_simp [(Real.log_pos hq').ne']
  · have he : 0<α/2-c*Real.log 3 := by dsimp [α]; linarith
    have hdec : Tendsto (fun q : ℕ => (q:ℝ)^(-(α/2-c*Real.log 3))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
    apply squeeze_zero' _ _ hdec
    · exact Eventually.of_forall fun q => by positivity
    · filter_upwards [eventually_ge_atTop 2] with q hq
      have hq' : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
      have hq0 : (0:ℝ)<q := zero_lt_one.trans hq'
      have hf : (m q:ℝ)≤c*Real.log (q:ℝ) := Nat.floor_le (mul_nonneg hc.le (Real.log_pos hq').le)
      have hpow : (3:ℝ)^(m q)≤(q:ℝ)^(c*Real.log 3) := by
        calc
          _ = (3:ℝ)^(m q:ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (3:ℝ)^(c*Real.log (q:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hf
          _ = _ := by
            rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3), Real.rpow_def_of_pos hq0]
            congr 1
            ring
      calc
        _ ≤ (q:ℝ)^(c*Real.log 3)/Real.sqrt ((q:ℝ)^α) :=
          div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)
        _ = _ := by
          rw [Real.sqrt_eq_rpow,← Real.rpow_mul hq0.le,← Real.rpow_sub hq0]
          congr 1
          ring

end Dedekind
