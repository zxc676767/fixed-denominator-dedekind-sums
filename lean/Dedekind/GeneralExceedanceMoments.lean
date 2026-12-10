import Dedekind.GeneralExceedanceTail
import Dedekind.SevenCountMoments

/-! # Uniform integrability of complete-word exceedance counts at every denominator -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.GeneralExceedance
open FixedDenominator PricingMedian
noncomputable section

private theorem sample_le_one {q : ℕ} (hq : 2≤q) (P : ℕ→Prop) :
    sampleMass (units q) P≤1 := by
  unfold sampleMass
  apply (div_le_one (Nat.cast_pos.mpr (units_nonempty hq).card_pos)).mpr
  exact_mod_cast card_le_card (filter_subset P (units q))

/-- One exponential tail estimate holds simultaneously at every count level. -/
theorem eventual_log_tail {x : ℝ} (hx : 0<x) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ q : ℕ in atTop, ∀ j : ℕ,
      sampleMass (units q) (fun a => 2*j+2≤exceed q a x)≤C/(2:ℝ)^j := by
  let L : ℝ := 2/Real.log 2+1
  let A : ℝ := 108*Real.exp (2*L/x)
  have hL : 0≤L := by dsimp [L]; positivity
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨32*(1+A),by positivity,?_⟩
  filter_upwards [eventual_depth,eventual_cross_scale hx,log_tendsto.eventually_ge_atTop 1]
    with q hqfull hscale hlog
  obtain ⟨hq,hs,hl,hQ,h2Q,_⟩ := hqfull
  let B := ⌊x*Real.log (q:ℝ)⌋₊
  have hB : x*Real.log (q:ℝ) < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have hsize : q<(depth q+1)^2*(B+1)^9 :=
    (depth_cross hs).trans_le (Nat.mul_le_mul_left _ hscale)
  let u : ℝ := 2/((B:ℝ)+1)
  have hu : 0≤u := by dsimp [u]; positivity
  have hc : (clock q:ℝ)*u≤2*L/x := by
    dsimp [u]
    rw [mul_div_assoc']
    apply (div_le_div_iff₀ (by positivity) hx).mpr
    have h1 := mul_le_mul_of_nonneg_right (clock_bound (q:=q) (by omega) hlog) hx.le
    change (clock q:ℝ)*x≤L*Real.log q*x at h1
    have h2 := mul_le_mul_of_nonneg_left hB.le hL
    nlinarith only [h1,h2]
  have hp : (1+u)^(clock q)≤Real.exp (2*L/x) := calc
    _ ≤ (Real.exp u)^(clock q) := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp u]) _
    _ = Real.exp ((clock q:ℝ)*u) := (Real.exp_nat_mul u _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hc
  have ht (k : ℕ) :
      sampleMass (units q) (fun a => 2*k+12≤exceed q a x)*(2:ℝ)^k ≤ A :=
    (tail_bound hq hs hl hQ h2Q hsize k).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  intro j
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hj : 5≤j
  · have hh := ht (j-5)
    rw [show 2*(j-5)+12=2*j+2 by omega] at hh
    have he : (2:ℝ)^j=(2:ℝ)^(j-5)*32 := calc
      _ = (2:ℝ)^((j-5)+5) := congrArg (fun n : ℕ => (2:ℝ)^n) (by omega)
      _ = _ := by rw [pow_add]; norm_num
    rw [he,←mul_assoc]
    linarith
  · have hmass := sample_le_one (q:=q) (by omega) (fun a => 2*j+2≤exceed q a x)
    have he : (2:ℝ)^j≤32 := by
      calc
        _ ≤ (2:ℝ)^5 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = _ := by norm_num
    calc
      _ ≤ 1*(2:ℝ)^j := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ ≤ _ := by linarith

/-- The complete empirical counts have bounded moments of every fixed order,
uniformly over the denominator, including composite denominators. -/
theorem bounded_moments {x : ℝ} (hx : 0<x) (h : ℕ) :
    ∃ C : ℝ, ∀ q : ℕ, 2≤q → average q (fun a => (exceed q a x:ℝ)^h)≤C := by
  obtain ⟨C,hC,ht⟩ := eventual_log_tail hx
  let M := 1+C*∑' j,SevenCountTail.major h j
  have he : ∀ᶠ q : ℕ in atTop, average q (fun a => (exceed q a x:ℝ)^h)≤M := by
    filter_upwards [ht,eventually_ge_atTop 2] with q hq hq'
    exact SevenCountTail.mean_le (units_nonempty hq') _ h hC hq
  obtain ⟨q₀,h₀⟩ := eventually_atTop.mp he
  let H := ∑ q∈range q₀, |average q (fun a => (exceed q a x:ℝ)^h)|
  refine ⟨max M H,fun q _ => ?_⟩
  by_cases hq : q₀≤q
  · exact (h₀ q hq).trans (le_max_left ..)
  · apply (le_max_right M H).trans'
    apply (le_abs_self _).trans
    exact single_le_sum (f:=fun n : ℕ => |average n (fun a => (exceed n a x:ℝ)^h)|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (lt_of_not_ge hq))

/-- The fixed-denominator count law, when available, transfers to every
factorial moment without any separate arithmetic moment assumption. -/
theorem factorial_moments_of_count (hc : CountLaw) : FactorialMomentLaw := by
  apply factorial_moments_of_count_of_bounded_moments hc
  intro x hx k
  obtain ⟨C,hC⟩ := bounded_moments hx (k+1)
  exact ⟨C,(eventually_ge_atTop 2).mono hC⟩

/-- Every fixed power is uniformly integrable on the actual reduced grids. -/
theorem uniform_integrability {x : ℝ} (hx : 0<x) (h : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ R : ℕ, ∀ q : ℕ, 2≤q →
      average q (fun a => if R≤exceed q a x then (exceed q a x:ℝ)^h else 0)<ε := by
  obtain ⟨C,hC⟩ := bounded_moments hx (h+1)
  obtain ⟨R,hR⟩ := exists_nat_gt (max 0 (C/ε))
  have hpos : 0<(R:ℝ) := (le_max_left _ _).trans_lt hR
  have hRC : C<ε*R := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR) |>.trans_eq (mul_comm _ _)
  refine ⟨R,fun q hq => ?_⟩
  calc
    _ ≤ average q (fun a => (1/(R:ℝ))*(exceed q a x:ℝ)^(h+1)) := by
      apply average_mono
      intro a _
      split_ifs with ha
      · rw [one_div_mul_eq_div,le_div_iff₀ hpos,pow_succ]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by positivity)
      · positivity
    _ = (1/(R:ℝ))*average q (fun a => (exceed q a x:ℝ)^(h+1)) := average_mul ..
    _ ≤ (1/(R:ℝ))*C := mul_le_mul_of_nonneg_left (hC q hq) (by positivity)
    _ < ε := by rwa [one_div_mul_eq_div,div_lt_iff₀ hpos]

end
end Dedekind.GeneralExceedance
