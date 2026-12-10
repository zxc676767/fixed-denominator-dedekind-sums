import Dedekind.PoissonMoments

/-! # Recovering factorial moments of the full digit count from its probabilities -/

open Finset Filter
open scoped Classical Topology

namespace Dedekind.FixedDenominator

noncomputable section

theorem poisson_factorial_sum (s : ℝ) (k : ℕ) :
    HasSum (fun i : ℕ => (i.descFactorial k:ℝ)*poissonMass s i) (s^k) := by
  let f := fun i : ℕ => (i.descFactorial k:ℝ)*poissonMass s i
  have hz : ∑ i ∈ range k, f i=0 := by
    exact sum_eq_zero (fun i hi => by simp [f,Nat.descFactorial_of_lt (mem_range.mp hi)])
  have he : HasSum (fun n : ℕ => s^n/(n.factorial:ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ s
  have he' := he.mul_left (s^k*Real.exp (-s))
  have hf (n : ℕ) : f (n+k) = (s^k*Real.exp (-s))*(s^n/(n.factorial:ℝ)) := by
    have hfac := Nat.factorial_mul_descFactorial (n:=n+k) (k:=k) (by omega)
    rw [Nat.add_sub_cancel] at hfac
    simp only [f,poissonMass,pow_add,← hfac,Nat.cast_mul]
    field_simp
  have hvalue : (s^k*Real.exp (-s))*Real.exp s=s^k := by
    rw [Real.exp_neg]
    field_simp
  change HasSum f _
  apply (hasSum_nat_add_iff' k).mp
  simpa only [hf,hz,sub_zero,hvalue] using he'

private theorem partial_mean (q k T : ℕ) (v : ℕ → ℕ) :
    average q (fun a => if v a<T then ((v a).descFactorial k:ℝ) else 0) =
      ∑ i ∈ range T, (i.descFactorial k:ℝ)*PricingMedian.sampleMass (units q) (fun a => v a=i) := by
  simp_rw [←average_indicator]
  unfold average
  simp_rw [← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm]
  apply congrArg (fun x : ℝ => x/(units q).card)
  apply sum_congr rfl
  intro a _
  simp [mul_ite]

private theorem mean_bounds (q k T : ℕ) (v : ℕ → ℕ) (hT : 0<T) :
    let A := average q (fun a => if v a<T then ((v a).descFactorial k : ℝ) else 0)
    A ≤ average q (fun a => ((v a).descFactorial k : ℝ)) ∧
      average q (fun a => ((v a).descFactorial k : ℝ)) ≤ A+
        (1/(T:ℝ))*average q (fun a => (v a:ℝ)^(k+1)) := by
  dsimp only
  constructor
  · apply Dedekind.average_mono
    intro a _
    split_ifs <;> simp
  · rw [← Dedekind.average_mul,←Dedekind.average_add]
    apply Dedekind.average_mono
    intro a _
    by_cases h : v a<T
    · rw [if_pos h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg h,zero_add,one_div_mul_eq_div]
      have ht : (0:ℝ)<T := by exact_mod_cast hT
      apply (le_div_iff₀ ht).mpr
      have hf : ((v a).descFactorial k:ℝ)≤(v a:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow (v a) k
      rw [pow_succ]
      exact mul_le_mul hf (by exact_mod_cast Nat.le_of_not_gt h) (Nat.cast_nonneg _) (by positivity)

/-- A Poisson atom law and one higher bounded moment determine every
factorial moment of counts on the same finite grids. -/
theorem factorial_moment_of_atoms (Q : ℕ → ℕ) (v : ℕ→ℕ→ℕ) (s : ℝ) (k : ℕ)
    (hc : ∀ i : ℕ, Tendsto (fun n => PricingMedian.sampleMass (units (Q n))
      (fun a => v n a=i)) atTop (𝓝 (poissonMass s i)))
    (hb : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      average (Q n) (fun a => (v n a:ℝ)^(k+1)) ≤ C) :
    Tendsto (fun n => average (Q n) (fun a => ((v n a).descFactorial k:ℝ)))
      atTop (𝓝 (s^k)) := by
  let p := fun T : ℕ => ∑ i ∈ range T, (i.descFactorial k:ℝ)*poissonMass s i
  let b := fun n T : ℕ => average (Q n) (fun a =>
    if v n a<T then ((v n a).descFactorial k:ℝ) else 0)
  have hp : Tendsto p atTop (𝓝 (s^k)) := (poisson_factorial_sum s k).tendsto_sum_nat
  have hh (T : ℕ) : Tendsto (fun n => b n T) atTop (𝓝 (p T)) := by
    dsimp only [b,p]
    simp_rw [partial_mean]
    exact tendsto_finset_sum _ (fun i _ => (hc i).const_mul (i.descFactorial k:ℝ))
  obtain ⟨C,hC⟩ := hb
  have hR : Tendsto (fun T : ℕ => p T+C/(T:ℝ)) atTop (𝓝 (s^k)) := by
    simpa using hp.add (tendsto_natCast_atTop_atTop.const_div_atTop C)
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨T,hT,hP⟩ := ((eventually_ge_atTop 1).and ((tendsto_order.mp hp).1 z hz)).exists
    filter_upwards [(tendsto_order.mp (hh T)).1 z hP] with q hq
    exact hq.trans_le (mean_bounds (Q q) k T (v q) (by omega)).1
  · intro z hz
    obtain ⟨T,hT,hP⟩ := ((eventually_ge_atTop 1).and (hR.eventually_lt_const hz)).exists
    have hT' : 0<T := by omega
    filter_upwards [hC,((hh T).add_const (C/(T:ℝ))).eventually_lt_const hP] with q hq he
    apply lt_of_le_of_lt (mean_bounds (Q q) k T (v q) hT').2
    apply lt_of_le_of_lt _ he
    apply add_le_add_left
    simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_left hq
      (show (0:ℝ)≤1/(T:ℝ) by positivity)

/-- A pointwise Poisson count law and one higher bounded moment transfer
to the actual factorial moment along the very same denominator sequence. -/
theorem factorial_moment_along (Q : ℕ → ℕ) (x : ℝ) (k : ℕ)
    (hc : ∀ i : ℕ, Tendsto (fun n => PricingMedian.sampleMass (units (Q n))
      (fun a => exceed (Q n) a x=i)) atTop (𝓝 (poissonMass (rate x) i)))
    (hb : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      average (Q n) (fun a => (exceed (Q n) a x:ℝ)^(k+1)) ≤ C) :
    Tendsto (fun n => average (Q n) (fun a => ((exceed (Q n) a x).descFactorial k:ℝ)))
      atTop (𝓝 ((rate x)^k)) :=
  factorial_moment_of_atoms Q (fun n a => exceed (Q n) a x) (rate x) k hc hb

/-- One extra uniformly bounded moment at each order is enough for convergence
of the actual untruncated factorial moments in the manuscript. -/
theorem factorial_moments_of_count_of_bounded_moments (hc : CountLaw)
    (hb : ∀ x : ℝ, 0<x → ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ q : ℕ in atTop,
      average q (fun a => (exceed q a x:ℝ)^(k+1)) ≤ C) : FactorialMomentLaw :=
  fun x hx k => factorial_moment_along id x k (hc x hx) (hb x hx k)

end
end Dedekind.FixedDenominator
