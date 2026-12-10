import Dedekind.FixedDenominatorLaws

/-!
# Poisson probabilities from factorial moments

Alternating finite inclusion–exclusion sums give both sides of the
probability of exactly k exceedances. The proof requires neither a moment
generating function for the finite samples nor a bound uniform in the order.
-/

open Filter Finset
open scoped Topology BigOperators Classical

namespace Dedekind.FixedDenominator

noncomputable section

private def coeff (k j : ℕ) : ℝ := (-1:ℝ)^j/((k.factorial:ℝ)*j.factorial)

private def truncation (n k r : ℕ) : ℝ :=
  (n.choose k : ℝ) * ∑ j ∈ range (r+1), (-1:ℝ)^j*((n-k).choose j : ℝ)

private theorem alt_prefix (n r : ℕ) :
    (∑ j ∈ range (r+1), (-1:ℝ)^j*((n+1).choose j : ℝ)) =
      (-1:ℝ)^r*(n.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private theorem truncation_at (n r : ℕ) : truncation n n r = 1 := by
  unfold truncation
  rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    simp
  · simp

theorem bonferroni_exact_count (n k r : ℕ) :
    truncation n k (2*r+1) ≤ (if n = k then 1 else 0) ∧
    (if n = k then 1 else 0) ≤ truncation n k (2*r) := by
  rcases lt_trichotomy n k with h | rfl | h
  · simp [truncation, Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [truncation_at]
  · have he : n-k = (n-k-1)+1 := by omega
    unfold truncation
    rw [he, alt_prefix, alt_prefix, if_neg h.ne', pow_succ (-1:ℝ) (2*r),
      pow_mul (-1:ℝ) 2 r]
    norm_num
    constructor <;> positivity

private theorem kernel_term (n k j : ℕ) :
    (n.choose k : ℝ) * ((-1:ℝ)^j * ((n-k).choose j : ℝ)) =
    coeff k j * (n.descFactorial (k+j) : ℝ) := by
  have hn := Nat.descFactorial_mul_descFactorial (n := n) (k := k) (m := k+j) (by omega)
  rw [show k+j-k=j by omega, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose n k] at hn
  have hc := congrArg (fun m : ℕ => (m:ℝ)) hn
  push_cast at hc
  unfold coeff
  rw [← hc]
  field_simp

private theorem mean_truncation (q : ℕ) (v : ℕ → ℕ) (k r : ℕ) :
    average q (fun a => truncation (v a) k r) =
      ∑ j ∈ range (r+1), coeff k j * average q (fun a => ((v a).descFactorial (k+j):ℝ)) := by
  have he (n : ℕ) : truncation n k r =
      ∑ j ∈ range (r+1), coeff k j * (n.descFactorial (k+j):ℝ) := by
    rw [truncation, mul_sum]
    exact sum_congr rfl (fun j _ => kernel_term n k j)
  unfold average
  simp_rw [he]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  ring

private theorem average_mono (q : ℕ) {f g : ℕ → ℝ} (h : ∀ a, f a ≤ g a) :
    average q f ≤ average q g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem average_indicator (q k : ℕ) (v : ℕ → ℕ) :
    average q (fun a => if v a = k then 1 else 0) = PricingMedian.sampleMass (units q)
      (fun a => v a = k) := by
  unfold average PricingMedian.sampleMass
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ)/(units q).card)
  ext a
  simp

private theorem limit_polynomial (mean : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ => coeff k j * mean^(k+j)) (poissonMass mean k) := by
  have he : HasSum (fun j : ℕ => (-mean)^j/(j.factorial:ℝ)) (Real.exp (-mean)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (-mean)
  have hs := he.mul_left (mean^k/(k.factorial:ℝ))
  have hterm (j : ℕ) : mean^k/(k.factorial:ℝ) * ((-mean)^j/(j.factorial:ℝ)) =
      coeff k j * mean^(k+j) := by
    rw [show -mean = (-1)*mean by ring, mul_pow, pow_add]
    unfold coeff
    ring
  have hval : mean^k/(k.factorial:ℝ) * Real.exp (-mean) = poissonMass mean k := by
    unfold poissonMass
    ring
  rwa [← hval, ← funext hterm]

/-- All falling factorial moments of the actual samples determine every
single-count probability, at each positive threshold separately. -/
theorem count_of_factorial_moments (h : FactorialMomentLaw) : CountLaw := by
  intro x hx k
  let mean := rate x
  let v := fun q a => exceed q a x
  let poly := fun r : ℕ => ∑ j ∈ range (r+1), coeff k j * mean^(k+j)
  have hpoly (r : ℕ) : Tendsto (fun q => average q (fun a => truncation (v q a) k r))
      atTop (𝓝 (poly r)) := by
    simp_rw [mean_truncation]
    exact tendsto_finset_sum _ (fun j _ => (h x hx (k+j)).const_mul (coeff k j))
  have hs := (limit_polynomial mean k).tendsto_sum_nat
  have hindex (e : ℕ) : Tendsto (fun r : ℕ => 2*r+e+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have hlim (e : ℕ) : Tendsto (fun r : ℕ => poly (2*r+e)) atTop (𝓝 (poissonMass mean k)) :=
    hs.comp (hindex e)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨r,hr⟩ := ((tendsto_order.mp (hlim 1)).1 l hl).exists
    filter_upwards [(tendsto_order.mp (hpoly (2*r+1))).1 l hr] with q hq
    apply hq.trans_le
    change _ ≤ PricingMedian.sampleMass (units q) (fun a => v q a = k)
    rw [← average_indicator]
    exact average_mono _ (fun a => (bonferroni_exact_count (v q a) k r).1)
  · intro l hl
    obtain ⟨r,hr⟩ := ((tendsto_order.mp (hlim 0)).2 l hl).exists
    simp only [Nat.add_zero] at hr
    filter_upwards [(tendsto_order.mp (hpoly (2*r))).2 l hr] with q hq
    apply lt_of_le_of_lt _ hq
    change PricingMedian.sampleMass (units q) (fun a => v q a = k) ≤ _
    rw [← average_indicator]
    exact average_mono _ (fun a => (bonferroni_exact_count (v q a) k r).2)

/-- The same arithmetic moments also imply the full maximum-digit law. -/
theorem maximum_of_factorial_moments (h : FactorialMomentLaw) : MaximumLaw :=
  maximum_of_count (count_of_factorial_moments h)

end
end Dedekind.FixedDenominator
