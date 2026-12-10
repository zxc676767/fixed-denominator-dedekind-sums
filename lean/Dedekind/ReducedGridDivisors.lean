import Dedekind.ReducedGridLimit

/-! # Divisor estimates for a sum over rays -/

open Filter Finset
open scoped BigOperators Topology

namespace Dedekind

theorem sum_gcd_le_mul_divisors_card {q : ℕ} (hq : 0 < q) (U : ℕ) :
    ∑ u ∈ Ioc 0 U, u.gcd q ≤ U * q.divisors.card := by
  calc
    _ ≤ ∑ u ∈ Ioc 0 U, ∑ d ∈ q.divisors, if d ∣ u then d else 0 := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hmem : u.gcd q ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq.ne'⟩
      simpa only [if_pos (Nat.gcd_dvd_left u q)] using
        (Finset.single_le_sum (f := fun d => if d ∣ u then d else 0)
          (fun _ _ => Nat.zero_le _) hmem)
    _ = ∑ d ∈ q.divisors, ∑ u ∈ Ioc 0 U, if d ∣ u then d else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ q.divisors, U := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
      exact Nat.div_mul_le_self U d
    _ = _ := by simp [Nat.mul_comm]

/-- A quantitative divisor bound for every positive power. -/
theorem divisors_card_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → (q.divisors.card : ℝ) ≤ C * (q : ℝ)^δ := by
  let T : ℝ := 2^δ
  have hT : 1 < T := Real.one_lt_rpow (by norm_num) hδ
  let K : ℝ := 1 + 1/(T-1)
  have hK : 1 ≤ K := by
    have : 0 < T-1 := by linarith
    dsimp [K]
    exact le_add_of_nonneg_right (by positivity)
  have hKt : 1 ≤ K*(T-1) := by
    dsimp [K]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
    linarith
  have hsmall (e : ℕ) : (e : ℝ)+1 ≤ K*T^e := calc
    _ ≤ K*(1+(e : ℝ)*(T-1)) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg e : (0 : ℝ) ≤ e) (sub_nonneg.mpr hKt)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow (by linarith : -1 ≤ T) e) (by linarith)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 2)
  refine ⟨K^B, pow_pos (by linarith) _, ?_⟩
  intro q hq
  let w (p : ℕ) : ℝ := if p < B then K else 1
  have hw : (∏ p ∈ q.primeFactors, w p) ≤ K^B := by
    have hcard : (q.primeFactors.filter (fun p => p < B)).card ≤ B := by
      simpa only [Finset.card_range] using Finset.card_le_card
        (show q.primeFactors.filter (fun p => p < B) ⊆ Finset.range B from
          fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    unfold w
    rw [← Finset.prod_filter]
    simpa using pow_le_pow_right₀ hK hcard
  have hfactor (p : ℕ) (hp : p ∈ q.primeFactors) :
      (q.factorization p : ℝ)+1 ≤ w p * ((p : ℝ)^(q.factorization p))^δ := by
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg _) δ _]
    by_cases hb : p < B
    · simp only [w, if_pos hb]
      apply (hsmall _).trans
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply pow_le_pow_left₀ (by dsimp [T]; positivity)
      apply Real.rpow_le_rpow (by norm_num) _ hδ.le
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    · simp only [w, if_neg hb, one_mul]
      have he : q.factorization p + 1 ≤ 2^(q.factorization p) := Nat.lt_two_pow_self
      calc
        _ ≤ (2 : ℝ) ^ (q.factorization p) := by exact_mod_cast he
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (hB p (le_of_not_gt hb)) _
  have hpFact : (∏ p ∈ q.primeFactors, (p : ℝ)^q.factorization p) = (q : ℝ) := by
    have hn := Nat.factorization_prod_pow_eq_self hq.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hn
    have hc := congrArg (fun n : ℕ => (n : ℝ)) hn
    simpa using hc
  calc
    (q.divisors.card : ℝ) = ∏ p ∈ q.primeFactors, ((q.factorization p : ℝ)+1) := by
      rw [Nat.card_divisors hq.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ q.primeFactors, w p * ((p : ℝ)^q.factorization p)^δ :=
      Finset.prod_le_prod (fun _ _ => by positivity) hfactor
    _ = (∏ p ∈ q.primeFactors, w p) * (q : ℝ)^δ := by
      rw [Finset.prod_mul_distrib, Real.finset_prod_rpow _ _ (fun _ _ => by positivity), hpFact]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

end Dedekind
