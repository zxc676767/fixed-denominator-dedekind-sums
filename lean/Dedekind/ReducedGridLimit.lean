import Dedekind.ReducedGrid
import Dedekind.Digits

/-! # Transfer from intervals to uniformly sampled reduced numerators -/

open Filter Finset
open scoped BigOperators Topology

namespace Dedekind

/-- A per-prime lower bound in Euler's product for the totient. -/
theorem nat_le_pow_primeFactors_mul_totient (q : ℕ) :
    q ≤ 2^q.primeFactors.card * q.totient := by
  have hp : 0 < ∏ p ∈ q.primeFactors, (p-1) := by
    apply Finset.prod_pos
    intro p h
    have h2 := (Nat.prime_of_mem_primeFactors h).two_le
    omega
  have hprod : (∏ p ∈ q.primeFactors, p) ≤
      2^q.primeFactors.card * ∏ p ∈ q.primeFactors, (p-1) := calc
    _ ≤ ∏ p ∈ q.primeFactors, 2*(p-1) := by
      apply Finset.prod_le_prod'
      intro p h
      have h2 := (Nat.prime_of_mem_primeFactors h).two_le
      omega
    _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hh := Nat.mul_le_mul_left q.totient hprod
  rw [Nat.totient_mul_prod_primeFactors] at hh
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
    using hh) hp

/-- Any prescribed positive power of the denominator absorbs a fixed factor
of four per distinct prime. The finitely many small primes determine the constant. -/
theorem four_pow_primeFactors_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      (4 : ℝ)^q.primeFactors.card ≤ C * (q : ℝ)^δ := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 4)
  refine ⟨(4 : ℝ)^B, by positivity, ?_⟩
  intro q hq
  let w (p : ℕ) : ℝ := if p < B then 4 else 1
  have hw : (∏ p ∈ q.primeFactors, w p) ≤ 4^B := by
    have hcard : (q.primeFactors.filter (fun p => p < B)).card ≤ B := by
      simpa only [Finset.card_range] using Finset.card_le_card
        (show q.primeFactors.filter (fun p => p < B) ⊆ Finset.range B from
          fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    unfold w
    rw [← Finset.prod_filter]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hcard
  have hfactor (p : ℕ) (hp : p ∈ q.primeFactors) : (4 : ℝ) ≤ w p * (p : ℝ)^δ := by
    by_cases h : p < B
    · have h1 := Real.one_le_rpow (show (1 : ℝ) ≤ p by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le) hδ.le
      simp only [w, if_pos h]
      linarith
    · simpa [w, h] using hB p (le_of_not_gt h)
  have hrad : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  calc
    (4 : ℝ)^q.primeFactors.card = ∏ _p ∈ q.primeFactors, (4 : ℝ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, w p * (p : ℝ)^δ :=
      Finset.prod_le_prod (fun _ _ => by norm_num) hfactor
    _ = (∏ p ∈ q.primeFactors, w p) * (∏ p ∈ q.primeFactors, (p : ℝ))^δ := by
      rw [Finset.prod_mul_distrib, Real.finset_prod_rpow _ _ (fun _ _ => by positivity)]
    _ ≤ 4^B * (q : ℝ)^δ := mul_le_mul hw
      (Real.rpow_le_rpow (by positivity) hrad hδ.le) (by positivity) (by positivity)

theorem pow_primeFactors_div_totient_le {q : ℕ} (hq : 0 < q) :
    (2 : ℝ)^q.primeFactors.card / q.totient ≤ (4 : ℝ)^q.primeFactors.card / q := by
  have ht : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  apply (div_le_div_iff₀ ht (Nat.cast_pos.mpr hq)).mpr
  have hh : (q : ℝ) ≤ (2 : ℝ)^q.primeFactors.card * q.totient := by
    exact_mod_cast nat_le_pow_primeFactors_mul_totient q
  calc
    _ ≤ (2 : ℝ)^q.primeFactors.card * ((2 : ℝ)^q.primeFactors.card*q.totient) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- The empirical mass of a disjoint union uses the actual finite set of units. -/
noncomputable def gridUnionMass {ι : Type*} [DecidableEq ι] (q : ℕ) (s : Finset ι)
    (l r : ι → ℝ) : ℝ :=
  ((s.biUnion fun i => gridInterval q (l i) (r i)).card : ℝ) / (units q).card

theorem gridUnionMass_error {ι : Type*} [DecidableEq ι] (s : Finset ι) {q : ℕ}
    (hq : 2 ≤ q) (l r : ι → ℝ) (hI : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ 1)
    (hdis : (s : Set ι).PairwiseDisjoint fun i => gridInterval q (l i) (r i)) :
    |gridUnionMass q s l r - ∑ i ∈ s, (r i-l i)| ≤
      (2 * s.card : ℝ) * ((4 : ℝ)^q.primeFactors.card / q) := by
  have h := gridUnion_discrepancy s hq l r hI hdis
  have hq0 : 0 < q := by omega
  have ht : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  unfold gridUnionMass
  rw [units_card_eq_totient, div_sub' ht.ne', abs_div, abs_of_pos ht]
  calc
    _ ≤ ((s.card : ℝ)*(2*(2 : ℝ)^q.primeFactors.card))/q.totient :=
      div_le_div_of_nonneg_right (by simpa [mul_comm] using h) ht.le
    _ = (2 * s.card : ℝ) * ((2 : ℝ)^q.primeFactors.card/q.totient) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_primeFactors_div_totient_le hq0) (by positivity)

/-- The endpoints and the collection may change with every denominator. -/
theorem gridUnionMass_error_tendsto {ι : Type*} [DecidableEq ι]
    (s : ℕ → Finset ι) (l r : ℕ → ι → ℝ) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hcard : ∀ᶠ q in atTop, ((s q).card : ℝ) ≤ C * (q : ℝ)^(1-ε))
    (hI : ∀ᶠ q in atTop, ∀ i ∈ s q, 0 ≤ l q i ∧ l q i ≤ r q i ∧ r q i ≤ 1)
    (hdis : ∀ᶠ q in atTop, ((s q : Finset ι) : Set ι).PairwiseDisjoint
      fun i => gridInterval q (l q i) (r q i)) :
    Tendsto (fun q => gridUnionMass q (s q) (l q) (r q) -
      ∑ i ∈ s q, (r q i-l q i)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKq⟩ := four_pow_primeFactors_subpower (half_pos hε)
  have hdec : Tendsto (fun q : ℕ => (q : ℝ)^(-(ε/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hcap : Tendsto (fun q : ℕ => (2*C*K)*(q : ℝ)^(-(ε/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec.const_mul (2*C*K)
  apply squeeze_zero_norm' _ hcap
  filter_upwards [hcard, hI, hdis, eventually_ge_atTop 2] with q hc hi hd hq
  have hp : 0 < q := by omega
  have hp' : (0 : ℝ) < q := Nat.cast_pos.mpr hp
  have he : (q : ℝ)^(1-ε) * (q : ℝ)^(ε/2) = q * (q : ℝ)^(-(ε/2)) := by
    rw [← Real.rpow_add hp', show 1-ε+ε/2 = 1+(-(ε/2)) by ring, Real.rpow_add hp',
      Real.rpow_one]
  rw [Real.norm_eq_abs]
  apply (gridUnionMass_error (s q) hq (l q) (r q) hi hd).trans
  calc
    _ ≤ (2 * (C*(q : ℝ)^(1-ε))) * (K*(q : ℝ)^(ε/2)/q) := by
      gcongr
      exact hKq q hp
    _ = (2*C*K)*((q : ℝ)^(1-ε)*(q : ℝ)^(ε/2))/q := by ring
    _ = _ := by rw [he]; field_simp

end Dedekind
