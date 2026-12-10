import Dedekind.ReducedGridRay
import Dedekind.ReducedGridDivisors

/-! # Uniform accumulation of the interval errors on modular rays -/

open Filter Finset
open scoped BigOperators Topology

namespace Dedekind

theorem rayInterval_discrepancy_gcd {q u : ℕ} (hq : 0 < q) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |((rayInterval q u l r).card : ℝ)/(units q).card - (r-l)| ≤
      (2*(4 : ℝ)^q.primeFactors.card / q) * (u.gcd q : ℕ) := by
  let d := u.gcd q
  let m := q/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hq
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right u q)) hd
  have hqm : d*m = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right u q)
  have hmq : m ∣ q := hqm ▸ dvd_mul_left m d
  have hnear : |((rayInterval q u l r).card : ℝ)/(units q).card - (r-l)| ≤
      2 * (4 : ℝ)^m.primeFactors.card / m := by
    by_cases h2 : 2 ≤ m
    · apply (rayInterval_discrepancy hq h2 hl hlr hr).trans
      calc
        _ = 2*((2 : ℝ)^m.primeFactors.card / m.totient) := by ring
        _ ≤ 2*((4 : ℝ)^m.primeFactors.card / m) :=
          mul_le_mul_of_nonneg_left (pow_primeFactors_div_totient_le hm) (by norm_num)
        _ = _ := by ring
    · have he : m = 1 := by omega
      have hden : (0 : ℝ) < (units q).card := by
        rw [units_card_eq_totient]; exact Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
      have hupper : ((rayInterval q u l r).card : ℝ)/(units q).card ≤ 1 := by
        apply (div_le_one hden).mpr
        exact_mod_cast card_le_card (Finset.filter_subset _ (units q))
      have hlower : 0 ≤ ((rayInterval q u l r).card : ℝ)/(units q).card := by positivity
      rw [he]
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one, div_one, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcard : m.primeFactors.card ≤ q.primeFactors.card := Finset.card_le_card <| by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) hmq, hq.ne'⟩
  apply hnear.trans
  calc
    _ ≤ 2*(4 : ℝ)^q.primeFactors.card / m := by gcongr; norm_num
    _ = (2*(4 : ℝ)^q.primeFactors.card / q) * d := by
      have hreal : (d : ℝ)*(m : ℝ) = (q : ℝ) := by exact_mod_cast hqm
      rw [← hreal]
      field_simp [Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hm.ne']

/-- A finite bound for arbitrary intervals chosen separately on each ray. -/
theorem rayInterval_sum_error_le {q : ℕ} (hq : 0 < q) (U : ℕ) (l r : ℕ → ℝ)
    (hI : ∀ u ∈ Ioc 0 U, 0 ≤ l u ∧ l u ≤ r u ∧ r u ≤ 1) :
    (∑ u ∈ Ioc 0 U,
      |((rayInterval q u (l u) (r u)).card : ℝ)/(units q).card - (r u-l u)|) ≤
      (2*(4 : ℝ)^q.primeFactors.card/q) * ((U : ℝ)*q.divisors.card) := by
  calc
    _ ≤ ∑ u ∈ Ioc 0 U, (2*(4 : ℝ)^q.primeFactors.card/q)*(u.gcd q : ℕ) := by
      refine Finset.sum_le_sum fun u hu => ?_
      obtain ⟨hl, hlr, hr⟩ := hI u hu
      exact rayInterval_discrepancy_gcd hq hl hlr hr
    _ = _ * (∑ u ∈ Ioc 0 U, ((u.gcd q : ℕ) : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Nat.cast_sum, ← Nat.cast_mul]
      exact_mod_cast sum_gcd_le_mul_divisors_card hq U

/-- The cumulative error is at most C(δ) U q^(-1+δ), uniformly in endpoints. -/
theorem rayInterval_sum_error_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q U : ℕ) (_ : 0 < q) (l r : ℕ → ℝ),
      (∀ u ∈ Ioc 0 U, 0 ≤ l u ∧ l u ≤ r u ∧ r u ≤ 1) →
      (∑ u ∈ Ioc 0 U,
        |((rayInterval q u (l u) (r u)).card : ℝ)/(units q).card - (r u-l u)|) ≤
        C*(U : ℝ)*(q : ℝ)^(δ-1) := by
  obtain ⟨A, hA, hAq⟩ := four_pow_primeFactors_subpower (half_pos hδ)
  obtain ⟨B, hB, hBq⟩ := divisors_card_subpower (half_pos hδ)
  refine ⟨2*A*B, by positivity, ?_⟩
  intro q U hq l r hI
  have hp := Nat.cast_pos (α := ℝ).mpr hq
  have he : (q : ℝ)^(δ/2)*(q : ℝ)^(δ/2)/q = (q : ℝ)^(δ-1) := by
    rw [← Real.rpow_add hp, show δ/2+δ/2=δ by ring, Real.rpow_sub hp, Real.rpow_one]
  apply (rayInterval_sum_error_le hq U l r hI).trans
  calc
    _ ≤ (2*(A*(q : ℝ)^(δ/2))/q)*((U : ℝ)*(B*(q : ℝ)^(δ/2))) := by
      gcongr
      · exact hAq q hq
      · exact hBq q hq
    _ = (2*A*B)*(U : ℝ)*((q : ℝ)^(δ/2)*(q : ℝ)^(δ/2)/q) := by ring
    _ = _ := by rw [he]

end Dedekind
