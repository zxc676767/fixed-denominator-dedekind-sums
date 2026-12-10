import Dedekind.Basic

/-! # Möbius discrepancy for the reduced residue grid -/

open scoped BigOperators
open Finset

namespace Dedekind

/-- Reduced numerators whose rescaled coordinate lies in the right-closed interval. -/
noncomputable def gridInterval (q : ℕ) (l r : ℝ) : Finset ℕ :=
  (units q).filter fun a => l < (a : ℝ)/q ∧ (a : ℝ)/q ≤ r

private noncomputable def gridPrefix (q : ℕ) (x : ℝ) : Finset ℕ :=
  (units q).filter fun a => (a : ℝ)/q ≤ x

theorem units_card_eq_totient (q : ℕ) : (units q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp [units, Nat.coprime_comm]

private theorem mobius_indicator {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (if a.Coprime q then (1 : ℤ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ a then ArithmeticFunction.moebius d else 0 := by
  have hg : a.gcd q ≠ 0 := ne_zero_of_dvd_ne_zero hq (Nat.gcd_dvd_right _ _)
  have he : q.divisors.filter (fun d => d ∣ a) = (a.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, he, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private theorem coprimeIoc_count {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (((Finset.Ioc 0 n).filter (fun a => a.Coprime q)).card : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((n/d : ℕ) : ℝ) := by
  classical
  have hi : (∑ a ∈ Finset.Ioc 0 n, if a.Coprime q then (1 : ℤ) else 0) =
      ∑ d ∈ q.divisors, ArithmeticFunction.moebius d * ((n/d : ℕ) : ℤ) := by
    calc
      _ = ∑ a ∈ Finset.Ioc 0 n, ∑ d ∈ q.divisors,
          if d ∣ a then ArithmeticFunction.moebius d else 0 :=
        Finset.sum_congr rfl fun a _ => mobius_indicator hq a
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div]
        simp [mul_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hi
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using
    congrArg (fun z : ℤ => (z : ℝ)) hi

private theorem prefix_eq {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    gridPrefix q x = (Finset.Ioc 0 ⌊(q : ℝ)*x⌋₊).filter (fun a => a.Coprime q) := by
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqx : 0 ≤ (q : ℝ)*x := mul_nonneg hqp.le hx
  ext a
  simp only [gridPrefix, units, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc,
    Nat.le_floor_iff hqx, div_le_iff₀ hqp]
  rw [mul_comm x (q : ℝ)]
  constructor
  · rintro ⟨⟨ha, hc⟩, hax⟩
    refine ⟨⟨?_, hax⟩, hc⟩
    by_contra! h
    have hz : a = 0 := by omega
    have : q = 1 := by simpa [hz] using hc
    omega
  · rintro ⟨⟨_, hax⟩, hc⟩
    refine ⟨⟨?_, hc⟩, hax⟩
    have ha : (a : ℝ) ≤ q := hax.trans (by simpa using mul_le_mul_of_nonneg_left hx1 hqp.le)
    have han : a ≤ q := Nat.cast_le.mp ha
    exact lt_of_le_of_ne han (by rintro rfl; simp [show a ≠ 1 by omega] at hc)

private theorem prefix_mobius {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((gridPrefix q x).card : ℝ) = ∑ d ∈ q.divisors,
      (ArithmeticFunction.moebius d : ℝ) * (⌊(q : ℝ)*x/d⌋₊ : ℝ) := by
  rw [prefix_eq hq hx hx1, coprimeIoc_count (by omega : q ≠ 0)]
  simp only [Nat.floor_div_natCast]

private theorem prefix_one {q : ℕ} (hq : 2 ≤ q) : gridPrefix q 1 = units q := by
  apply Finset.filter_true_of_mem
  intro a ha
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  exact (div_le_one (by exact_mod_cast (show 0 < q by omega))).mpr (Nat.cast_le.mpr hlt.le)

private theorem main_density {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    ((units q).card : ℝ)*x = ∑ d ∈ q.divisors,
      (ArithmeticFunction.moebius d : ℝ) * ((q : ℝ)*x/d) := by
  have h := prefix_mobius hq (x := 1) (by norm_num) (by norm_num)
  rw [prefix_one hq] at h
  rw [h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hv : d ∣ q := Nat.dvd_of_mem_divisors hd
  rw [mul_one, Nat.floor_div_natCast, Nat.floor_natCast,
    Nat.cast_div hv (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne')]
  ring

private theorem abs_mobius_sum {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)|) =
      (2 : ℝ)^q.primeFactors.card := by
  classical
  have point (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| =
      if Squarefree d then 1 else 0 := by
    split_ifs with hd
    · exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  simp only [point]
  rw [← Finset.sum_filter, Nat.sum_divisors_filter_squarefree hq]
  simp [Nat.factors_eq]

private theorem floor_error {x : ℝ} (hx : 0 ≤ x) : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
  linarith [Nat.lt_floor_add_one x]

private theorem prefix_discrepancy {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |((gridPrefix q x).card : ℝ) - (units q).card*x| ≤ (2 : ℝ)^q.primeFactors.card := by
  rw [prefix_mobius hq hx hx1, main_density hq, ← Finset.sum_sub_distrib,
    ← abs_mobius_sum (by omega : q ≠ 0)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [← mul_sub, abs_mul]
  have hx' : 0 ≤ (q : ℝ)*x/d := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (floor_error hx')
    (abs_nonneg (ArithmeticFunction.moebius d : ℝ))

private theorem interval_prefix {q : ℕ} {l r : ℝ} (hlr : l ≤ r) :
    ((gridInterval q l r).card : ℝ) = (gridPrefix q r).card - (gridPrefix q l).card := by
  have sub : gridPrefix q l ⊆ gridPrefix q r := fun a ha =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans hlr⟩
  have he : gridInterval q l r = gridPrefix q r \ gridPrefix q l := by
    ext a
    simp only [gridInterval, gridPrefix, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hu, hx, hy⟩
      exact ⟨⟨hu, hy⟩, fun h => (not_le.mpr hx) h.2⟩
    · rintro ⟨⟨hu, hy⟩, hn⟩
      exact ⟨hu, lt_of_not_ge (fun hx => hn ⟨hu, hx⟩), hy⟩
  rw [he, Finset.card_sdiff_of_subset sub, Nat.cast_sub (Finset.card_le_card sub)]

/-- Every real interval in the unit grid has discrepancy at most twice the number
of squarefree divisors of the denominator, uniformly in the endpoints. -/
theorem gridInterval_discrepancy {q : ℕ} (hq : 2 ≤ q) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |((gridInterval q l r).card : ℝ) - q.totient*(r-l)| ≤ 2*(2 : ℝ)^q.primeFactors.card := by
  rw [← units_card_eq_totient, interval_prefix hlr]
  have h₁ := prefix_discrepancy hq (hl.trans hlr) hr
  have h₂ := prefix_discrepancy hq hl (hlr.trans hr)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-- The same estimate for a finite collection, with a separate charge per interval.
Pairwise disjointness in the grid is the only condition needed about overlaps. -/
theorem gridUnion_discrepancy {ι : Type*} [DecidableEq ι] (s : Finset ι) {q : ℕ}
    (hq : 2 ≤ q) (l r : ι → ℝ)
    (hI : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ 1)
    (hdis : (s : Set ι).PairwiseDisjoint fun i => gridInterval q (l i) (r i)) :
    |((s.biUnion fun i => gridInterval q (l i) (r i)).card : ℝ) -
      q.totient * (∑ i ∈ s, (r i-l i))| ≤ s.card * (2*(2 : ℝ)^q.primeFactors.card) := by
  rw [Finset.card_biUnion hdis, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ s, 2*(2 : ℝ)^q.primeFactors.card := Finset.sum_le_sum fun i hi =>
      gridInterval_discrepancy hq (hI i hi).1 (hI i hi).2.1 (hI i hi).2.2
    _ = _ := by simp

end Dedekind
