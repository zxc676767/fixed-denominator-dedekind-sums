import Dedekind.AllModulusLaws

/-! # Sublogarithmic bounds on every partial quotient at fixed denominator

The threshold is an integer empirical quantile of the maximum partial
quotient. Its definition uses all reduced numerators at the given denominator.
The fixed-scale Fréchet law implies that the quantile grows sublogarithmically.
-/

open Filter Finset Real
open scoped Classical Topology

namespace Dedekind.SublogMaximum

open Dedekind Dedekind.FixedDenominator Dedekind.PricingMedian

noncomputable section

/-- Reduced numerators whose complete Euclidean word has maximum at most `B`. -/
def wholeNumerators (q B : ℕ) : Finset ℕ :=
  (units q).filter fun a => digitMax (digits a q) ≤ B

theorem mem_wholeNumerators {q B a : ℕ} :
    a ∈ wholeNumerators q B ↔ a ∈ units q ∧ ∀ b ∈ digits a q, b ≤ B := by
  simp only [wholeNumerators, mem_filter, SevenEntire.max_le_iff]

private theorem wholeNumerators_mono (q : ℕ) {B B' : ℕ} (h : B ≤ B') :
    wholeNumerators q B ⊆ wholeNumerators q B' := by
  intro a ha
  obtain ⟨hu, hd⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hu, hd.trans h⟩

private def fraction (q : ℕ) : ℝ := 1 / (1 + log (q : ℝ))

private theorem fraction_spec (q : ℕ) :
    ∃ B : ℕ, fraction q * ((units q).card : ℝ) ≤ ((wholeNumerators q B).card : ℝ) := by
  have h : wholeNumerators q q = units q := by
    apply filter_eq_self.mpr
    intro a ha
    exact digitMax_digits_le (mem_range.mp (mem_filter.mp ha).1).le
  have hlog := Real.log_natCast_nonneg q
  have hf : fraction q ≤ 1 := (div_le_one (by linarith : 0 < 1 + log (q : ℝ))).mpr (by linarith)
  refine ⟨q, ?_⟩
  rw [h]
  simpa using mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (units q).card : (0 : ℝ) ≤ _)

private def quantile (q : ℕ) : ℕ := Nat.find (fraction_spec q)

/-- An integer threshold common to all the counting exponents below. -/
def threshold (q : ℕ) : ℕ := max (⌊Real.sqrt (log (q : ℝ))⌋₊ + 1) (quantile q)

theorem threshold_pos (q : ℕ) : 0 < threshold q :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

/-- The empirical quantile guarantees this count at every single denominator. -/
theorem count_lower (q : ℕ) :
    (q.totient : ℝ) / (1 + log (q : ℝ)) ≤ ((wholeNumerators q (threshold q)).card : ℝ) := by
  calc
    _ = fraction q * ((units q).card : ℝ) := by rw [units_card_eq_totient]; unfold fraction; ring
    _ ≤ ((wholeNumerators q (quantile q)).card : ℝ) := Nat.find_spec (fraction_spec q)
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (wholeNumerators_mono q (le_max_right _ _)))

private theorem fraction_tendsto : Tendsto fraction atTop (𝓝 0) := by
  have h : Tendsto (fun q : ℕ => 1 + log (q : ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun q : ℕ => log (q : ℝ)) (fun q => by dsimp; linarith)
      GeneralExceedance.log_tendsto
  exact h.const_div_atTop 1

private theorem quantile_at_scale {t : ℝ} (ht : 0 < t) :
    ∀ᶠ q : ℕ in atTop, (quantile q : ℝ) ≤ t * log (q : ℝ) := by
  let c := exp (-(rate t))
  have hc : 0 < c := exp_pos _
  have hlim := AllModulus.fixed_denominator_limit_laws.2.2.2.1 t ht
  filter_upwards [fraction_tendsto.eventually_lt_const (show (0 : ℝ) < c/2 by positivity),
    hlim.eventually_const_lt (show c/2 < c by linarith), eventually_ge_atTop 1] with q hf hm hq
  have hx : 0 ≤ t * log (q : ℝ) := mul_nonneg ht.le (Real.log_natCast_nonneg q)
  have hu : (0 : ℝ) < (units q).card := by
    rw [units_card_eq_totient]
    exact Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have htest (a : ℕ) :
      (digitMax (digits a q) : ℝ) ≤ t * log q ↔ digitMax (digits a q) ≤ ⌊t * log q⌋₊ :=
    (Nat.le_floor_iff hx).symm
  have hp := hf.le.trans hm.le
  change fraction q ≤ ((Finset.filter _ (units q)).card : ℝ) / ((units q).card : ℝ) at hp
  simp only [htest] at hp
  have hb : fraction q * ((units q).card : ℝ) ≤ ((wholeNumerators q ⌊t * log q⌋₊).card : ℝ) :=
    (le_div_iff₀ hu).mp hp
  exact (Nat.cast_le.mpr (Nat.find_min' (fraction_spec q) hb)).trans (Nat.floor_le hx)

private theorem sqrt_log_tendsto :
    Tendsto (fun q : ℕ => Real.sqrt (log (q : ℝ))) atTop atTop := by
  simpa only [sqrt_eq_rpow] using
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp GeneralExceedance.log_tendsto

theorem threshold_tendsto : Tendsto threshold atTop atTop := by
  have hfloor := tendsto_nat_floor_atTop.comp sqrt_log_tendsto
  apply tendsto_atTop_mono (f := fun q : ℕ => ⌊Real.sqrt (log (q : ℝ))⌋₊) _ hfloor
  exact fun q => (Nat.le_succ _).trans (le_max_left _ _)

private theorem threshold_at_scale {t : ℝ} (ht : 0 < t) :
    ∀ᶠ q : ℕ in atTop, (threshold q : ℝ) ≤ t * log (q : ℝ) := by
  filter_upwards [quantile_at_scale ht, GeneralExceedance.log_tendsto.eventually_ge_atTop (2/t),
    sqrt_log_tendsto.eventually_ge_atTop (2/t)]
    with q hquant hlog hsqrt
  have hs := Real.sqrt_nonneg (log (q : ℝ))
  have hsq := Real.sq_sqrt (Real.log_natCast_nonneg q)
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hsqrt) hs
  have h1 := (div_le_iff₀ ht).mp hlog
  have hsqmul := congrArg (fun x : ℝ => t * x) hsq
  have hfloor := Nat.floor_le hs
  unfold threshold
  rw [Nat.cast_max, max_le_iff, Nat.cast_add_one]
  exact ⟨by dsimp at hsqmul; nlinarith only [hmul, h1, hsqmul, hfloor], hquant⟩

/-- The threshold is little-o of the natural logarithm, along all denominators. -/
theorem threshold_sublog :
    Tendsto (fun q : ℕ => (threshold q : ℝ) / log (q : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [threshold_at_scale (half_pos hε), GeneralExceedance.log_tendsto.eventually_ge_atTop 1]
    with q hq hlog
  have hpos : 0 < log (q : ℝ) := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]
  exact ((div_le_iff₀ hpos).mpr hq).trans_lt (by linarith)

private theorem power_absorbs {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ q : ℕ in atTop, C ≤ (q : ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

private theorem arithmetic_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ)^(1-ε) ≤ (q.totient : ℝ) / (1 + log (q : ℝ)) := by
  let d := ε/3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨C, _, hC⟩ := four_pow_primeFactors_subpower hd
  filter_upwards [power_absorbs hd (C * (1 + 1/d)), eventually_ge_atTop 1] with q hlarge hq
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let P := (q : ℝ)^d
  have hP : 0 ≤ P := rpow_nonneg hp.le _
  have hlog : 1 + log (q : ℝ) ≤ (1 + 1/d) * P := calc
    _ ≤ P + P/d := add_le_add (one_le_rpow hone hd.le) (log_le_rpow_div hp.le hd)
    _ = _ := by ring
  have homega : (2 : ℝ)^q.primeFactors.card ≤ C * P :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) _).trans (hC q (by omega))
  have hprod : (1 + log (q : ℝ)) * (2 : ℝ)^q.primeFactors.card ≤ (q : ℝ)^ε := calc
    _ ≤ ((1 + 1/d) * P) * (C * P) :=
      mul_le_mul hlog homega (by positivity) (mul_nonneg (by positivity) hP)
    _ = (C * (1 + 1/d)) * (P * P) := by ring
    _ ≤ P * (P * P) := mul_le_mul_of_nonneg_right hlarge (mul_nonneg hP hP)
    _ = _ := by
      unfold P
      rw [← rpow_add hp, ← rpow_add hp]
      congr 1
      dsimp [d]
      ring
  have hphi : (q : ℝ) ≤ (2 : ℝ)^q.primeFactors.card * q.totient := by
    exact_mod_cast nat_le_pow_primeFactors_mul_totient q
  have hfactor : (0 : ℝ) < 2^q.primeFactors.card := by positivity
  apply (le_div_iff₀ (by positivity : 0 < 1 + log (q : ℝ))).mpr
  apply le_of_mul_le_mul_right (a := (2 : ℝ)^q.primeFactors.card) _ hfactor
  calc
    _ = (q : ℝ)^(1-ε) * ((1 + log (q : ℝ)) * 2^q.primeFactors.card) := by ring
    _ ≤ (q : ℝ)^(1-ε) * (q : ℝ)^ε := mul_le_mul_of_nonneg_left hprod (rpow_nonneg hp.le _)
    _ = (q : ℝ) := by rw [← rpow_add hp, sub_add_cancel, rpow_one]
    _ ≤ _ := by simpa [mul_comm] using hphi

/-- The same sublogarithmic whole-word bound works for every positive exponent loss. -/
theorem count_power {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop,
      (q : ℝ)^(1-ε) ≤ ((wholeNumerators q (threshold q)).card : ℝ) :=
  (arithmetic_lower hε).mono fun q h => h.trans (count_lower q)

end

end Dedekind.SublogMaximum
