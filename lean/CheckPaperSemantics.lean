import Dedekind.SublogMaximum

/-!
# Independent statement checks for the fixed-denominator paper

The formulas below use positive reduced numerators, a fractional part, a
rational evaluator for finite continued fractions, and one-based positions.
This file can be run with `lake env lean CheckPaperSemantics.lean`.
-/

open Filter Real
open scoped Topology Classical

namespace Dedekind.PaperSemantics

noncomputable section

def reduced (q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).filter fun a => Nat.gcd a q = 1

theorem reduced_eq {q : ℕ} (hq : 2 ≤ q) : reduced q = units q := by
  ext a
  by_cases h : a = 0
  · subst a
    simp [reduced, units, Nat.Coprime, show q ≠ 1 by omega]
  · simp [reduced, units, Nat.Coprime, show 1 ≤ a by omega]

theorem one_mem_reduced {q : ℕ} (hq : 2 ≤ q) : 1 ∈ reduced q := by
  simp [reduced, show 1 < q by omega]

def probability (q : ℕ) (p : ℕ → Prop) : ℝ :=
  (((reduced q).filter p).card : ℝ) / q.totient

theorem probability_eq {q : ℕ} (hq : 2 ≤ q) (p : ℕ → Prop) :
    probability q p = PricingMedian.sampleMass (units q) p := by
  simp [probability, PricingMedian.sampleMass, reduced_eq hq, units_card_eq_totient]

def fractionalSum (a q : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 q, ((j : ℝ) / q - 1 / 2) *
    (Int.fract (((a * j : ℕ) : ℝ) / q) - 1 / 2)

theorem fractionalSum_eq (a q : ℕ) : fractionalSum a q = sawSum a q := by
  simp only [fractionalSum, sawSum, Int.fract_div_natCast_eq_div_natCast_mod]

/-- Evaluate [0; b₁, …, bᵣ] by nested reciprocals in the rationals. -/
def cfValue : List ℕ → ℚ
  | [] => 0
  | b :: rest => 1 / ((b : ℚ) + cfValue rest)

theorem cfValue_digits (a q : ℕ) (hq : 0 < q) : cfValue (digits a q) = (a : ℚ) / q := by
  induction a using Nat.strong_induction_on generalizing q with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha, cfValue]
    · have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
      have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [digits_step ha, cfValue, ih _ (Nat.mod_lt q (Nat.pos_of_ne_zero ha)) a
        (Nat.pos_of_ne_zero ha)]
      have he : ((q / a : ℕ) : ℚ) + ((q % a : ℕ) : ℚ) / a = (q : ℚ) / a := by
        apply (eq_div_iff ha').2
        rw [add_mul, div_mul_cancel₀ _ ha']
        exact_mod_cast (show (q / a) * a + q % a = q by
          simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div q a)
      rw [he]
      field_simp

def above (w : List ℕ) (y : ℝ) : ℕ :=
  (w.filter (fun b => decide (y < (b : ℝ)))).length

theorem above_eq (w : List ℕ) {y : ℝ} (hy : 0 ≤ y) :
    above w y = digitCount w (⌊y⌋₊ + 1) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have he : ⌊y⌋₊ + 1 ≤ b ↔ y < (b : ℝ) := Nat.floor_lt hy
    by_cases hb : y < (b : ℝ)
    · simp [above, digitCount, hb, he.mpr hb, Nat.add_comm, ← ih]
    · simp [above, digitCount, hb, mt he.mp hb, ← ih]

theorem max_le_iff (w : List ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (digitMax w : ℝ) ≤ y ↔ ∀ b ∈ w, (b : ℝ) ≤ y := by
  induction w with
  | nil => simp [digitMax, hy]
  | cons b w ih => simp [digitMax, Nat.cast_max, ih]

def markedPositions (w : List ℕ) (L : ℝ) (odd : Bool) (u : ℝ) (v : Option ℝ) : ℕ :=
  ((w.zipIdx 1).filter (fun entry =>
    decide (((entry.2 % 2 == 1) = odd) ∧ u < (entry.1 : ℝ) / L ∧
      (match v with | none => True | some t => (entry.1 : ℝ) / L ≤ t)))).length

theorem markedPositions_eq (a q : ℕ) (b : FixedDenominator.Bin) :
    markedPositions (digits a q) (log q) b.odd b.lower b.upper =
      FixedDenominator.markedCount q a b := by
  unfold markedPositions FixedDenominator.markedCount
  rw [show (1 : ℕ) = 0 + 1 from rfl, List.zipIdx_succ, List.filter_map, List.length_map]
  congr 2
  funext ⟨digit, i⟩
  have hi : ((i + 1) % 2 == 1) = (i % 2 == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  rcases b with ⟨odd, u, _ | v⟩ <;>
    simp [FixedDenominator.Bin.InAmplitude, hi]

theorem above_exceed {q : ℕ} (hq : 2 ≤ q) (a : ℕ) {x : ℝ} (hx : 0 < x) :
    above (digits a q) (x * log q) = FixedDenominator.exceed q a x :=
  above_eq _ (mul_nonneg hx.le (log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))))

def interval (u : ℝ) (v : Option ℝ) (y : ℝ) : Prop :=
  u < y ∧ (match v with | none => True | some t => y ≤ t)

private theorem amplitude_eq (b : FixedDenominator.Bin) (y : ℝ) :
    b.InAmplitude y ↔ interval b.lower b.upper y := by
  rcases b with ⟨_, _, _ | t⟩ <;> simp [FixedDenominator.Bin.InAmplitude, interval]

theorem marked (m : ℕ) (odd : Fin m → Bool) (u : Fin m → ℝ) (v : Fin m → Option ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i t, v i = some t → u i < t)
    (hdisj : ∀ i j, i ≠ j → odd i = odd j → ∀ y, ¬(interval (u i) (v i) y ∧
      interval (u j) (v j) y)) (k : Fin m → ℕ) :
    Tendsto (fun q => probability q (fun a => ∀ i,
      markedPositions (digits a q) (log q) (odd i) (u i) (v i) = k i)) atTop
      (𝓝 (∏ i, (fun mean : ℝ => exp (-mean) * mean ^ k i / (k i).factorial)
        ((6 / π ^ 2) * (1 / u i - (v i).elim 0 (fun t => 1 / t))))) := by
  let bins : Fin m → FixedDenominator.Bin := fun i => ⟨odd i, u i, v i⟩
  have valid (i) : (bins i).Valid := ⟨hu i, fun t ht => hv i t ht⟩
  have sep (i j) (hij : i ≠ j) : (bins i).Separate (bins j) := by
    by_cases he : odd i = odd j
    · exact Or.inr (fun y h => hdisj i j hij he y
        ⟨(amplitude_eq _ _).mp h.1, (amplitude_eq _ _).mp h.2⟩)
    · exact Or.inl he
  apply (AllModulus.fixed_denominator_limit_laws.1 m bins valid sep k).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
  rw [probability_eq hq]
  congr 1
  funext a
  exact propext (forall_congr' (fun i => by rw [← markedPositions_eq a q (bins i)]))

theorem counts {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Tendsto (fun q => probability q (fun a => above (digits a q) (x * log q) = k)) atTop
      (𝓝 (exp (-(12 / (π ^ 2 * x))) * (12 / (π ^ 2 * x)) ^ k / k.factorial)) := by
  apply (AllModulus.fixed_denominator_limit_laws.2.1 x hx k).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
  simp only [probability_eq hq, above_exceed hq _ hx]

theorem moments {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Tendsto (fun q : ℕ =>
      (∑ a ∈ reduced q, ((∏ i ∈ Finset.range k, (above (digits a q) (x * log q) - i) : ℕ) : ℝ))
        / q.totient) atTop (𝓝 ((12 / (π ^ 2 * x)) ^ k)) := by
  apply (AllModulus.fixed_denominator_limit_laws.2.2.1 x hx k).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
  simp only [average, units_card_eq_totient, reduced_eq hq, above_exceed hq _ hx,
    Nat.descFactorial_eq_prod_range]

theorem maximum {x : ℝ} (hx : 0 < x) :
    Tendsto (fun q => probability q (fun a => ∀ b ∈ digits a q, (b : ℝ) ≤ x * log q))
      atTop (𝓝 (exp (-(12 / (π ^ 2 * x))))) := by
  apply (AllModulus.fixed_denominator_limit_laws.2.2.2.1 x hx).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
  have hy : 0 ≤ x * log q := mul_nonneg hx.le (log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
  simp only [probability_eq hq, max_le_iff _ hy]

theorem cauchy (t : ℝ) :
    Tendsto (fun q => probability q (fun a => 2 * π * fractionalSum a q / log q ≤ t))
      atTop (𝓝 (1 / 2 + arctan t / π)) := by
  apply (AllModulus.dedekind_cdf t).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with q hq
  simp only [probability_eq hq, fractionalSum_eq]

def midpoint (a q : ℕ) (d : ℝ) : ℝ :=
  d / q * ∑ j ∈ Finset.range q,
    ((2 * (j : ℝ) + 1) / (2 * q)) * ((2 * ((a * j % q : ℕ) : ℝ) + 1) / (2 * q))

theorem midpoint_eq (a q : ℕ) (d : ℝ) : midpoint a q d = midpointPrice a q d := by
  unfold midpoint midpointPrice
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem midpoint_identity {a q : ℕ} (hq : 2 ≤ q) (ha : a ∈ reduced q) (d : ℝ) :
    midpoint a q d - d / 4 = d / q * (fractionalSum a q + ((q : ℝ) - 1) / (4 * q)) := by
  rw [midpoint_eq, fractionalSum_eq]
  exact midpoint_price_error hq (Finset.mem_filter.mp ha).2 d

theorem price (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Tendsto (fun n => probability (Q n) (fun a =>
      (2 * π * (Q n : ℝ) / (d * log (Q n))) * (midpoint a (Q n) d - d / 4) ≤ t))
      atTop (𝓝 (1 / 2 + arctan t / π)) := by
  apply (AllModulus.price_cdf_along hQ hd t).congr'
  filter_upwards [hQ.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
  simp only [probability_eq hn, midpoint_eq, PricingMedian.priceScale]

theorem median (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) {d : ℝ} (hd : 0 < d) (m : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop,
      1 / 2 ≤ probability (Q n) (fun a => |midpoint a (Q n) d - d / 4| ≤ m n) ∧
      1 / 2 ≤ probability (Q n) (fun a => m n ≤ |midpoint a (Q n) d - d / 4|)) :
    Tendsto (fun n => m n / (d * log (Q n) / (2 * π * (Q n : ℝ)))) atTop (𝓝 1) := by
  apply AllModulus.price_median_along hQ hd m
  filter_upwards [hm, hQ.eventually (eventually_ge_atTop (2 : ℕ))] with n h hn
  simpa only [PricingMedian.IsSampleMedian, probability_eq hn, midpoint_eq] using h

/-- A nonempty finite sample always has a median satisfying the two closed inequalities. -/
theorem median_exists {D : Finset ℕ} (hD : D.Nonempty) (f : ℕ → ℝ) :
    ∃ m, PricingMedian.IsSampleMedian D f m := by
  classical
  let lower (x : ℝ) := D.filter fun i => f i ≤ x
  let candidates := D.filter fun i => D.card ≤ 2 * (lower (f i)).card
  obtain ⟨imax, hmD, hmax⟩ := D.exists_max_image f hD
  have hfull : lower (f imax) = D := Finset.filter_true_of_mem hmax
  have hne : candidates.Nonempty :=
    ⟨imax, Finset.mem_filter.mpr ⟨hmD, by rw [hfull]; omega⟩⟩
  obtain ⟨j, hj, hmin⟩ := candidates.exists_min_image f hne
  have hleft := (Finset.mem_filter.mp hj).2
  let below := D.filter fun i => f i < f j
  have hsmall : 2 * below.card ≤ D.card := by
    by_cases hb : below.Nonempty
    · obtain ⟨k, hk, hmaxk⟩ := below.exists_max_image f hb
      have hkD := (Finset.mem_filter.mp hk).1
      have hkj := (Finset.mem_filter.mp hk).2
      have heq : lower (f k) = below := by
        ext i
        simp only [lower, below, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.trans_lt hkj⟩,
          fun h => ⟨h.1, hmaxk i (Finset.mem_filter.mpr h)⟩⟩
      by_contra! h
      have hkc : k ∈ candidates := Finset.mem_filter.mpr ⟨hkD, by rw [heq]; omega⟩
      exact (not_le_of_gt hkj) (hmin k hkc)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  have hpart : below.card + (D.filter (fun i => f j ≤ f i)).card = D.card := by
    simpa only [below, not_lt] using
      (Finset.filter_card_add_filter_neg_card_eq_card (s := D) (fun i => f i < f j))
  have hcard : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr hD
  use f j
  constructor
  · change 1 / 2 ≤ ((lower (f j)).card : ℝ) / D.card
    apply (le_div_iff₀ hcard).2
    have h : (D.card : ℝ) ≤ 2 * (lower (f j)).card := by exact_mod_cast hleft
    linarith
  · change 1 / 2 ≤ ((D.filter (fun i => f j ≤ f i)).card : ℝ) / D.card
    apply (le_div_iff₀ hcard).2
    have h : (D.card : ℝ) ≤ 2 * (D.filter (fun i => f j ≤ f i)).card := by
      exact_mod_cast (show D.card ≤ 2 * (D.filter (fun i => f j ≤ f i)).card by omega)
    linarith

theorem sublog_maximum :
    ∃ T : ℕ → ℕ, Tendsto (fun q : ℕ => (T q : ℝ) / log (q : ℝ)) atTop (𝓝 0) ∧
      ∀ q : ℕ, 2 ≤ q →
        (q.totient : ℝ) / (1 + log (q : ℝ)) ≤
          (((reduced q).filter (fun a => ∀ b ∈ digits a q, b ≤ T q)).card : ℝ) := by
  refine ⟨SublogMaximum.threshold, SublogMaximum.threshold_sublog, fun q hq => ?_⟩
  have hset : (reduced q).filter (fun a => ∀ b ∈ digits a q, b ≤ SublogMaximum.threshold q) =
      SublogMaximum.wholeNumerators q (SublogMaximum.threshold q) := by
    ext a
    simp only [Finset.mem_filter, reduced_eq hq, SublogMaximum.mem_wholeNumerators]
  rw [hset]
  exact SublogMaximum.count_lower q

end

end Dedekind.PaperSemantics
