import Dedekind.Reciprocity
import Dedekind.Digits

/-!
# The alternating Euclidean quotient sum

Dedekind reciprocity gives a two-term recursion for the correction to the
alternating sum of the actual Euclidean quotients.
-/

namespace Dedekind

/-- Reduction of the numerator preserves the Dedekind sum. -/
theorem normalized_mod_left (a q : ℕ) :
    normalizedSum (a % q) q = normalizedSum a q := by
  unfold normalizedSum sawSum
  simp only [Nat.mod_mul_mod]

@[simp] theorem normalized_one_right (a : ℕ) : normalizedSum a 1 = 0 := by
  simp [normalizedSum, sawSum]

/-- The base case, including denominator one. -/
theorem normalized_one_left {q : ℕ} (hq : 0 < q) :
    normalizedSum 1 q = (q : ℝ) - 3 + 2/q := by
  have hs := normalized_reciprocity (a := 1) (b := q) Nat.zero_lt_one hq (by simp)
  rw [normalized_one_right, add_zero] at hs
  push_cast at hs
  rw [hs]
  ring

/-- The remainder after subtracting the integer digit sum and the rational itself. -/
noncomputable def barkanCorrection (a q : ℕ) : ℝ :=
  normalizedSum a q - (alternating (digits a q) : ℝ) - (a : ℝ)/q

private theorem quotient_as_real {a q : ℕ} (ha : 0 < a) :
    (q : ℝ)/a = ((q / a : ℕ) : ℝ) + ((q % a : ℕ) : ℝ)/a := by
  have h : ((q % a : ℕ) : ℝ) + a * ((q / a : ℕ) : ℝ) = q := by
    exact_mod_cast Nat.mod_add_div q a
  field_simp [Nat.cast_ne_zero.mpr ha.ne']
  linarith

/-- Each Euclidean step exchanges the alternating signs of the remaining digits. -/
theorem barkanCorrection_step {a q : ℕ} (ha : 0 < a) (hq : 0 < q) (hc : a.Coprime q) :
    barkanCorrection a q + barkanCorrection (q % a) a = 1/((a : ℝ)*q) - 3 := by
  have hs := normalized_reciprocity ha hq hc
  rw [← normalized_mod_left q a] at hs
  rw [quotient_as_real ha] at hs
  unfold barkanCorrection
  rw [digits_step ha.ne']
  simp only [alternating, Int.cast_sub, Int.cast_natCast]
  linarith

/-- The correction lies in an interval stable under every proper Euclidean step. -/
theorem barkanCorrection_bounds {a q : ℕ} (ha : 0 < a) (hq : a < q) (hc : a.Coprime q) :
    -3 + 1/(q : ℝ) ≤ barkanCorrection a q ∧ barkanCorrection a q ≤ -1/(q : ℝ) := by
  induction a using Nat.strong_induction_on generalizing q with
  | h a ih =>
    have hq0 : 0 < q := lt_trans ha hq
    have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
    by_cases h1 : a = 1
    · subst a
      have he : barkanCorrection 1 q = -3 + 1/(q : ℝ) := by
        unfold barkanCorrection
        rw [normalized_one_left hq0, digits_step Nat.one_ne_zero]
        simp only [Nat.div_one, Nat.mod_one, digits_zero, alternating, sub_zero,
          Int.cast_natCast, Nat.cast_one]
        ring
      rw [he]
      constructor
      · rfl
      · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
        field_simp [hq'.ne']
        linarith
    · have hrem : q % a < a := Nat.mod_lt _ ha
      have hcr : (q % a).Coprime a := by
        change (q % a).gcd a = 1
        rw [← Nat.gcd_rec]
        exact hc
      have hrpos : 0 < q % a := by
        by_contra! hz
        have hz' : q % a = 0 := by omega
        simp [hz', h1] at hcr
      obtain ⟨lo, hi⟩ := ih _ hrem hrpos hrem hcr
      have hstep := barkanCorrection_step ha hq0 hc
      have h1q : 1/(q : ℝ) ≤ 1/(a : ℝ) + 1/((a : ℝ)*q) := by
        field_simp [ha'.ne', hq'.ne']
        have hlt : (a : ℝ) < q := Nat.cast_lt.mpr hq
        linarith
      have h2q : 1/((a : ℝ)*q) + 1/(q : ℝ) ≤ 1/(a : ℝ) := by
        field_simp [ha'.ne', hq'.ne']
        exact_mod_cast (show 1+a ≤ q by omega)
      simp only [neg_div] at hi ⊢
      constructor <;> linarith

/-- Uniform Barkan--Hickerson--Knuth error for the actual sawtooth sum and the
actual continued-fraction digits of a reduced proper rational. -/
theorem normalized_alternating_bound {a q : ℕ} (ha : 0 < a) (hq : a < q)
    (hc : a.Coprime q) :
    |normalizedSum a q - (alternating (digits a q) : ℝ)| ≤ 3 := by
  obtain ⟨lo, hi⟩ := barkanCorrection_bounds ha hq hc
  unfold barkanCorrection at lo hi
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (ha.trans hq)
  have hfrac : (a : ℝ)/q ≤ 1 := (div_le_one hq').mpr (Nat.cast_le.mpr hq.le)
  have hfrac0 : 0 ≤ (a : ℝ)/q := div_nonneg ha' hq'.le
  have hrec : 0 ≤ 1/(q : ℝ) := by positivity
  simp only [neg_div] at hi
  rw [abs_le]
  constructor <;> linarith

end Dedekind
