import Dedekind.Barkan

/-! # The exact parity and modular-inverse correction to the alternating digit sum -/

namespace Dedekind

private theorem signed_inverse_formula {a q : ℕ} (ha : 0 < a) (hq : a < q)
    (hc : a.Coprime q) :
    ∃ u v : ℤ, (a : ℤ)*u + (q : ℤ)*v = 1 ∧ -(q : ℤ) < u ∧ u < q ∧
      (if (digits a q).length % 2 = 1 then
        0 < u ∧ barkanCorrection a q = -3 + (u : ℝ)/q
       else
        u < 0 ∧ barkanCorrection a q = (u : ℝ)/q) := by
  induction a using Nat.strong_induction_on generalizing q with
  | h a ih =>
    have hq0 : 0 < q := ha.trans hq
    have hq1 : (1 : ℤ) < q := by exact_mod_cast (show 1 < q by omega)
    have haq : (0 : ℤ) < a := by exact_mod_cast ha
    have hqn : (0 : ℤ) ≤ q := by positivity
    by_cases h1 : a = 1
    · subst a
      refine ⟨1, 0, by simp, by omega, hq1, ?_⟩
      have hd : digits 1 q = [q] := by
        rw [digits_step Nat.one_ne_zero, Nat.div_one, Nat.mod_one, digits_zero]
      simp only [hd, List.length_singleton, Nat.reduceMod, if_true, zero_lt_one, true_and,
        Int.cast_one]
      unfold barkanCorrection
      rw [hd, normalized_one_left hq0]
      simp only [alternating, sub_zero, Int.cast_natCast, Nat.cast_one]
      ring
    · have hr : q % a < a := Nat.mod_lt _ ha
      have hcop : (q % a).Coprime a := by
        change (q % a).gcd a = 1
        rw [← Nat.gcd_rec]
        exact hc
      have hrpos : 0 < q % a := by
        by_contra! hn
        have hzero : q % a = 0 := by omega
        simp [hzero, h1] at hcop
      obtain ⟨u, v, hbez, huLo, huHi, hpar⟩ := ih _ hr hrpos hr hcop
      let k : ℤ := ((q / a : ℕ) : ℤ)
      let u' : ℤ := v - k * u
      have hdiv : ((q%a : ℕ) : ℤ) + (a : ℤ) * ((q/a : ℕ) : ℤ) = (q : ℤ) := by
        exact_mod_cast Nat.mod_add_div q a
      change ((q%a : ℕ) : ℤ) + (a : ℤ) * k = (q : ℤ) at hdiv
      have hbez' : (a : ℤ)*u' + (q : ℤ)*u = 1 := by
        dsimp only [u']
        linear_combination hbez - u * hdiv
      have hu₁ : -(a : ℤ)+1 ≤ u := by omega
      have hu₂ : u ≤ (a : ℤ)-1 := by omega
      have lowerProduct := mul_le_mul_of_nonneg_left hu₁ hqn
      have upperProduct := mul_le_mul_of_nonneg_left hu₂ hqn
      have hu'Lo : -(q : ℤ) < u' := by
        apply lt_of_mul_lt_mul_left (a := (a : ℤ)) _ haq.le
        nlinarith only [hbez', upperProduct, hq1]
      have hu'Hi : u' < (q : ℤ) := by
        apply lt_of_mul_lt_mul_left (a := (a : ℤ)) _ haq.le
        nlinarith only [hbez', lowerProduct, hq1]
      have hre : (u' : ℝ)/q = 1/((a : ℝ)*q) - (u : ℝ)/a := by
        have hz : (a : ℝ) * (u' : ℝ) + (q : ℝ) * (u : ℝ) = 1 := by
          exact_mod_cast hbez'
        field_simp [Nat.cast_ne_zero.mpr ha.ne', Nat.cast_ne_zero.mpr hq0.ne']
        linarith
      have hstep := barkanCorrection_step ha hq0 hc
      have hl : (digits a q).length = (digits (q % a) a).length + 1 := by
        rw [digits_step ha.ne', List.length_cons]
      refine ⟨u', u, hbez', hu'Lo, hu'Hi, ?_⟩
      by_cases hodd : (digits (q % a) a).length % 2 = 1
      · rw [if_pos hodd] at hpar
        have heven : (digits a q).length % 2 ≠ 1 := by omega
        rw [if_neg heven]
        obtain ⟨hu, hf⟩ := hpar
        constructor
        · by_contra! h
          have hprod := mul_nonneg haq.le h
          have hu1 : (1 : ℤ) ≤ u := hu
          have hqu := mul_le_mul_of_nonneg_left hu1 hqn
          nlinarith only [hbez', hprod, hqu, hq1]
        · linarith
      · rw [if_neg hodd] at hpar
        have hnew : (digits a q).length % 2 = 1 := by omega
        rw [if_pos hnew]
        obtain ⟨hu, hf⟩ := hpar
        constructor
        · by_contra! h
          have hp := mul_nonpos_of_nonneg_of_nonpos haq.le h
          have hqv := mul_nonpos_of_nonneg_of_nonpos hqn hu.le
          linarith
        · linarith

/-- Exact Barkan--Hickerson--Knuth formula. The Bézout equation and the two
strict inequalities specify the unique inverse of `a` in `{1,…,q−1}`. -/
theorem normalized_barkan_exact {a q : ℕ} (ha : 0 < a) (hq : a < q) (hc : a.Coprime q) :
    ∃ inv v : ℤ, 0 < inv ∧ inv < q ∧ (a : ℤ)*inv + (q : ℤ)*v = 1 ∧
      normalizedSum a q = (alternating (digits a q) : ℝ) + ((a : ℝ) + (inv : ℝ))/q -
        (if (digits a q).length % 2 = 1 then 3 else 1) := by
  obtain ⟨u, v, hbez, hlo, hhi, hp⟩ := signed_inverse_formula ha hq hc
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha.trans hq).ne'
  by_cases hodd : (digits a q).length % 2 = 1
  · rw [if_pos hodd] at hp
    obtain ⟨hpos, hcorr⟩ := hp
    refine ⟨u, v, hpos, hhi, hbez, ?_⟩
    rw [if_pos hodd, add_div]
    unfold barkanCorrection at hcorr
    linarith
  · rw [if_neg hodd] at hp
    obtain ⟨hneg, hcorr⟩ := hp
    refine ⟨u + q, v - a, by omega, by omega, ?_, ?_⟩
    · linear_combination hbez
    · rw [if_neg hodd]
      push_cast
      rw [add_div, add_div, div_self hq0]
      unfold barkanCorrection at hcorr
      linarith

end Dedekind
