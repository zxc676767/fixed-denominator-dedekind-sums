import Dedekind.SevenStepProduct
import Dedekind.StoppedStep
import Dedekind.SevenStoppedCorrelationTransfer

/-! # Simultaneous decorrelation of two genuine stopped-word events at seven powers -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Dedekind.SevenStoppedCorrelation
open PrimePowerCorrelation (mean)

noncomputable section

theorem mass_eq_volume {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    mass Q s = volume.real (⋃ w ∈ s, realStoppedCell Q w) :=
  (realStoppedFamily_volume s hs).symm

/-- The error exponent and the first allowable n depend only on α. Both
stopping-event families can then be chosen freely, even depending on n. -/
theorem eventual_probability_error (α : ℝ) (hα : 0 ≤ α) (ha : α < 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : Finset (List ℕ),
      s ⊆ admissibleWords (cutoff α n) → t ⊆ admissibleWords (cutoff α n) →
      |probability (7^n) (cutoff α n) s t - mass (cutoff α n) s * mass (cutoff α n) t| ≤
        176 * ((7 : ℝ)^n)^(-η) := by
  have hd : 0 < 1-2*α := by linarith
  obtain ⟨D, hD'⟩ := exists_nat_gt (2/(1-2*α))
  have hD : 0 < (D : ℝ) := lt_trans (div_pos (by norm_num) hd) hD'
  have hDnat : 0 < D := Nat.cast_pos.mp hD
  have hδ : 2*α < 1-2/(D : ℝ) := by
    have h := (div_lt_iff₀ hd).mp hD'
    have hg : 2/(D : ℝ) < 1-2*α :=
      (div_lt_iff₀ hD).mpr (by linarith only [h, mul_comm (D : ℝ) (1-2*α)])
    linarith
  obtain ⟨ε,hε,hprod⟩ := PrimePowerCorrelation.eventual_step_product D hDnat
  let η := min (1-2*α) (min ε (1/(D : ℝ)))
  have hη : 0 < η := lt_min hd (lt_min hε (by positivity))
  refine ⟨η,hη,?_⟩
  filter_upwards [hprod,eventually_catalogue_le hα hδ] with n hn hcat
  intro s t hs ht
  let Q := cutoff α n
  let M := 7^n
  let q := (7 : ℝ)^n
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hh := hn (admissibleWords Q) (admissibleWords Q)
    (StoppedStep.coeff Q s) StoppedStep.left StoppedStep.right
    (StoppedStep.coeff Q t) StoppedStep.left StoppedStep.right
    (fun _ h => StoppedStep.endpoints_bounds h) (fun _ h => StoppedStep.endpoints_bounds h)
    ((StoppedStep.sum_abs_coeff_le Q s).trans hcat) ((StoppedStep.sum_abs_coeff_le Q t).trans hcat)
    (fun x => StoppedStep.value_mem_Icc s hs _) (fun x => StoppedStep.value_mem_Icc t ht _)
    ((mass_eq_integral s hs) ▸ mass_mem_Icc s hs) ((mass_eq_integral t ht) ▸ mass_mem_Icc t ht)
  have hstep : |mean M (step M Q s) (step M Q t) - mass Q s*mass Q t| ≤
      24*(q^(-ε)+q^(-(1/(D : ℝ)))) := by
    rw [mass_eq_integral (Q := Q) s hs, mass_eq_integral (Q := Q) t ht]
    exact hh
  have hendpoint := (probability_step_error (q := M) s t hs ht).trans (endpoint_error_le hα n)
  have hpow (p : ℝ) (hp : η ≤ p) : q^(-p) ≤ q^(-η) :=
    Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hp)
  exact (abs_sub_le (probability M Q s t) (mean M (step M Q s) (step M Q t))
    (mass Q s*mass Q t)).trans ((add_le_add hendpoint hstep).trans (by
      change 128*q^(-(1-2*α)) + 24*(q^(-ε)+q^(-(1/(D : ℝ)))) ≤ 176*q^(-η)
      linarith only [hpow _ (min_le_left ..), hpow _ ((min_le_right ..).trans (min_le_left ..)),
        hpow _ ((min_le_right ..).trans (min_le_right ..))]))

/-- Factorisation of the actual reduced-numerator probability for any
sequence of pairs of stopping events. -/
theorem probability_sub_product_tendsto (α : ℝ) (hα : 0 ≤ α) (ha : α < 1/2)
    (s t : ℕ → Finset (List ℕ))
    (hs : ∀ᶠ n : ℕ in atTop, s n ⊆ admissibleWords (cutoff α n))
    (ht : ∀ᶠ n : ℕ in atTop, t n ⊆ admissibleWords (cutoff α n)) :
    Tendsto (fun n : ℕ => probability (7^n) (cutoff α n) (s n) (t n) -
      mass (cutoff α n) (s n)*mass (cutoff α n) (t n)) atTop (𝓝 0) := by
  obtain ⟨η,hη,hbound⟩ := eventual_probability_error α hα ha
  have hdec : Tendsto (fun n : ℕ => ((7 : ℝ)^n)^(-η)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hcap := hdec.const_mul 176
  rw [mul_zero] at hcap
  apply squeeze_zero_norm' _ hcap
  filter_upwards [hbound,hs,ht] with n hn hsn htn
  exact hn _ _ hsn htn

end
end Dedekind.SevenStoppedCorrelation
