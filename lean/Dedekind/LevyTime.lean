import Dedekind.LevyIntegral
import Dedekind.LevyStationary
import Dedekind.LevyReal

/-! # The explicit Lévy denominator-growth constant for real continued fractions -/

open Filter MeasureTheory Set
open scoped Topology

namespace Dedekind.Levy
open Continuant
noncomputable section

theorem center_eq_chi : center = Real.pi^2/(12*Real.log 2) :=
  center_eq_gaussMean_log.trans LevyIntegral.gaussMean_neg_log

/-- Uniformly over all finite collections, the Lebesgue mass of the exceptional
length-m cylinders tends to zero with the explicit Lévy constant. -/
theorem continuant_concentration {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ S : Finset (List ℕ),
      (∀ w ∈ S, w.length = m) → (∀ w ∈ S, ∀ b ∈ w, 0 < b) →
      (∀ w ∈ S, ε*m ≤ |Real.log (K w)-m*(Real.pi^2/(12*Real.log 2))|) →
      ∑ w ∈ S, wordMass 0 w ≤ η := by
  simpa only [←center_eq_chi] using continuant_concentration_center hε hη

/-- For a real number drawn uniformly from the unit interval, `log q_m / m`
converges in measure to π²/(12 log 2). Here `q_m` comes from the actual
forward continued-fraction digits of that very number. -/
theorem logDenominator_tendstoInMeasure :
    TendstoInMeasure (volume.restrict (Ioo (0:ℝ) 1)) logDenominator atTop
      (fun _ => Real.pi^2/(12*Real.log 2)) := by
  simpa only [←center_eq_chi] using logDenominator_tendstoInMeasure_center

end
end Dedekind.Levy
