import Dedekind.LevyStoppedPGF
import Dedekind.SevenEntireCountLimit

/-! # Poisson exceedance counts for the entire expansion at denominator `7^n` -/

open Filter
open scoped Topology
namespace Dedekind.SevenEntire
open FixedDenominator (rate exceed poissonMass)

/-- The complete Euclidean expansion is used for each uniform coprime
numerator. The integer cutoff is `floor (x * log q) + 1`. -/
theorem entire_count_pgf {x z : ℝ} (hx : 0<x) (hz : z∈Gauss.unitInterval) :
    Tendsto (fun n : ℕ => average (7^n) (fun a => z^(exceed (7^n) a x))) atTop
      (𝓝 (Real.exp (-(1-z)*(rate x)))) :=
  whole_pgf_of_single hx hz (fun _ hα _ => StoppedPGF.side_full hα hx hz)
    (fun _ hα _ => StoppedPGF.side_half hα hx hz)

/-- At every fixed threshold, the probability of exactly `k` strict
exceedances converges to the Poisson mass of mean `12/(π²x)`. -/
theorem entire_count_poisson {x : ℝ} (hx : 0<x) (k : ℕ) :
    Tendsto (fun n : ℕ => PricingMedian.sampleMass (units (7^n)) (fun a => exceed (7^n) a x=k)) atTop
      (𝓝 (poissonMass (rate x) k)) := by
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact poisson_probabilities_of_pgf (fun n a => exceed (7^n) a x) (hq.eventually_ge_atTop 2)
    (by unfold rate; positivity) (fun z h0 h1 => entire_count_pgf hx ⟨h0.le,h1.le⟩) k

end Dedekind.SevenEntire
