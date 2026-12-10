import Dedekind.SevenCountMoments
import Dedekind.SevenEntirePoisson

/-! # All factorial moments of full-word exceedances at denominator 7^n -/

open Filter
open scoped Topology

namespace Dedekind.SevenEntire
open FixedDenominator

/-- All factorial moments of the actual full count converge along 7^n. -/
theorem entire_factorial_moment {x : ℝ} (hx : 0<x) (k : ℕ) :
    Tendsto (fun n : ℕ => average (7^n) (fun a => ((exceed (7^n) a x).descFactorial k:ℝ)))
      atTop (𝓝 ((12/(Real.pi^2*x))^k)) := by
  obtain ⟨C,hC⟩ := SevenCountTail.bounded_moments hx (k+1)
  exact factorial_moment_along (fun n => 7^n) x k (entire_count_poisson hx)
    ⟨C,(eventually_ge_atTop (1:ℕ)).mono hC⟩

/-- The mean number of ordered pairs of distinct strict exceedances in the
same complete expansion. -/
theorem ordered_pair_limit {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ => average (7^n) (fun a => let C := exceed (7^n) a x
      ((C*(C-1):ℕ):ℝ))) atTop (𝓝 ((12/(Real.pi^2*x))^2)) := by
  simpa only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero,
    Nat.mul_comm] using entire_factorial_moment hx 2

end Dedekind.SevenEntire
