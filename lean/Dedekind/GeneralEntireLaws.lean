import Dedekind.GeneralAlternatingTail
import Dedekind.GeneralExceedanceMoments
import Dedekind.GeneralEntireStair
import Dedekind.GeneralEntireCount
import Dedekind.SevenPowerLaws

/-! # All probability and price limits from two-end arithmetic decorrelation -/

open Filter Real
open scoped Topology Classical

namespace Dedekind.GeneralEntire
open FixedDenominator CauchyStair PricingMedian
noncomputable section

theorem marked_atoms (Q : ℕ→ℕ) (hQ : Tendsto Q atTop atTop) (hb : BranchControl Q)
    (m : ℕ) (b : Fin m → Bin) (hv : ∀ i,(b i).Valid)
    (hs : ∀ i j, i≠j → (b i).Separate (b j)) (k : Fin m → ℕ) :
    Tendsto (fun n => sampleMass (units (Q n)) (fun a => ∀ i, markedCount (Q n) a (b i)=k i))
      atTop (𝓝 (∏ i, poissonMass (b i).intensity (k i))) := by
  let G := MarkedPartition.commonGrid b hv
  have h := grid_grouped_atoms Q hQ hb G.r G.positive G.mono (MarkedPartition.groups G)
    (MarkedPartition.disjoint_groups G hs) k
  simpa only [MarkedPartition.count_sum,MarkedPartition.intensity_sum] using h

theorem factorial_moment (Q : ℕ→ℕ) (hQ : Tendsto Q atTop atTop) (hb : BranchControl Q) {x : ℝ}
    (hx : 0<x) (k : ℕ) :
    Tendsto (fun n => average (Q n) (fun a => ((exceed (Q n) a x).descFactorial k:ℝ)))
      atTop (𝓝 ((rate x)^k)) := by
  obtain ⟨C,hC⟩ := GeneralExceedance.bounded_moments hx (k+1)
  exact factorial_moment_along Q x k (count_poisson Q hQ hb hx)
    ⟨C,(hQ.eventually_ge_atTop 2).mono (fun n hn => hC _ hn)⟩

private theorem low_small {Q : ℕ→ℕ} (hQ : Tendsto Q atTop atTop) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, GaussAlternating.smallJumpProbability (Q n) (low j) (delta j) ≤
      GeneralAlternating.smallJumpConstant*(delta j)^2 := by
  have hlim : Tendsto (fun j => (delta j)^3) atTop (𝓝 0) := by simpa using delta_limit.pow 3
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/76)] with j hj
  have hcut : low j≤delta j/76 := calc
    _ = delta j*(delta j)^3 := by unfold low; ring
    _ ≤ delta j*(1/76) := mul_le_mul_of_nonneg_left hj.le (delta_pos j).le
    _ = _ := by ring
  filter_upwards [hQ.eventually (GeneralAlternating.eventual_small_jump (low_pos j).le (delta_pos j) hcut)] with n hn
  apply hn.trans_eq
  unfold low
  field_simp

theorem signed_cdf (Q : ℕ→ℕ) (hQ : Tendsto Q atTop atTop) (hb : BranchControl Q) (x : ℝ) :
    Tendsto (fun n => sampleMass (units (Q n)) (fun a => scaledSum (Q n) a ≤ x))
      atTop (𝓝 (cauchyCDF x)) := by
  apply SevenCauchy.cdf_of_raw_along hQ _ x
  apply SevenCauchy.raw_cf_along hQ (fun j t => stair_phase_limit Q hQ hb (low_pos j) (mesh_pos j) (bins j) t)
    _ _ GeneralAlternating.smallJumpConstant (low_small hQ)
  · intro y hy
    simpa only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,pow_one,rate] using
      factorial_moment Q hQ hb hy 1
  · intro y hy
    simpa only [if_pos hy] using maximum_cdf Q hQ hb y

/-- Only the arithmetic comparison of the two stopped, parity-restricted
ends remains in the hypotheses. The moments and small jumps hold for all q. -/
theorem limit_laws_of_branch_control (Q : ℕ→ℕ) (hQ : Tendsto Q atTop atTop) (hb : BranchControl Q) :
    LimitLawsAlong Q := by
  refine ⟨marked_atoms Q hQ hb,fun _ hx k => count_poisson Q hQ hb hx k,
    fun _ hx k => factorial_moment Q hQ hb hx k,?_,signed_cdf Q hQ hb⟩
  intro x hx
  have h := count_poisson Q hQ hb hx 0
  simp only [poissonMass,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] at h
  apply h.congr'
  filter_upwards [hQ.eventually_ge_atTop 1] with n hn
  simp_rw [fun a => exceed_zero_iff a hx.le hn]

/-- The original all-integer target follows from the one remaining
all-integer arithmetic estimate. -/
theorem all_denominators_of_branch_control (h : BranchControl id) : FixedDenominatorLimitLaws :=
  limitLawsAlong_id.mp (limit_laws_of_branch_control id tendsto_id h)

end
end Dedekind.GeneralEntire
