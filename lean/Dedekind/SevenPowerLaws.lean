import Dedekind.MarkedPartition
import Dedekind.SevenParityGrouped
import Dedekind.SevenCauchyLaw

/-! # The five fixed-denominator conclusions together, at all powers of seven -/

open Filter
open scoped Topology Classical
namespace Dedekind.FixedDenominator
open PricingMedian

/-- The original sample space, marks, counts, moments, maximum and signed sum,
evaluated along the indicated denominator family. -/
def LimitLawsAlong (Q : ℕ → ℕ) : Prop :=
  (∀ (m : ℕ) (b : Fin m → Bin), (∀ i, (b i).Valid) →
    (∀ i j, i≠j → (b i).Separate (b j)) → ∀ k : Fin m → ℕ,
    Tendsto (fun n => sampleMass (units (Q n)) (fun a => ∀ i, markedCount (Q n) a (b i)=k i))
      atTop (𝓝 (∏ i, poissonMass (b i).intensity (k i)))) ∧
  (∀ x : ℝ, 0<x → ∀ k : ℕ, Tendsto (fun n => sampleMass (units (Q n))
    (fun a => exceed (Q n) a x=k)) atTop (𝓝 (poissonMass (rate x) k))) ∧
  (∀ x : ℝ, 0<x → ∀ k : ℕ, Tendsto (fun n => average (Q n)
    (fun a => ((exceed (Q n) a x).descFactorial k:ℝ))) atTop (𝓝 ((rate x)^k))) ∧
  (∀ x : ℝ, 0<x → Tendsto (fun n => sampleMass (units (Q n))
    (fun a => (digitMax (digits a (Q n)):ℝ)≤x*Real.log (Q n:ℝ))) atTop (𝓝 (Real.exp (-(rate x))))) ∧
  (∀ t : ℝ, Tendsto (fun n => sampleMass (units (Q n)) (fun a => scaledSum (Q n) a≤t))
    atTop (𝓝 (cauchyCDF t)))

theorem limitLawsAlong_id : LimitLawsAlong id ↔ FixedDenominatorLimitLaws := Iff.rfl

theorem seven_marked_atoms (m : ℕ) (b : Fin m → Bin) (hv : ∀ i,(b i).Valid)
    (hs : ∀ i j, i≠j → (b i).Separate (b j)) (k : Fin m → ℕ) :
    Tendsto (fun n : ℕ => sampleMass (units (7^n)) (fun a => ∀ i, markedCount (7^n) a (b i)=k i))
      atTop (𝓝 (∏ i, poissonMass (b i).intensity (k i))) := by
  let G := MarkedPartition.commonGrid b hv
  have h := SevenParity.grid_grouped_atoms G.r G.positive G.mono (MarkedPartition.groups G)
    (MarkedPartition.disjoint_groups G hs) k
  simpa only [MarkedPartition.count_sum,MarkedPartition.intensity_sum] using h

/-- A closed witness. All five conjuncts use the actual set of reduced
numerators at each denominator; the first allows arbitrary disjoint marked bins. -/
theorem seven_power_limit_laws : LimitLawsAlong (fun n : ℕ => 7^n) := by
  refine ⟨seven_marked_atoms,fun x hx k => SevenEntire.entire_count_poisson hx k,
    fun x hx k => SevenEntire.entire_factorial_moment hx k,?_,SevenCauchy.signed_cdf⟩
  intro x hx
  have h := SevenEntire.entire_count_poisson hx 0
  simp only [poissonMass,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] at h
  apply h.congr'
  filter_upwards with n
  have he (a : ℕ) := exceed_zero_iff a hx.le (Nat.one_le_pow n 7 (by decide))
  simp_rw [he]

end Dedekind.FixedDenominator
