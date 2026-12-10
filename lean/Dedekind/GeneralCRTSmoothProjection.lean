import Dedekind.SquarefreeSmoothCover
import Dedekind.PrimeWalkMass

/-! # Restricting a heavy translate to the smooth part of an arbitrary denominator -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.GeneralCRT

open Nonsplit (SL)
open DenseGroup (reduction)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open BlockGrowth (blockCost smoothLength smoothLossExponent)

noncomputable section

theorem blockCost_mono {m q : ℕ} [NeZero q] (hm : m∣q) {C : ℝ} : blockCost m C≤blockCost q C := by
  have hτ := card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hm)
  have hω := card_le_card (Nat.primeFactors_mono hm (NeZero.ne q))
  dsimp [blockCost]
  gcongr
  norm_num

/-- Projection of the approximate group preserves its constant and can only
increase the mass of its translate. The kernel lifts back into words in the
original ambient group with the original parameter interval. -/
theorem smooth_projection {q m H L : ℕ} [NeZero q] [NeZero H] (hm : m∣q) (hL : 0<L)
    (hsize : q^4≤H^L) (hsmall : ∀ p∈m.primeFactors,p^(32*L)≤H)
    (j : ℕ) (A : Finset (SL q)) (g : SL q) {C : ℝ} (hC : 0<C)
    (hA : IsApproximateSubgroup C (A:Set (SL q)))
    (hmass : C⁻¹≤∑ x∈({g}*A:Finset _),doubles (empirical (shortWalk H q)) j x) :
    ∃ R k : ℕ, ∃ hR : R∣m, ∃ hk : k∣R, (k:ℝ)≤blockCost q C ∧
      (m:ℝ)≤(6:ℝ)^(8*L)*(R:ℝ)*(blockCost q C)^(smoothLossExponent L) ∧
      (reduction hk).ker.carrier ⊆ reduction (hR.trans hm) '' ((A:Set (SL q))^(smoothLength L)) := by
  have hmp := Nat.pos_of_dvd_of_pos hm (NeZero.pos q)
  letI : NeZero m := ⟨hmp.ne'⟩
  let π := reduction hm
  let V := A.image π
  have hV : IsApproximateSubgroup C (V:Set (SL m)) := by
    simpa only [V,Finset.coe_image] using hA.image π
  have hv := PrimeWalk.projected_mass hm H j A g
  obtain ⟨R,k,hR,hk,hkB,hqb,hker⟩ := BlockGrowth.smooth_kernel hL
    ((Nat.pow_le_pow_left (Nat.le_of_dvd (NeZero.pos q) hm) 4).trans hsize) hsmall j V (π g) hC hV (hmass.trans hv)
  have hB : blockCost m C≤blockCost q C := blockCost_mono hm
  have hBpos : 0≤blockCost m C := by dsimp [blockCost]; positivity
  refine ⟨R,k,hR,hk,hkB.trans hB,hqb.trans (by gcongr),?_⟩
  intro z hz
  obtain ⟨x,hx,hxz⟩ := hker hz
  have hx' : x∈π '' ((A:Set (SL q))^(smoothLength L)) := by
    simpa only [V,Finset.coe_image,Set.image_pow] using hx
  obtain ⟨y,hy,rfl⟩ := hx'
  exact ⟨y,hy,(PrimeConductorReduction.reduction_comp hR hm y).symm.trans hxz⟩

end
end Dedekind.GeneralCRT
