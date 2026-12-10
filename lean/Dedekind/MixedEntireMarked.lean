import Dedekind.MixedEntireCount
import Dedekind.GeneralEntireStair
import Dedekind.MarkedPartition

/-! # Joint marked Poisson laws and signed stairs at mixed fixed denominators -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.MixedEntire
open FixedDenominator (markedCount poissonMass Bin)
open CauchyStair (cf edge stair phase alt)
noncomputable section

theorem marked_poisson {a : ℕ→ℕ} (ha : ∀ᶠ n : ℕ in atTop,0<a n) (hs : MixedWalk.SubpowerCofactor a)
    (m : ℕ) (b : Fin m→Bin) (hv : ∀ i,(b i).Valid) (hd : ∀ i j,i≠j → (b i).Separate (b j)) (k : Fin m→ℕ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (denom a n)) (fun c => ∀ i,markedCount (denom a n) c (b i)=k i)) atTop
      (𝓝 (∏ i,poissonMass (b i).intensity (k i))) := by
  let G := MarkedPartition.commonGrid b hv
  simpa only [MarkedPartition.count_sum,MarkedPartition.intensity_sum] using
    GeneralEntire.grid_grouped_atoms (denom a) (denom_tendsto ha) (branch_control ha hs) G.r G.positive G.mono
      (MarkedPartition.groups G) (MarkedPartition.disjoint_groups G hd) k

theorem stair_phase_limit {a : ℕ→ℕ} (ha : ∀ᶠ n : ℕ in atTop,0<a n) (hs : MixedWalk.SubpowerCofactor a)
    {ε h : ℝ} (he : 0<ε) (hh : 0<h) (m : ℕ) (t : ℝ) :
    Tendsto (fun n => cf (denom a n) (fun c =>
      alt (fun b => stair ε h m ((b:ℝ)/Real.log (denom a n:ℝ))) (digits c (denom a n))) t)
      atTop (𝓝 ((Real.exp ((12/Real.pi^2)*∑ i∈range m,(1/edge ε h i-1/edge ε h (i+1))*
        (Real.cos (t*edge ε h i)-1)):ℝ):ℂ)) :=
  GeneralEntire.stair_phase_limit (denom a) (denom_tendsto ha) (branch_control ha hs) he hh m t

end
end Dedekind.MixedEntire
