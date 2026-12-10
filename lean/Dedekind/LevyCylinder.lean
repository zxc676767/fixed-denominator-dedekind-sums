import Dedekind.LevyConcentration
import Dedekind.ReducedGridWordMeasure

/-! # Lebesgue measure of all real cylinders whose continuant deviates -/

open Filter MeasureTheory
open scoped Topology
namespace Dedekind.Levy

noncomputable section

def deviationSet (m : ℕ) (c ε : ℝ) : Set ℝ :=
  ⋃ w : DeviatingWord m c ε, realWordCell w.val

theorem measurableSet_deviationSet (m : ℕ) (c ε : ℝ) : MeasurableSet (deviationSet m c ε) :=
  MeasurableSet.iUnion (fun _ => measurableSet_Ioc)

theorem deviationSet_volume (m : ℕ) (c ε : ℝ) :
    volume.real (deviationSet m c ε) = deviationMass m c ε := by
  let f := fun w : DeviatingWord m c ε => realWordCell w.val
  have hdis : Pairwise (Function.onFun Disjoint f) := by
    intro w v hne
    have hv : w.val ≠ v.val := fun he => hne (Subtype.ext he)
    have hl : w.val.length = v.val.length := w.property.1.trans v.property.1.symm
    exact realWordCell_disjoint_of_incomparable w.property.2.1 v.property.2.1
      (fun h => hv (h.eq_of_length hl)) (fun h => hv (h.eq_of_length hl.symm).symm)
  have hne (w : DeviatingWord m c ε) : volume (f w) ≠ ⊤ := by
    simp [f, realWordCell, Real.volume_Ioc]
  change (volume (⋃ w, f w)).toReal = _
  rw [measure_iUnion hdis (fun _ => measurableSet_Ioc), ENNReal.tsum_toReal_eq hne]
  apply tsum_congr
  intro w
  have h := realWordCell_volume w.val w.property.2.1
  simpa only [wordMass_zero, wordLengthMass] using h

theorem deviationSet_volume_tendsto_center {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => volume.real (deviationSet m center ε)) atTop (𝓝 0) := by
  simpa only [deviationSet_volume] using deviationMass_tendsto_center hε

end
end Dedekind.Levy
