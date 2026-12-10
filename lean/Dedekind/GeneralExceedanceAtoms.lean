import Dedekind.GeneralEntireProfiles
import Dedekind.SevenEntirePoissonCoefficients
import Dedekind.LevyAnyStoppedPGF

/-! # Poisson atoms of the continuous stopped-count law at an arbitrary power cutoff -/

open Finset Filter MeasureTheory
open scoped Classical Topology
namespace Dedekind.GeneralExceedance
open FixedDenominator
open GeneralStopped (cutoff)
open GeneralEntire (window)
open StoppedCounts (level level_sub)
noncomputable section

def cellWeight (h γ : ℝ) (Q : ℕ) (w : List ℕ) : ℝ := γ*volume.real (realStoppedCell Q w∩Set.Iic h)
def atom (h γ : ℝ) (Q B i : ℕ) : ℝ := ∑ w∈level Q B i,cellWeight h γ Q w

theorem atom_full (Q B i : ℕ) :
    atom 1 1 Q B i=SevenStoppedCorrelation.mass Q (level Q B i) := by
  apply sum_congr rfl
  intro w hw
  have ha := level_sub Q B i hw
  have hsub : realStoppedCell Q w⊆Set.Iic (1:ℝ) := fun _ hx =>
    hx.1.2.trans (wordEndpoints_bounds w (mem_admissibleWords.mp ha).1).2.2
  simp [cellWeight,Set.inter_eq_left.mpr hsub,realStoppedCell_volume ha]

theorem atom_half (Q B i : ℕ) :
    atom (1/2) 2 Q B i=2*SevenFoldedCorrelation.halfMass Q (level Q B i) :=
  (SevenOppositeMoments.half_sum _ (level_sub ..)).symm

private theorem dictionary_series (h γ : ℝ) (Q N : ℕ) (z : ℝ) :
    HasSum (fun i : ℕ => atom h γ Q (N+1) i*z^i) (StoppedPGF.side h γ Q N z) := by
  let v := fun w => digitCount w (N+1)
  let m := cellWeight h γ Q
  have one (w : List ℕ) :
      HasSum (fun i : ℕ => if i=v w then z^(v w)*m w else 0) (z^(v w)*m w) := hasSum_ite_eq _ _
  apply (hasSum_sum (s:=admissibleWords Q) (fun w _ => one w)).congr_fun
  intro i
  simp only [atom,level,Finset.sum_filter,Finset.sum_mul]
  apply sum_congr rfl
  intro w _
  change (if v w=i then m w else 0)*z^i=(if i=v w then z^(v w)*m w else 0)
  by_cases he : v w=i
  · simp [he,mul_comm]
  · simp [he,Ne.symm he]

private theorem total_le {h γ : ℝ} (hh : (h=1∧γ=1)∨(h=1/2∧γ=2)) (Q N : ℕ) :
    StoppedPGF.side h γ Q N 1≤1 := by
  unfold StoppedPGF.side
  simp only [one_pow,one_mul]
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have he : (∑ w∈admissibleWords Q,1*volume.real (realStoppedCell Q w∩Set.Iic 1)) =
        SevenStoppedCorrelation.mass Q (admissibleWords Q) := by
      apply sum_congr rfl
      intro w hw
      have hs : realStoppedCell Q w⊆Set.Iic (1:ℝ) := fun _ hx =>
        hx.1.2.trans (wordEndpoints_bounds w (mem_admissibleWords.mp hw).1).2.2
      simp [Set.inter_eq_left.mpr hs,realStoppedCell_volume hw]
    exact he.trans_le (SevenStoppedCorrelation.mass_mem_Icc _ (Subset.rfl)).2
  · rw [←SevenOppositeMoments.half_sum _ Subset.rfl]
    have hh := (SevenFoldedCorrelation.halfMass_bounds (admissibleWords Q) Subset.rfl).2
    linarith

theorem continuous_atoms {h γ α x : ℝ} (hh : (h=1∧γ=1)∨(h=1/2∧γ=2))
    (hα : 0<α) (hx : 0<x) (i : ℕ) :
    Tendsto (fun q => atom h γ (cutoff α q) (window x q+1) i) atTop
      (𝓝 (poissonMass (α*rate x) i)) := by
  let μ := α*rate x
  have hμ : 0≤μ := by dsimp [μ,rate]; positivity
  have hγ : 0≤γ := by rcases hh with h | h <;> rw [h.2] <;> norm_num
  have htotal : HasSum (poissonMass μ) 1 := by simpa using SevenEntire.poisson_pgf μ 1
  refine SevenEntire.subprobability_coefficients (fun q k => atom h γ (cutoff α q) (window x q+1) k) (poissonMass μ)
    (fun q k => sum_nonneg (fun w _ => mul_nonneg hγ measureReal_nonneg))
    (fun k => by unfold poissonMass; positivity)
    (Eventually.of_forall (fun q => ⟨_,total_le hh _ _,by
      simpa only [one_pow,mul_one] using dictionary_series h γ (cutoff α q) (window x q) 1⟩))
    ⟨1,le_rfl,htotal⟩ (fun q z => StoppedPGF.side h γ (cutoff α q) (window x q) z)
    (fun z => Real.exp (-(1-z)*μ)) (fun n z _ _ => dictionary_series _ _ _ _ _)
    (fun z _ _ => SevenEntire.poisson_pgf μ z) ?_ i
  intro z hz hz'
  obtain ⟨hQ,hr⟩ := GeneralEntire.cutoff_ratio hα hx
  have h := StoppedPGF.side_limit_arbitrary hh (cutoff α) (window x) hQ (GeneralEntire.window_tendsto hx)
    (div_pos hα hx) hr (z:=z) ⟨hz.le,hz'.le⟩
  have he : -((1-z)*(α/x/StoppedMaximum.chi)/Real.log 2)= -(1-z)*μ := by
    dsimp [μ,rate,StoppedMaximum.chi]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.pi_ne_zero,hx.ne']
  rwa [he] at h

end
end Dedekind.GeneralExceedance
