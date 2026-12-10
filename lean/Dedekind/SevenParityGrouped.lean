import Dedekind.SevenParityMarked
import Dedekind.SevenJointPoissonGroups

/-! # Empirical independent Poisson counts for groupings of actual marked bins -/

open Finset Filter
open scoped Topology Classical
namespace Dedekind.SevenParity
open FixedDenominator (markedCount poissonMass)
open JointDiscrete
noncomputable section

theorem grid_intensity {d : ℕ} (r : ℕ→ℝ) (i : Index d) :
    (gridBin r i).intensity=intensity r i := by
  unfold gridBin FixedDenominator.Bin.intensity intensity width boundary
  simp only [if_pos i.2.isLt]
  split_ifs <;> rfl

/-- Disjoint groups of the genuine `zipIdx`-defined marked bins have
independent limiting Poisson counts, including the uppermost infinite bin. -/
theorem grid_grouped_atoms {d : ℕ} {J : Type*} [Fintype J] (r : ℕ→ℝ) (hr : ∀ i,0<r i)
    (hm : Monotone r) (S : J→Finset (Index d)) (hS : ∀ j k : J,j≠k → Disjoint (S j) (S k)) (k : J→ℕ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (7^n))
      (fun a => ∀ j,(∑ i∈S j,markedCount (7^n) a (gridBin r i))=k j)) atTop
      (𝓝 (∏ j,poissonMass (∑ i∈S j,(gridBin r i).intensity) (k j))) := by
  let H := fun c : Index d→ℕ => (isAtom (grouped S (recover c)) k:ℂ)
  have hH (c : Index d→ℕ) : ‖H c‖≤1 := by
    unfold H isAtom
    split <;> norm_num
  have h := bins_test r hr hm H hH
  have hm' (i : Index d) : 0 ≤ intensity r i := mul_nonneg (by positivity) (width_nonneg hr hm _)
  have he : complexExpect (binLaw r hr hm d) (fun v => H (target v)) =
      ((∏ j,poissonMass (∑ i∈S j,(gridBin r i).intensity) (k j):ℝ):ℂ) := by
    simp only [H,recover_target,complexExpect_ofReal,grid_intensity]
    exact congrArg (fun x : ℝ => (x:ℂ)) (grouped_atom (intensity r) hm' S hS k)
  rw [he] at h
  apply Filter.tendsto_ofReal_iff.mp
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq : 1<(7:ℕ)^n := lt_of_lt_of_le (by decide : 1<7^1) (Nat.pow_le_pow_right (by decide) hn)
  have hl : 0<Real.log ((7^n:ℕ):ℝ) := Real.log_pos (by exact_mod_cast hq)
  let A := units (7^n)
  let C := fun a j => ∑ i∈S j,markedCount (7^n) a (gridBin r i)
  change (∑ a∈A,H (observations r d n a))/(A.card:ℂ)=(PricingMedian.sampleMass A _ : ℂ)
  rw [←complexExpect_empirical,←empirical_atoms A C k,←complexExpect_ofReal]
  apply congrArg (complexExpect (empirical A))
  funext a
  have hc : recover (observations r d n a)=(fun i => markedCount (7^n) a (gridBin r i)) :=
    funext (recover_observations r hr hm n a hl)
  simp only [H,hc]
  rfl

end
end Dedekind.SevenParity
