import Dedekind.SimultaneousConductors
import Dedekind.MinimalConductor

/-! # Projective interval tests after removing all small conductors -/

open Finset
open scoped Classical InnerProductSpace

namespace Dedekind.ProjectiveAction

open Nonsplit (SL)
open ProjectiveFibers UnitaryKernelSplit
open SpectralShortWalk (operator sigma)
open SpectralFlattening (Unitary Irreducible)
noncomputable section

private def divisorKernel (q : ℕ) (i : ↥q.divisors) : Subgroup (SL q) :=
  (DenseGroup.reduction (Nat.dvd_of_mem_divisors i.property)).ker

set_option maxHeartbeats 1200000 in
/-- Spectral control in high dimension at an arbitrary modulus suffices.
The exact loss for removing all small conductors is bounded by a divisor sum. -/
theorem interval_of_dimension {q H : ℕ} [NeZero q] [NeZero H] {X b : ℝ}
    (hb : 0≤b) (hlarge : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [Nontrivial E] (τ : Representation ℂ (SL q) E), Unitary τ →
      Irreducible τ → X < (64:ℝ)^64*(Module.finrank ℂ E:ℝ)^2 →
      ‖operator τ (sigma H q)‖≤b)
    {ι : Type*} (S : Finset ι) (w l r : ι → ℝ)
    (hi : ∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) (hX : 0≤X) :
    let v := intervalTest q S w l r
    ‖operator (permRep q) (sigma H q) v‖ ≤ b*‖v‖+
      (q.divisors.card:ℝ)*(Real.sqrt (Nat.card (Line q):ℝ)*((∑ i ∈ S, |w i|)*(2*X/q))) := by
  classical
  dsimp only
  let ρ := permRep q
  let K := divisorKernel q
  let s : Finset (↥q.divisors) := univ.filter fun i => (i.val:ℝ)≤X
  let A := highSpace ρ K s
  let v := intervalTest q S w l r
  let F := operator ρ (sigma H q)
  let B := Real.sqrt (Nat.card (Line q):ℝ)*((∑ i ∈ S, |w i|)*(2*X/q))
  have hB : 0≤B := by dsimp [B]; positivity
  have hK (i : ↥q.divisors) : (K i).Normal := MonoidHom.normal_ker _
  have hu := permRep_unitary q
  have hhigh : ‖F (A.starProjection v)‖ ≤ b*‖A.starProjection v‖ := by
    apply fourier_bound_highSpace_of_all ρ hu K hK s _ hb _ (A.starProjection_apply_mem v)
    intro P _ _ _ _ τ hunit hir hdetect
    apply hlarge τ hunit hir
    obtain ⟨d,hd,hdim,hkill⟩ := Conductor.exists_conductor_power q τ hir 1
    have hdim' : (d:ℝ) ≤ (64:ℝ)^64*(Module.finrank ℂ P:ℝ)^2 := by
      exact_mod_cast (by simpa only [pow_one,show 8^(1+1)=64 by decide] using hdim :
        d ≤ (64:ℕ)^64*Module.finrank ℂ P^2)
    by_contra! hsmall
    let i : ↥q.divisors := ⟨d,Nat.mem_divisors.mpr ⟨hd,NeZero.ne q⟩⟩
    have his : i∈s := mem_filter.mpr ⟨mem_univ _,hdim'.trans hsmall⟩
    obtain ⟨g,hg,hmove⟩ := hdetect i his
    exact hmove (hkill g hg)
  have hlow : ‖v-A.starProjection v‖ ≤ (q.divisors.card:ℝ)*B := by
    apply (distance_highSpace ρ hu K hK s v).trans
    calc
      _ ≤ ∑ _i ∈ s, B := by
        apply sum_le_sum
        intro i his
        have hd := Nat.dvd_of_mem_divisors i.property
        letI : NeZero i.val := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
        change ‖(fixedSpace (permRep q) (DenseGroup.reduction hd).ker).starProjection v‖ ≤ _
        rw [projection_eq_low]
        apply (low_test_norm hd S w l r hi).trans
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_filter.mp his).2 (by norm_num)) (by positivity))
          (sum_nonneg fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)
      _ = (s.card:ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast (s.card_le_univ.trans_eq (by simp))
  have hμ := SpectralShortWalk.sigma_probability H q
  change ‖F v‖ ≤ b*‖v‖ + (q.divisors.card:ℝ)*B
  calc
    _ = ‖F (A.starProjection v)+F (v-A.starProjection v)‖ := by rw [←map_add,add_sub_cancel]
    _ ≤ ‖F (A.starProjection v)‖+‖F (v-A.starProjection v)‖ := norm_add_le _ _
    _ ≤ b*‖A.starProjection v‖+‖v-A.starProjection v‖ := add_le_add hhigh
      (empirical_contraction ρ hu (sigma H q) hμ.1 hμ.2 _)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (A.norm_starProjection_apply_le _) hb) hlow

end
end Dedekind.ProjectiveAction
