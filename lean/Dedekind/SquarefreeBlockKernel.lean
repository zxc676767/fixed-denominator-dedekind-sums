import Dedekind.SquarefreeBlockEnergy

/-! # Uniform congruence kernels in every bounded-size two-block projection -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open DenseGroup (reduction)

noncomputable section

def blockCost (M : ℕ) (C : ℝ) : ℝ :=
  ((8:ℝ)^M.primeFactors.card)^16*(64*(M.divisors.card:ℝ)*C^2)^32

/-- One and the same loss controls the exceptional level for all divisors
`d≤H` of the full modulus, simultaneously at every doubling depth. -/
theorem kernel_of_mass {M d : ℕ} [NeZero M] [NeZero d] (h : d∣M) (H k : ℕ) [NeZero H] (hd : d≤H)
    (A : Finset (SL M)) (g : SL M) {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL M)))
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    ∃ a : ℕ, ∃ ha : a∣d, (a:ℝ)≤blockCost M C ∧
      (reduction ha).ker.carrier ⊆ reduction h '' ((A:Set (SL M))^2688) := by
  let π := reduction h
  let B := A.image π
  have hAinv : A⁻¹=A := Finset.coe_injective (by simpa using hA.inv_eq_self)
  have hBinv : B⁻¹=B := by dsimp [B]; rw [←Finset.image_inv,hAinv]
  have hB : B.Nonempty := ⟨π 1,mem_image_of_mem _ hA.one_mem⟩
  have hτ : (d.divisors.card:ℝ)≤M.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne M) h)
  have hω := Finset.card_le_card (Nat.primeFactors_mono h (NeZero.ne M))
  have he := (pow_le_pow_left₀ (inv_nonneg.mpr hC.le) hmass 2).trans (heavy_projection h H k hd A g)
  have hdp : (0:ℝ)<d := Nat.cast_pos.mpr (NeZero.pos d)
  have hc : (Fintype.card (SL d):ℝ)≤ (d:ℝ)^3 := by
    exact_mod_cast (Nat.card_eq_fintype_card (α:=SL d)).symm.trans_le (SLCardinality.sl_card_upper d (NeZero.pos d))
  have hrel : (Fintype.card (SL d):ℝ)≤(B.card:ℝ)*(64*(M.divisors.card:ℝ)*C^2) := by
    change C⁻¹^2≤(B.card:ℝ)*(64*((d.divisors.card:ℝ)/(d:ℝ)^3)) at he
    field_simp [hC.ne'] at he
    apply hc.trans
    calc
      _ ≤ (B.card:ℝ)*(64*(d.divisors.card:ℝ)*C^2) := by nlinarith only [he]
      _ ≤ _ := by gcongr
  obtain ⟨a,ha,hindex,hcover⟩ := DenseGroup.dense_symmetric_kernel B hB hBinv
  have hidx : (a:ℝ)*(B.card:ℝ)^32 ≤ (Fintype.card (SL d):ℝ)^32*((8:ℝ)^M.primeFactors.card)^16 := by
    have hf := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<8) hω) 16
    exact_mod_cast hindex.trans (Nat.mul_le_mul_left _ hf)
  refine ⟨a,ha,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (pow_pos (Nat.cast_pos.mpr hB.card_pos : 0<(B.card:ℝ)) 32)).mp
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hrel 32
    rw [mul_pow] at hp
    dsimp [blockCost]
    nlinarith only [hidx,mul_le_mul_of_nonneg_right hp (show 0≤((8:ℝ)^M.primeFactors.card)^16 by positivity)]
  · simpa only [B,π,Finset.coe_image,Set.image_pow] using hcover

end
end Dedekind.BlockGrowth
