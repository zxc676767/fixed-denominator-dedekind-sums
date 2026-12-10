import Dedekind.SquarefreeSmoothLayout
import Dedekind.SquarefreeAnchoredCRT

/-! # A large congruence kernel in a bounded power at every smooth modulus -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open DenseGroup (reduction)
open CoarseWalk (shortWalk empirical)
open ProjectedWalk (doubles)

noncomputable section

def smoothLength (L : ℕ) := anchoredLength L*9^(12*L)
def smoothLossExponent (L : ℕ) := ((L+1)*(8*L))*L+8*L

/-- A heavy translate in the actual walk on `SL₂(Z/q)` gives a principal
kernel at a large divisor of `q`. All prime multiplicities are unrestricted. -/
theorem smooth_kernel {q H L : ℕ} [NeZero q] [NeZero H] (hL : 0<L) (hsize : q^4≤H^L)
    (hsmall : ∀ p∈q.primeFactors,p^(32*L)≤H) (n : ℕ) (A : Finset (SL q)) (g : SL q)
    {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A:Set (SL q)))
    (hmass : C⁻¹≤∑ x∈({g}*A:Finset _),doubles (empirical (shortWalk H q)) n x) :
    ∃ R k : ℕ,∃ hR : R∣q,∃ hk : k∣R, (k:ℝ)≤blockCost q C ∧
      (q:ℝ)≤(6:ℝ)^(8*L)*(R:ℝ)*(blockCost q C)^(smoothLossExponent L) ∧
      (reduction hk).ker.carrier ⊆ reduction hR '' ((A:Set (SL q))^(smoothLength L)) := by
  let X := SmoothLayout.coarse L q
  let Y := SmoothLayout.full L q
  letI : NeZero X := ⟨(SmoothLayout.coarse_pos L q).ne'⟩
  obtain ⟨D,hDp,hcop,hprod,hqbudget,hc,hb,h₂,h₃,hpair,hDX,hX⟩ := SmoothLayout.actual (NeZero.pos q) hL hsize hsmall
  have hXD : X∣Y := SmoothLayout.coarse_dvd L q
  have hpX := (Nat.mul_dvd_mul_left (∏ i,D i) hXD).trans hprod
  have hcX (i : Fin L) := (hc.coprime_dvd_left (dvd_prod_of_mem D (mem_univ i))).coprime_dvd_right hXD
  obtain ⟨S,a,hSD,hSp,ha,haB,hSDsize,hker⟩ := anchored_kernel (X:=X) D hpX hDp hcop hcX hb h₂ h₃ H n hpair hDX hX A g hC hA hmass
  simp only [Fintype.card_fin] at hSDsize hker
  let P := (A:Set (SL q))^(anchoredLength L)
  have hP : P⁻¹=P := by dsimp [P]; rw [←inv_pow,hA.inv_eq_self]
  have hSM := (Nat.mul_dvd_mul_right hSD Y).trans hprod
  obtain ⟨R,k,hR,hk,hka,hRsize,hcap⟩ := SmoothDepth.anchor_kernel hL hSp
    (SmoothLayout.base (L:=L) (q:=q)) SmoothLayout.exponent SmoothLayout.prime_base Subtype.val_injective
    SmoothLayout.deep_exponent (hc.coprime_dvd_left hSD) hSM ha P hP hker
  have hap := Nat.pos_of_dvd_of_pos ha (SmoothLayout.coarse_pos L q)
  have hB : 0≤blockCost q C := by dsimp [blockCost]; positivity
  refine ⟨R,k,hR,hk,(Nat.cast_le.mpr (Nat.le_of_dvd hap hka)).trans haB,?_,?_⟩
  · let T := ((L+1)*(8*L))*L
    let B := blockCost q C
    have hqReal : (q:ℝ)≤(6:ℝ)^(8*L)*(((∏ i,D i:ℕ):ℝ)*(Y:ℝ)) := by exact_mod_cast hqbudget
    have hRr : (S:ℝ)*(Y:ℝ)≤(R:ℝ)*(a:ℝ)^(8*L) := by exact_mod_cast hRsize
    calc
      _ ≤ (6:ℝ)^(8*L)*(((S:ℝ)*B^T)*(Y:ℝ)) := hqReal.trans (by gcongr)
      _ = (6:ℝ)^(8*L)*(((S:ℝ)*(Y:ℝ))*B^T) := by ring
      _ ≤ (6:ℝ)^(8*L)*(((R:ℝ)*(a:ℝ)^(8*L))*B^T) := by gcongr
      _ ≤ (6:ℝ)^(8*L)*(((R:ℝ)*B^(8*L))*B^T) := by gcongr
      _ = _ := by dsimp [smoothLossExponent,T,B]; rw [pow_add]; ring
  · simpa only [P,smoothLength,pow_mul] using hcap

end
end Dedekind.BlockGrowth
