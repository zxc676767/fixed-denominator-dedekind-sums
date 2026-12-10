import Dedekind.SquarefreeAnchoredKernel
import Dedekind.SmoothMixedDepthAnchor

/-! # A principal kernel on the product of the retained shallow and deep coarse factors -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

open Nonsplit (SL slCRT)
open DenseGroup (reduction)
open PrimeConductorReduction (reduction_comp)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Repackage the simultaneous coordinate prescription as an actual congruence
kernel, retaining a single numerical budget for all discarded shallow factors. -/
theorem anchored_kernel {M X L : ℕ} [NeZero M] [NeZero X]
    (D : ι→ℕ) (hprod : (∏ i,D i)*X∣M) (hp : ∀ i,0<D i)
    (hc : Pairwise (fun i j => (D i).Coprime (D j))) (hcX : ∀ i,(D i).Coprime X)
    (hb : ∀ i,SquarefreeBlocks.bounded L (D i)) (h₂ : ∀ i,Nat.Coprime 2 (D i)) (h₃ : ∀ i,Nat.Coprime 3 (D i))
    (H k : ℕ) [NeZero H] (hpair : ∀ i j,D i*D j≤H) (hDX : ∀ i,D i*X≤H) (hX : X≤H)
    (A : Finset (SL M)) (g : SL M) {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A:Set (SL M)))
    (hmass : C⁻¹≤∑ x∈({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    ∃ S a : ℕ,S∣(∏ i,D i) ∧ 0<S ∧ a∣X ∧ (a:ℝ)≤blockCost M C ∧
      ((∏ i,D i:ℕ):ℝ)≤(S:ℝ)*(blockCost M C)^(((Fintype.card ι+1)*L)*Fintype.card ι) ∧
      SmoothDepth.HasKernel ((A:Set (SL M))^(anchoredLength (Fintype.card ι))) a (S*X) := by
  have hXM := (dvd_mul_left X (∏ i,D i)).trans hprod
  have hd (i : ι) := ((dvd_prod_of_mem D (mem_univ i)).trans (dvd_mul_right (∏ i,D i) X)).trans hprod
  obtain ⟨E,hEM,hED,hEp,hsize,a,ha,hab,hw⟩ := anchored_levels hXM D hp hd hc hcX hb h₂ h₃ H k hpair hDX hX A g hC hA hmass
  let S := ∏ i,E i
  have hS : 0<S := prod_pos (fun i _ => hEp i)
  have hdS : S∣(∏ i,D i) := prod_dvd_prod_of_dvd E D (fun i _ => hED i)
  have hSX : S.Coprime X := Nat.coprime_prod_left_iff.mpr (fun i _ => (hcX i).coprime_dvd_left (hED i))
  have hSM : S*X∣M := (mul_dvd_mul_right hdS X).trans hprod
  have hcop : Pairwise (fun i j => (E i).Coprime (E j)) := fun i j hij =>
    ((hc hij).coprime_dvd_left (hED i)).coprime_dvd_right (hED j)
  letI : NeZero S := ⟨hS.ne'⟩
  letI : NeZero (S*X) := ⟨(Nat.mul_pos hS (NeZero.pos X)).ne'⟩
  let hES (i : ι) := dvd_prod_of_mem E (mem_univ i)
  let hL := dvd_mul_right S X
  let hR := dvd_mul_left X S
  refine ⟨S,a,hdS,hS,ha,hab,?_,ha.trans hR,hSM,?_⟩
  · simpa only [Nat.cast_prod,prod_mul_distrib,prod_const,card_univ,←pow_mul,S] using
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg (D i)) (fun i _ => hsize i)
  · intro z hz
    have hz₀ : reduction ha (reduction hR z)=1 := (reduction_comp ha hR z).trans hz
    obtain ⟨y,hy,hyX,hyE⟩ := hw (reduction hR z) hz₀ (fun i => reduction (hES i) (reduction hL z))
    refine ⟨y,hy,?_⟩
    apply (slCRT hSX).injective
    apply Prod.ext
    · rw [crt_left,crt_left]
      apply (Conductor.finiteSLCRT E hcop).injective
      funext i
      rw [SmoothDepth.crt_at,SmoothDepth.crt_at,reduction_comp,reduction_comp]
      exact hyE i
    · rw [crt_right,crt_right,reduction_comp]
      exact hyX

end
end Dedekind.BlockGrowth
