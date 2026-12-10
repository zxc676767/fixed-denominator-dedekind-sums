import Dedekind.SmoothMixedDepthModulus

/-! # Numerically controlled full-modulus images of a coarse congruence kernel -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.SmoothDepth
open DeepLift
open DenseGroup (reduction)
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem retained_kernel {L M : ℕ} [NeZero M] (hL : 0<L) (p n h : ι→ℕ)
    (hp : ∀i,0<p i) (hpr : ∀i,cut L (n i)≠n i → Nat.Prime (p i))
    (hh : ∀i,h i≤cut L (n i)) (hc : CoprimeFactors p n) (hM : modulus p n∣M)
    (P : Set (Nonsplit.SL M)) (hP : P⁻¹=P)
    (hk : (originalRed p hh).ker.carrier ⊆ reduction ((modulus_dvd p (fun i => cut_le L (n i))).trans hM) '' P) :
    ∃ R k : ℕ, ∃ hr : R∣M, ∃ hkR : k∣R, k∣modulus p h ∧ modulus p n≤R*(modulus p h)^(8*L) ∧
      (reduction hkR).ker.carrier ⊆ reduction hr '' (P^(9^(12*L))) := by
  let s := fun i => cut L (n i)
  have hs (i : ι) : s i≤n i := cut_le L (n i)
  let S := reduction hM '' P
  have hS : S⁻¹=S := by change (_ '' P)⁻¹=_; rw [←Set.image_inv,hP]
  have hKs : (originalRed p hh).ker.carrier ⊆ originalRed p hs '' S := by
    intro t ht
    obtain ⟨v,hv,he⟩ := hk ht
    exact ⟨reduction hM v,⟨v,hv,rfl⟩,(PrimeConductorReduction.reduction_comp _ hM v).trans he⟩
  let I := fun i => good L (n i) (h i)
  let dR := picked_dvd I (fun i => p i^n i)
  let dk := modulus_dvd (fun i : Selected L n h => p i)
    (fun i : Selected L n h => (hh i).trans (cut_le L (n i)))
  have hcov := original_selected hL p n h hp hpr hh hc S hS hKs
  refine ⟨_,_,dR.trans hM,dk,picked_dvd I (fun i => p i^h i),retained_bound L hL p n h hp,?_⟩
  intro t ht
  obtain ⟨x,hx,he⟩ := hcov ht
  change x∈(reduction hM '' P)^(9^(12*L)) at hx
  rw [←Set.image_pow] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  exact ⟨v,hv,(PrimeConductorReduction.reduction_comp dR hM v).symm.trans he⟩

theorem divisor_depths (p s : ι→ℕ) (hp : ∀i,Nat.Prime (p i)) (hi : Function.Injective p)
    {a : ℕ} (ha : a∣modulus p s) :
    (∀i,a.factorization (p i)≤s i) ∧ modulus p (fun i => a.factorization (p i))=a := by
  have hpos : 0 < modulus p s := prod_pos fun i _ => pow_pos (hp i).pos _
  have ha' := Nat.pos_of_dvd_of_pos ha hpos
  have hf (i : ι) : (modulus p s).factorization (p i)=s i := by
    rw [modulus,Nat.factorization_prod_apply (fun j _ => (pow_pos (hp j).pos _).ne')]
    rw [Finset.sum_eq_single i]
    · exact Nat.factorization_pow_self (hp i)
    · intro j _ hji
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      exact hji (hi ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp ((hp i).dvd_of_dvd_pow hdiv)).symm)
    · simp
  constructor
  · intro i
    exact ((Nat.factorization_le_iff_dvd ha'.ne' hpos.ne').mpr ha (p i)).trans_eq (hf i)
  · have hsub : a.primeFactors⊆univ.image p := by
      intro v hv
      have hprime := Nat.prime_of_mem_primeFactors hv
      obtain ⟨i,_,hdiv⟩ := (hprime.prime.dvd_finset_prod_iff _).mp ((Nat.dvd_of_mem_primeFactors hv).trans ha)
      exact mem_image.mpr ⟨i,mem_univ _,((Nat.prime_dvd_prime_iff_eq hprime (hp i)).mp
        (hprime.dvd_of_dvd_pow hdiv)).symm⟩
    calc
      _ = ∏ t∈univ.image p,t^a.factorization t := (Finset.prod_image hi.injOn).symm
      _ = ∏ t∈a.primeFactors,t^a.factorization t := by
        symm
        apply Finset.prod_subset hsub
        intro t _ ht
        rw [show a.factorization t=0 from Finsupp.notMem_support_iff.mp ht,Nat.pow_zero]
      _ = a := Nat.factorization_prod_pow_eq_self ha'.ne'

end
end Dedekind.SmoothDepth
