import Dedekind.SmoothMixedDepthKernel

/-! # One unrestricted shallow coordinate alongside the deep prime powers -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.SmoothDepth
open DeepLift
open DenseGroup (reduction)
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A single input statement about the actual principal kernel, with its
divisibility witnesses kept internal for transport between equal moduli. -/
def HasKernel {M : ℕ} (P : Set (Nonsplit.SL M)) (a X : ℕ) : Prop :=
  ∃ ha : a∣X, ∃ hX : X∣M, (reduction ha).ker.carrier ⊆ reduction hX '' P

theorem anchor_kernel {M L S a : ℕ} [NeZero M] (hL : 0<L) (hS : 0<S)
    (p n : ι→ℕ) (hp : ∀i,Nat.Prime (p i)) (hi : Function.Injective p)
    (hdeep : ∀i,8*L≤n i) (hcop : S.Coprime (modulus p n))
    (hM : S*modulus p n∣M) (ha : a∣modulus p (fun i => n i/L))
    (P : Set (Nonsplit.SL M)) (hs : P⁻¹=P)
    (hk : HasKernel P a (S*modulus p (fun i => n i/L))) :
    ∃ R k : ℕ, ∃ hR : R∣M, ∃ hkR : k∣R, k∣a ∧ S*modulus p n≤R*a^(8*L) ∧
      (reduction hkR).ker.carrier ⊆ reduction hR '' (P^(9^(12*L))) := by
  let p' : Option ι→ℕ := fun x => x.elim S p
  let n' : Option ι→ℕ := fun x => x.elim 1 n
  let h : Option ι→ℕ := fun x => x.elim 0 (fun i => a.factorization (p i))
  obtain ⟨hh,haProd⟩ := divisor_depths p (fun i => n i/L) hp hi ha
  have hc1 : cut L 1=1 := by simp [cut,show ¬8*L≤1 by omega]
  have hfull : modulus p' n'=S*modulus p n := by simp [modulus,Fintype.prod_option,p',n']
  have hlevel : modulus p' h=a := by simpa [modulus,Fintype.prod_option,p',h] using haProd
  have hcoarse : modulus p' (fun i => cut L (n' i))=S*modulus p (fun i => n i/L) := by
    simp only [modulus,Fintype.prod_option,p',n',Option.elim_none,Option.elim_some,hc1,pow_one]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [cut,if_pos (hdeep i)]
  have hpos (i : Option ι) : 0<p' i := by cases i with | none => exact hS | some i => exact (hp i).pos
  have hpr (i : Option ι) : cut L (n' i)≠n' i → Nat.Prime (p' i) := by
    cases i with
    | none => exact fun h => (h hc1).elim
    | some i => exact fun _ => hp i
  have hlow (i : Option ι) : h i≤cut L (n' i) := by
    cases i with
    | none => exact Nat.zero_le _
    | some i =>
      change a.factorization (p i)≤cut L (n i)
      simpa only [cut,if_pos (hdeep i)] using hh i
  have hc : CoprimeFactors p' n' := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        simpa only [p',n',Option.elim_none,Option.elim_some,pow_one] using
          hcop.coprime_dvd_right (dvd_prod_of_mem (fun i => p i^n i) (mem_univ j))
    | some i =>
      cases j with
      | none =>
        simpa only [p',n',Option.elim_none,Option.elim_some,pow_one] using
          (hcop.coprime_dvd_right (dvd_prod_of_mem (fun i => p i^n i) (mem_univ i))).symm
      | some j =>
        exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun he => hij (congrArg some (hi he)))
  have hM' : modulus p' n'∣M := hfull ▸ hM
  have hk' : HasKernel P (modulus p' h) (modulus p' (fun i => cut L (n' i))) := by
    rw [hlevel,hcoarse]
    exact hk
  obtain ⟨_,_,hinc⟩ := hk'
  have hout := retained_kernel hL p' n' h hpos hpr hlow hc hM' P hs hinc
  simpa only [hfull,hlevel] using hout

end
end Dedekind.SmoothDepth
