import Dedekind.NormalSmallBlock
import Dedekind.NormalCongruencePower

/-! # Bounded joint lifting past smaller residue characteristics -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.NormalGeneration
open Nonsplit (SL)
open SquarefreeCoset (clearing)
noncomputable section

/-- Every exponent in the factorization of the other modulus is allowed.
The clearing exponent is used to rule out a homomorphism, and does not
contribute to the length of the resulting joint group word. -/
theorem clears_modulus {p d : ℕ} [Fact p.Prime] (h7 : 7≤p) (hd : 0<d)
    (hsmall : ∀ l∈d.primeFactors,l<p) (g : SL d) : g^(clearing p*d)=1 := by
  let f := fun i : d.primeFactors => i.val^d.factorization i.val
  have hpr (i : d.primeFactors) : Nat.Prime i.val := Nat.prime_of_mem_primeFactors i.property
  have he (i : d.primeFactors) : 0<d.factorization i.val :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp i.property)
  have hc : Pairwise fun i j => (f i).Coprime (f j) := by
    intro i j h
    exact (((Nat.coprime_primes (hpr i) (hpr j)).mpr (fun hh => h (Subtype.ext hh))).pow_left _).pow_right _
  have hprod : (∏ i,f i)=d := by
    exact (Finset.prod_coe_sort d.primeFactors (fun l => l^d.factorization l)).trans
      (Nat.factorization_prod_pow_eq_self hd.ne')
  have hkill (v : SL (∏ i,f i)) : v^(clearing p*d)=1 := by
    let E := Conductor.finiteSLCRT f hc
    apply E.injective
    rw [map_pow,map_one]
    funext i
    letI : Fact i.val.Prime := ⟨hpr i⟩
    let w := (E v) i
    have hlow : (DenseGroup.reduction (dvd_pow_self i.val (he i).ne') w)^clearing p=1 :=
      clears_prime h7 (hsmall i.val i.property) _
    have hfull := kill_lift (hpr i).pos (he i) w (clearing p) hlow
    have hdiv : f i∣d := by rw [←hprod]; exact dvd_prod_of_mem f (mem_univ i)
    obtain ⟨t,ht⟩ := hdiv
    change w^(clearing p*d)=1
    rw [show clearing p*d=(clearing p*f i)*t by rw [ht,mul_assoc],pow_mul,hfull,one_pow]
  exact (congrArg (fun m => ∀ v : SL m,v^(clearing p*d)=1) hprod).mp hkill g

/-- A true large prime-power coordinate separates from any subgroup of
the entire smaller-prime block in at most 141 letters. -/
theorem independent_mixed {G : Type*} [Group G] {d p e : ℕ} (hp : Nat.Prime p) (h7 : 7≤p)
    (he : 0<e) (hd : 0<d) (hsmall : ∀ l∈d.primeFactors,l<p) (B : Subgroup (SL d))
    (π : G→*SL (p^e)) (ψ : G→*B) (P : Set G) (h1 : 1∈P) (hs : P⁻¹=P)
    (hπ : ∀ t : SL (p^e), ∃ z∈P,π z=t) (hψ : ∀ b : B, ∃ z∈P,ψ z=b)
    (t : SL (p^e)) (b : B) : ∃ z∈P^141,π z=t ∧ ψ z=b := by
  letI : Fact p.Prime := ⟨hp⟩
  apply independent hp h7 he π ψ P h1 hs hπ hψ (clearing p*d) _ _ t b
  · intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact SquarefreeCoset.clearing_nonzero p ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    · exact (hsmall p (Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩)).false
  · exact fun u => Subtype.ext (clears_modulus h7 hd hsmall u.val)

end
end Dedekind.NormalGeneration
