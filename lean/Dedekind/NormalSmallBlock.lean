import Dedekind.NormalBlockPair
import Dedekind.SquarefreeSubdirect
import Dedekind.ConductorMixed

/-! # A large prime-power coordinate paired with a smooth squarefree block -/

open Finset
open scoped Classical MatrixGroups Pointwise
namespace Dedekind.NormalGeneration
open Nonsplit (SL)
open SquarefreeCoset (clearing)
noncomputable section

theorem clears_prime {l p : ℕ} [Fact l.Prime] [Fact p.Prime] (h7 : 7≤p) (hlt : l<p)
    (g : SL l) : g^clearing p=1 := by
  by_cases h : 3≤l
  · exact SquarefreeCoset.clears_smaller h hlt g
  have he : l=2 := by have hh := (Fact.out : l.Prime).two_le; omega
  subst l
  have hcard : Nat.card (GL (Fin 2) (ZMod 2))=6 := by
    rw [Matrix.card_GL_field,ZMod.card,Fin.prod_univ_two]
    decide
  have hd : Nat.card (GL (Fin 2) (ZMod 2))∣clearing p := by
    rw [hcard]
    exact (Nat.dvd_factorial (by decide : 0<6) (by omega : 6≤p-1)).trans
      (dvd_pow_self _ (by decide : 4≠0))
  obtain ⟨n,hn⟩ := hd
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [map_pow,map_one,hn,pow_mul,pow_card_eq_one',one_pow]

theorem clears_squarefree {p d : ℕ} [Fact p.Prime] (h7 : 7≤p) (hd : Squarefree d)
    (hsmall : ∀ l∈d.primeFactors,l<p) (g : SL d) : g^clearing p=1 := by
  let f := fun i : d.primeFactors => i.val
  have hp (i : d.primeFactors) : Nat.Prime (f i) := Nat.prime_of_mem_primeFactors i.property
  have hc : Pairwise fun i j => (f i).Coprime (f j) := by
    intro i j h
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun he => h (Subtype.ext he))
  have hprod : (∏ i,f i)=d := by
    exact (Finset.prod_coe_sort d.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hd)
  have hkill (v : SL (∏ i,f i)) : v^clearing p=1 := by
    let E := Conductor.finiteSLCRT f hc
    apply E.injective
    rw [map_pow,map_one]
    funext i
    letI : Fact (f i).Prime := ⟨hp i⟩
    exact clears_prime h7 (hsmall (f i) i.property) ((E v) i)
  exact (congrArg (fun m => ∀ v : SL m,v^clearing p=1) hprod).mp hkill g

/-- The other block may be any subgroup of its full residue group, including
the principal kernel retained by a dense-cover argument. -/
theorem independent_smaller {G : Type*} [Group G] {d p e : ℕ} (hp : Nat.Prime p) (h7 : 7≤p)
    (he : 0<e) (hd : Squarefree d) (hsmall : ∀ l∈d.primeFactors,l<p) (B : Subgroup (SL d))
    (π : G→*SL (p^e)) (ψ : G→*B) (P : Set G) (h1 : 1∈P) (hs : P⁻¹=P)
    (hπ : ∀ t : SL (p^e), ∃ z∈P,π z=t) (hψ : ∀ b : B, ∃ z∈P,ψ z=b)
    (t : SL (p^e)) (b : B) : ∃ z∈P^141,π z=t ∧ ψ z=b := by
  letI : Fact p.Prime := ⟨hp⟩
  apply independent hp h7 he π ψ P h1 hs hπ hψ (clearing p) _ _ t b
  · exact fun h => SquarefreeCoset.clearing_nonzero p ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  · exact fun u => Subtype.ext (clears_squarefree h7 hd hsmall u.val)

end
end Dedekind.NormalGeneration
