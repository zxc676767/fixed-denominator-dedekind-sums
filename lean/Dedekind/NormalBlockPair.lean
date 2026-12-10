import Dedekind.NormalGenerationPrime
import Dedekind.NormalWordDefect
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! # Separating a prime-power coordinate from a group of coprime exponent -/

open scoped Classical Pointwise
namespace Dedekind.NormalGeneration
open Nonsplit (SL upper upperElement)
open DenseGroup (U V)

private theorem upper_noncentral {p : ℕ} {a : ZMod p} (ha : a≠0) : U p a∉Subgroup.center (SL p) := by
  intro h
  have hh := (Subgroup.mem_center_iff.mp h) (V p 1)
  have he := congrArg (fun g : SL p => g 0 0) hh
  apply ha
  have hval : (1:ZMod p)=1+a := by
    simpa [U,V,upper,upperElement,Matrix.mul_apply,Fin.sum_univ_two] using he
  linear_combination -hval

private theorem reduce_upper_one {p e : ℕ} (he : 0<e) :
    DenseGroup.reduction (dvd_pow_self p he.ne') (U (p^e) 1)=U p 1 := by
  apply Subtype.ext
  change (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)).mapMatrix
    (upper (1:ZMod (p^e)))=upper (1:ZMod p)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,RingHom.mapMatrix_apply]
  all_goals exact map_one (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p))

/-- Once both individual projections are onto, the joint projection is
onto in 141 letters. The exponent annihilating the other group can be
arbitrarily large, and does not enter this word length. -/
theorem independent {G B : Type*} [Group G] [Group B] {p e : ℕ}
    (hp : Nat.Prime p) (h7 : 7≤p) (he : 0<e) (π : G→*SL (p^e)) (ψ : G→*B)
    (P : Set G) (h1 : 1∈P) (hs : P⁻¹=P)
    (hπ : ∀ t : SL (p^e), ∃ z∈P,π z=t) (hψ : ∀ b : B, ∃ z∈P,ψ z=b)
    (N : ℕ) (hN : ¬p∣N) (kill : ∀ b : B,b^N=1) (t : SL (p^e)) (b : B) :
    ∃ z∈P^141,π z=t ∧ ψ z=b := by
  let C := Subgroup.center (SL p)
  let red := DenseGroup.reduction (dvd_pow_self p he.ne')
  let σ := (QuotientGroup.mk' C).comp (red.comp π)
  obtain ⟨u,hu,huπ⟩ := hπ (U (p^e) 1)
  have hw : (σ u)^N≠1 := by
    change ((QuotientGroup.mk' C) (red (π u)))^N≠1
    rw [huπ,show red (U (p^e) 1)=U p 1 from reduce_upper_one he,←map_pow,
      Conductor.upper_pow_param,one_mul]
    intro h
    exact upper_noncentral (fun heq => hN ((ZMod.natCast_eq_zero_iff N p).mp heq))
      ((QuotientGroup.eq_one_iff _).mp h)
  obtain ⟨x,hx,hxB,hxσ⟩ := NormalWord.short_defect σ ψ P h1 hs hψ N kill ⟨u,hu,hw⟩
  have hnc : red (π x)∉C := fun h => hxσ ((QuotientGroup.eq_one_iff _).mpr h)
  obtain ⟨v,hv,hvB⟩ := hψ b
  obtain ⟨z,hz,hzπ,hzB⟩ := NormalWord.realize π ψ P h1 hs x hx hxB hπ 28 _
    (prime_power hp h7 he (π x) hnc (t*(π v)⁻¹))
  refine ⟨z*v,?_,?_,by simp [hzB,hvB]⟩
  · exact (pow_succ P 140).symm ▸ Set.mul_mem_mul hz hv
  · rw [map_mul,hzπ]; group

end Dedekind.NormalGeneration
