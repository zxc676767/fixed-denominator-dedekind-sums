import Dedekind.SquarefreeCosetFibers
import Dedekind.SLCardinality

/-! # Independent surjective projections among distinct odd prime special linear groups -/

open Finset
open scoped Classical BigOperators

namespace Dedekind.SquarefreeCoset

open Nonsplit Conductor FlatteningEscape

noncomputable section

/-- An exponent clearing all smaller odd prime factors, coprime to `p`. -/
def clearing (p : ℕ) := (p-1).factorial^4

theorem clearing_nonzero (p : ℕ) [Fact p.Prime] : (clearing p:ZMod p)≠0 := by
  have hp := (Fact.out : p.Prime)
  exact fun h => hp.coprime_iff_not_dvd.mp ((hp.coprime_factorial_of_lt (show p-1<p by have := hp.pos; omega)).pow_right 4)
    ((ZMod.natCast_eq_zero_iff ..).mp h)

/-- Raising to this exponent gives the identity in `SL₂` at every smaller odd prime. -/
theorem clears_smaller {l p : ℕ} [Fact l.Prime] [Fact p.Prime] (hl : 3≤l) (hlt : l<p) (g : SL l) :
    g^clearing p=1 := by
  have hlOdd := (Fact.out : l.Prime).odd_of_ne_two (by omega)
  have hpOdd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hlOdd
  obtain ⟨r,hr⟩ := hpOdd
  have hplus : l+1≤p-1 := by omega
  let f := (p-1).factorial
  have ha : (l-1)∣f := Nat.dvd_factorial (by omega) (by omega)
  have hb : l∣f := Nat.dvd_factorial (by omega) (by omega)
  have hc : (l+1)∣f := Nat.dvd_factorial (by omega) hplus
  have order : Nat.card (GL (Fin 2) (ZMod l))=(l-1)*(l+1)*((l-1)*l) := by
    rw [Matrix.card_GL_field,ZMod.card,Fin.prod_univ_two]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one]
    have h₁ : l^2-1=(l-1)*(l+1) := by
      obtain ⟨c,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l≠0)
      rw [he,show (c+1)^2=c*((c+1)+1)+1 by ring]
      simp
    have h₂ : l^2-l=(l-1)*l := by rw [Nat.sub_mul,one_mul,pow_two]
    rw [h₁,h₂]
  have hdiv : Nat.card (GL (Fin 2) (ZMod l)) ∣ clearing p := by
    rw [order,show clearing p=(f*f)*(f*f) by dsimp [clearing,f]; ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul ha hc) (Nat.mul_dvd_mul ha hb)
  obtain ⟨c,hc'⟩ := hdiv
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [map_pow,map_one,hc',pow_mul,pow_card_eq_one',one_pow]

private theorem lower_power (p : ℕ) (t : ZMod p) (k : ℕ) : (lowerElement p t)^k=lowerElement p (t*k) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,mul_zero]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [lowerElement]
  | succ k ih => rw [pow_succ,ih,lower_add,Nat.cast_succ,mul_add,mul_one]

private theorem contains_shears {p : ℕ} [Fact p.Prime] (S : Subgroup (SL p))
    (hU : ∀ x,upperElement p x∈S) (hV : ∀ x,lowerElement p x∈S) : S=⊤ := by
  by_contra h
  have he := upper_containing_triangular S h hU (lowerElement p 1) (hV 1)
  exact one_ne_zero (show (1:ZMod p)=0 from he)

variable {ι : Type*} [Fintype ι] (p : ι→ℕ) [∀ i,Fact (p i).Prime]

abbrev evaluation (i : ι) : Groups p →* SL (p i) := Pi.evalMonoidHom (fun j => SL (p j)) i

private def quiet (S : Subgroup (Groups p)) (I : Finset ι) (m : ℕ) : Subgroup (Groups p) where
  carrier := {u | u∈S ∧ ∀ j∈I,p j ≤ m → u j=1}
  one_mem' := ⟨S.one_mem,fun _ _ _ => rfl⟩
  mul_mem' := fun ha hb => ⟨S.mul_mem ha.1 hb.1,fun j hj hm => by simp [ha.2 j hj hm,hb.2 j hj hm]⟩
  inv_mem' := fun ha => ⟨S.inv_mem ha.1,fun j hj hm => by simp [ha.2 j hj hm]⟩

omit [Fintype ι] in
private theorem fresh_factor (hodd : ∀ j,3≤p j) (S : Subgroup (Groups p)) (I : Finset ι) {m : ℕ} {i : ι}
    (hi : p i=m+1) (hfull : S.map (evaluation p i)=⊤) :
    (quiet p S I m).map (evaluation p i)=⊤ := by
  let C := clearing (p i)
  have hC : (C:ZMod (p i))≠0 := clearing_nonzero _
  have lift (g : SL (p i)) : ∃ u∈S, u i=g := by
    have hg : g∈S.map (evaluation p i) := hfull ▸ Subgroup.mem_top g
    exact hg
  have hq {u : Groups p} (hu : u∈S) : u^C∈quiet p S I m :=
    ⟨S.pow_mem hu C,fun j _ hj => by
      change (u j)^C=1
      exact clears_smaller (hodd j) (by omega : p j<p i) (u j)⟩
  apply contains_shears
  · intro t
    obtain ⟨u,hu,he⟩ := lift (upperElement (p i) (t/(C:ZMod (p i))))
    refine ⟨u^C,hq hu,?_⟩
    change (u i)^C=_
    rw [he,upper_pow_param,div_mul_cancel₀ _ hC]
  · intro t
    obtain ⟨u,hu,he⟩ := lift (lowerElement (p i) (t/(C:ZMod (p i))))
    refine ⟨u^C,hq hu,?_⟩
    change (u i)^C=_
    rw [he,lower_power,div_mul_cancel₀ _ hC]

omit [Fintype ι] in
/-- Surjective projections at different odd primes can be prescribed independently,
even if all remaining coordinates of the same subgroup are unconstrained. -/
theorem interpolate (hodd : ∀ j,3≤p j) (hinj : Function.Injective p) (S : Subgroup (Groups p))
    (I : Finset ι) (hI : ∀ i∈I,S.map (evaluation p i)=⊤) (v : Groups p) :
    ∃ u∈S, ∀ i∈I,u i=v i := by
  have step (m : ℕ) : ∃ u∈S, ∀ i∈I,p i ≤ m → u i=v i := by
    induction m with
    | zero => exact ⟨1,S.one_mem,fun i _ hi => by have := hodd i; omega⟩
    | succ m ih =>
      obtain ⟨u,hu,hold⟩ := ih
      by_cases hex : ∃ i∈I,p i=m+1
      · obtain ⟨i,hi,hpi⟩ := hex
        have hfull := fresh_factor p hodd S I hpi (hI i hi)
        have hv : v i*(u i)⁻¹∈(quiet p S I m).map (evaluation p i) := hfull ▸ Subgroup.mem_top _
        obtain ⟨w,hw,he⟩ := hv
        change w i=v i*(u i)⁻¹ at he
        refine ⟨w*u,S.mul_mem hw.1 hu,?_⟩
        intro j hj hjp
        by_cases hji : j=i
        · subst j; simp [he]
        · have hn : p j≠p i := fun h => hji (hinj h)
          have hsmall : p j ≤ m := by omega
          simp [hw.2 j hj hsmall,hold j hj hsmall]
      · refine ⟨u,hu,fun j hj hjp => hold j hj ?_⟩
        have hn : p j≠m+1 := fun h => hex ⟨j,hj,h⟩
        omega
  obtain ⟨u,hu,he⟩ := step (∑ i∈I,p i)
  exact ⟨u,hu,fun i hi => he i hi (single_le_sum (fun _ _ => Nat.zero_le _) hi)⟩

/-- The subgroup index is at most the cube of the product of the primes
where the coordinate projection fails to be surjective. -/
theorem index_le_bad_cube (hodd : ∀ j,3≤p j) (hinj : Function.Injective p) (S : Subgroup (Groups p))
    (I : Finset ι) (hI : ∀ i∈I,S.map (evaluation p i)=⊤) :
    S.index ≤ (∏ j : {i // i∉I},p j.val)^3 := by
  let B := {i : ι // i∉I}
  let extend (w : ∀ j : B,SL (p j.val)) : Groups p := fun i => if hi : i∈I then 1 else w ⟨i,hi⟩
  let f (w : ∀ j : B,SL (p j.val)) : Groups p ⧸ S := QuotientGroup.mk (extend w)
  have hs : Function.Surjective f := by
    intro z
    induction z using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨u,hu,he⟩ := interpolate p hodd hinj S I hI g
      let w : ∀ j : B,SL (p j.val) := fun j => g j.val*(u j.val)⁻¹
      refine ⟨w,?_⟩
      have hh : extend w=g*u⁻¹ := by
        funext i
        by_cases hi : i∈I
        · change (if h : i∈I then (1:SL (p i)) else w ⟨i,h⟩)=g i*(u i)⁻¹
          rw [dif_pos hi,he i hi,mul_inv_cancel]
        · change (if h : i∈I then (1:SL (p i)) else w ⟨i,h⟩)=g i*(u i)⁻¹
          rw [dif_neg hi]
      change QuotientGroup.mk (extend w)=QuotientGroup.mk g
      rw [hh,QuotientGroup.eq]
      simpa [mul_assoc] using hu
  calc
    _ = Nat.card (Groups p ⧸ S) := S.index_eq_card
    _ ≤ Nat.card (∀ j : B,SL (p j.val)) := Nat.card_le_card_of_surjective f hs
    _ = ∏ j : B,Nat.card (SL (p j.val)) := Nat.card_pi
    _ ≤ ∏ j : B,(p j.val)^3 := prod_le_prod' (fun j _ => SLCardinality.sl_card_upper _ (Fact.out : (p j.val).Prime).pos)
    _ = _ := by rw [Finset.prod_pow]

end
end Dedekind.SquarefreeCoset
