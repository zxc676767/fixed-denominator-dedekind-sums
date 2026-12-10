import Dedekind.SquarefreeCosetFibers
import Dedekind.CoarseWalk

/-! # Simultaneous escape of the actual short-translation parameters modulo squarefree divisors -/

open Finset
open scoped Classical

namespace Dedekind.SquarefreeCoset

open Nonsplit Conductor FlatteningEscape

noncomputable section

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]

def coordinateRing (hc : Pairwise (fun i j => (p i).Coprime (p j))) (i : ι) :
    ZMod (∏ j,p j) →+* ZMod (p i) :=
  (Pi.evalRingHom (fun j => ZMod (p j)) i).comp (ZMod.prodEquivPi p hc).toRingHom

def coordinateSL (hc : Pairwise (fun i j => (p i).Coprime (p j))) (i : ι) :
    SL (∏ j,p j) →* SL (p i) := Matrix.SpecialLinearGroup.map (coordinateRing p hc i)

private theorem map_word {d e : ℕ} (π : ZMod d →+* ZMod e) (x z y : ZMod d) :
    Matrix.SpecialLinearGroup.map π (word d x z y)=word e (π x) (π z) (π y) := by
  have U (t : ZMod d) : Matrix.SpecialLinearGroup.map π (upperElement d t)=upperElement e (π t) := by
    apply Subtype.ext; ext i j
    change π ((upperElement d t).val i j)=(upperElement e (π t)).val i j
    fin_cases i <;> fin_cases j
    · exact map_one π
    · rfl
    · exact map_zero π
    · exact map_one π
  have V (t : ZMod d) : Matrix.SpecialLinearGroup.map π (lowerElement d t)=lowerElement e (π t) := by
    apply Subtype.ext; ext i j
    change π ((lowerElement d t).val i j)=(lowerElement e (π t)).val i j
    fin_cases i <;> fin_cases j
    · exact map_one π
    · exact map_zero π
    · rfl
    · exact map_one π
  simp only [word,map_mul,U,V]

/-- At fixed first parameter a coset of a subgroup projecting properly at
every prime has at most `d` admissible pairs in the actual ring `ZMod d`. -/
theorem arithmetic_fibers (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : Subgroup (SL (∏ i,p i))) (hS : ∀ i, S.map (coordinateSL p hc i)≠⊤)
    (g : SL (∏ i,p i)) (x : ZMod (∏ i,p i)) :
    Nat.card { t : ZMod (∏ i,p i) × ZMod (∏ i,p i) // g⁻¹*word _ x t.1 t.2∈S } ≤ ∏ i,p i := by
  let d := ∏ i,p i
  let e := ZMod.prodEquivPi p hc
  let K (i : ι) := S.map (coordinateSL p hc i)
  let A := {t : ZMod d × ZMod d // g⁻¹*word d x t.1 t.2∈S}
  let enc (t : A) : Params p := fun i => if ∀ u, upperElement (p i) u∈K i then e t.val.2 i else e t.val.1 i
  have hm (t : A) (i : ι) : (coordinateSL p hc i g)⁻¹*word (p i) (e x i) (e t.val.1 i) (e t.val.2 i)∈K i := by
    have hh : coordinateSL p hc i (g⁻¹*word d x t.val.1 t.val.2)∈K i := ⟨_,t.property,rfl⟩
    rw [map_mul,map_inv] at hh
    have hw : coordinateSL p hc i (word d x t.val.1 t.val.2)=
        word (p i) (e x i) (e t.val.1 i) (e t.val.2 i) :=
      map_word (coordinateRing p hc i) x t.val.1 t.val.2
    rw [hw] at hh
    exact hh
  have hinj : Function.Injective enc := by
    intro t t' h
    have hh (i : ι) : e t.val.1 i=e t'.val.1 i ∧ e t.val.2 i=e t'.val.2 i :=
      local_injective (K i) (hS i) _ _ _ _ _ _ (hm t i) (hm t' i) (congrFun h i)
    exact Subtype.ext (Prod.ext (e.injective (funext fun i => (hh i).1))
      (e.injective (funext fun i => (hh i).2)))
  calc
    _ ≤ Nat.card (Params p) := Nat.card_le_card_of_injective enc hinj
    _ = _ := by simp only [Params,Nat.card_eq_fintype_card,Fintype.card_pi,ZMod.card]

private theorem val_block_inj {H d : ℕ} [NeZero H] [NeZero d] {i j : ZMod H}
    (hr : (i.val:ZMod d)=(j.val:ZMod d)) (hb : i.val/d=j.val/d) : i=j := by
  apply ZMod.val_injective H
  have hmod : i.val%d=j.val%d := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hr
  have hi := Nat.mod_add_div i.val d
  have hj := Nat.mod_add_div j.val d
  rw [hb,hmod] at hi
  exact hi.symm.trans hj

/-- For actual short integers, the quotient on division by `d` costs at most
`H/d + 1` possibilities for each variable. `z₀` can depend on already fixed
parameters. Both variable coefficients may be any units modulo `d`. -/
theorem short_pair_count (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : Subgroup (SL (∏ i,p i))) (hS : ∀ i, S.map (coordinateSL p hc i)≠⊤)
    (g : SL (∏ i,p i)) (x z₀ : ZMod (∏ i,p i)) (c b : (ZMod (∏ i,p i))ˣ) (H : ℕ) [NeZero H] :
    Nat.card {t : ZMod H × ZMod H //
      g⁻¹*word _ x (z₀+c.val*(t.1.val:ZMod (∏ i,p i))) (b.val*(t.2.val:ZMod (∏ i,p i)))∈S} ≤
      (∏ i,p i)*(H/(∏ i,p i)+1)^2 := by
  let d := ∏ i,p i
  letI : NeZero d := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (Fact.out : (p i).Prime).ne_zero)⟩
  let A := {t : ZMod H × ZMod H // g⁻¹*word d x (z₀+c.val*(t.1.val:ZMod d)) (b.val*(t.2.val:ZMod d))∈S}
  let B := {t : ZMod d × ZMod d // g⁻¹*word d x t.1 t.2∈S}
  let block (i : ZMod H) : Fin (H/d+1) := ⟨i.val/d,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt i.val_lt))⟩
  let enc (t : A) : B × Fin (H/d+1) × Fin (H/d+1) :=
    (⟨(z₀+c.val*(t.val.1.val:ZMod d),b.val*(t.val.2.val:ZMod d)),t.property⟩,block t.val.1,block t.val.2)
  have hinj : Function.Injective enc := by
    intro t t' ht
    have hl := congrArg (fun u : B × Fin (H/d+1) × Fin (H/d+1) => u.1.val.1) ht
    have hr := congrArg (fun u : B × Fin (H/d+1) × Fin (H/d+1) => u.1.val.2) ht
    have hi : (t.val.1.val:ZMod d)=(t'.val.1.val:ZMod d) := c.isUnit.mul_left_cancel (add_left_cancel hl)
    have hj : (t.val.2.val:ZMod d)=(t'.val.2.val:ZMod d) := b.isUnit.mul_left_cancel hr
    apply Subtype.ext
    exact Prod.ext (val_block_inj hi (congrArg (fun u : B × Fin (H/d+1) × Fin (H/d+1) => u.2.1.val) ht))
      (val_block_inj hj (congrArg (fun u : B × Fin (H/d+1) × Fin (H/d+1) => u.2.2.val) ht))
  calc
    _ ≤ Nat.card (B × Fin (H/d+1) × Fin (H/d+1)) := Nat.card_le_card_of_injective enc hinj
    _ = Nat.card B*(H/d+1)^2 := by rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,pow_two]
    _ ≤ _ := Nat.mul_le_mul_right _ (arithmetic_fibers p hc S hS g x)

end
end Dedekind.SquarefreeCoset
