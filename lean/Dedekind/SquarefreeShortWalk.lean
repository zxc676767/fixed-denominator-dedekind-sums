import Dedekind.SquarefreeArithmeticEscape

/-! # Coset bounds on the four independent parameters of the true arithmetic walk -/

open Finset
open scoped Classical

namespace Dedekind.SquarefreeCoset

open Nonsplit FlatteningEscape CoarseWalk

noncomputable section

private theorem walk_word (H d : ℕ) (s : Triple H × ZMod H) :
    shortWalk H d s=word d (-(s.1.1.val:ZMod d)) (s.2.val-(s.1.2.1.val:ZMod d)) s.1.2.2.val :=
  Subtype.ext rfl

/-- Counting the actual walk reduces to one two-parameter fiber for each
choice of the first translation and the second shift in the difference. -/
theorem four_parameter_count (H d : ℕ) [NeZero H] (S : Subgroup (SL d)) (g : SL d)
    (B : ℕ) (hb : ∀ x z₀ : ZMod d, Nat.card {t : ZMod H × ZMod H //
      g⁻¹*word d x (z₀+(t.1.val:ZMod d)) t.2.val∈S}≤B) :
    Nat.card {s : Triple H × ZMod H // g⁻¹*shortWalk H d s∈S}≤H^2*B := by
  let A := {s : Triple H × ZMod H // g⁻¹*shortWalk H d s∈S}
  let C (u : ZMod H × ZMod H) := {t : ZMod H × ZMod H //
    g⁻¹*word d (-(u.1.val:ZMod d)) (t.1.val-(u.2.val:ZMod d)) t.2.val∈S}
  let e : A ≃ Σ u, C u := {
    toFun := fun s => ⟨(s.val.1.1,s.val.1.2.1),⟨(s.val.2,s.val.1.2.2),by
      simpa only [walk_word] using s.property⟩⟩
    invFun := fun ⟨u,t⟩ => ⟨((u.1,u.2,t.val.2),t.val.1),by simpa only [walk_word] using t.property⟩
    left_inv := fun _ => rfl
    right_inv := fun ⟨⟨_,_⟩,⟨⟨_,_⟩,_⟩⟩ => rfl }
  have hC (u : ZMod H × ZMod H) : Nat.card (C u)≤B := by
    dsimp [C]
    simpa only [sub_eq_add_neg,add_comm (-(u.2.val:ZMod d))] using hb (-(u.1.val:ZMod d)) (-(u.2.val:ZMod d))
  calc
    _ = Nat.card (Σ u,C u) := Nat.card_congr e
    _ = ∑ u,Nat.card (C u) := Nat.card_sigma
    _ ≤ ∑ _u : ZMod H × ZMod H,B := sum_le_sum (fun u _ => hC u)
    _ = H^2*B := by simp [pow_two]

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ i,Fact (p i).Prime]

/-- A uniformly translated genuine walk modulo the squarefree product of
all its bad primes. Multiplicities are counted on the original integer box. -/
theorem squarefree_walk_count (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : Subgroup (SL (∏ i,p i))) (hS : ∀ i,S.map (coordinateSL p hc i)≠⊤)
    (g : SL (∏ i,p i)) (H : ℕ) [NeZero H] :
    Nat.card {s : Triple H × ZMod H // g⁻¹*shortWalk H (∏ i,p i) s∈S} ≤
      H^2*((∏ i,p i)*(H/(∏ i,p i)+1)^2) := by
  apply four_parameter_count
  intro x z₀
  simpa only [Units.val_one,one_mul] using short_pair_count p hc S hS g x z₀ 1 1 H

/-- Dividing by `H^4` gives probability at most `4/d` when the product
`d` is at most `H`, uniformly in the number of its prime factors. -/
theorem squarefree_walk_escape (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : Subgroup (SL (∏ i,p i))) (hS : ∀ i,S.map (coordinateSL p hc i)≠⊤)
    (g : SL (∏ i,p i)) (H : ℕ) [NeZero H] (hs : (∏ i,p i)≤H) :
    Nat.card {s : Triple H × ZMod H // g⁻¹*shortWalk H (∏ i,p i) s∈S}*(∏ i,p i) ≤ 4*H^4 := by
  let d := ∏ i,p i
  have hd : (H/d+1)*d≤2*H := by
    rw [Nat.add_mul,one_mul]; have hh := Nat.div_mul_le_self H d; omega
  calc
    _ ≤ (H^2*(d*(H/d+1)^2))*d := Nat.mul_le_mul_right d (squarefree_walk_count p hc S hS g H)
    _ = H^2*((H/d+1)*d)^2 := by ring
    _ ≤ H^2*(2*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
    _ = _ := by ring

end
end Dedekind.SquarefreeCoset
