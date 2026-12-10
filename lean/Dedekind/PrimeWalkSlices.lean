import Dedekind.PrimeWalkMass

/-! # Two collisions in a dense rectangle of translation parameters -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.PrimeWalk
open Nonsplit (SL upperElement)
open SpectralShortWalk (doubleTranslation)
noncomputable section

private def block {H p : ℕ} [NeZero H] (i : ZMod H) : Fin (H/p+1) :=
  ⟨i.val/p,Nat.lt_succ_of_le (Nat.div_le_div_right i.val_lt.le)⟩

private theorem recover {H p : ℕ} [NeZero H] [NeZero p] {i j : ZMod H}
    (hb : block (p:=p) i=block j) (hc : (i.val:ZMod p)=(j.val:ZMod p)) : i=j := by
  apply ZMod.val_injective H
  have hm : i.val%p=j.val%p := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hc
  have hq : i.val/p=j.val/p := congrArg Fin.val hb
  have hi := Nat.mod_add_div i.val p
  rw [hm,hq] at hi
  exact hi.symm.trans (Nat.mod_add_div j.val p)

private theorem repeat_key {H p : ℕ} [NeZero H] [NeZero p] (S : Finset (ZMod H×ZMod H))
    (h : H*(H/p+1)<S.card) (i j : ZMod H×ZMod H→ZMod H)
    (hi : ∀ a b,i a=i b → j a=j b → a=b) :
    ∃ a∈S, ∃ b∈S, j a=j b ∧ (((i a).val:ZMod p)≠((i b).val:ZMod p)) := by
  let f (a : ZMod H×ZMod H) := (j a,block (p:=p) (i a))
  have hh : (univ : Finset (ZMod H×Fin (H/p+1))).card<S.card := by simpa using h
  obtain ⟨a,ha,b,hb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=f) hh (fun _ _ => mem_univ _)
  have hj := congrArg Prod.fst he
  have hk := congrArg Prod.snd he
  exact ⟨a,ha,b,hb,hj,fun hc => hne (hi _ _ (recover hk hc) hj)⟩

theorem upper_inj (p : ℕ) : Function.Injective (upperElement p) := by
  intro x y h
  exact congrArg (fun z : SL p => z.val 0 1) h

private theorem sample_size {H p : ℕ} [NeZero H] [NeZero p] (A : Finset (SL p)) (b : SL p)
    (S : Finset (ZMod H×ZMod H)) (hs : ∀ w∈S,b*doubleTranslation H p w∈A) :
    S.card≤(H*(H/p+1))*A.card := by
  let f (w : ZMod H×ZMod H) := ((w.2,block (p:=p) w.1),b*doubleTranslation H p w)
  let T := (univ : Finset (ZMod H×Fin (H/p+1))) ×ˢ A
  have hi : Set.InjOn f S := by
    rintro ⟨x,j⟩ _ ⟨x',j'⟩ _ he
    have hj : j=j' := congrArg (fun y => y.1.1) he
    subst j'
    have hx : block (p:=p) x=block x' := congrArg (fun y => y.1.2) he
    have heq := mul_left_cancel (congrArg Prod.snd he)
    change upperElement p (j.val:ZMod p)*Conductor.weyl p*upperElement p (x.val:ZMod p)=
      upperElement p (j.val:ZMod p)*Conductor.weyl p*upperElement p (x'.val:ZMod p) at heq
    exact Prod.ext (recover hx (upper_inj _ (mul_left_cancel heq))) rfl
  have hh := card_le_card_of_injOn (t:=T) f (fun x hx => mem_product.mpr ⟨mem_univ _,hs x hx⟩) hi
  simpa [T] using hh

private theorem block_budget (H p : ℕ) : (H/p+1)*min H p≤2*H := by
  by_cases h : p≤H
  · rw [min_eq_right h,Nat.add_mul,one_mul]
    have hh := Nat.div_mul_le_self H p; omega
  · have hl := lt_of_not_ge h
    rw [min_eq_left hl.le,Nat.div_eq_of_lt hl]; simp; omega

theorem dense_slices {H p : ℕ} [NeZero H] [NeZero p] (A : Finset (SL p)) (b : SL p) {C : ℝ}
    (hC : 0<C) (hbig : 2*C < min (H:ℝ) p)
    (hmass : C⁻¹*((H:ℝ)*H)≤
      ((univ.filter (fun i : ZMod H×ZMod H => b*doubleTranslation H p i∈A)).card:ℝ)) :
    min (H:ℝ) p≤2*C*A.card ∧
    ∃ x x' j i y y' : ZMod H,
      b*doubleTranslation H p (x,j)∈A ∧ b*doubleTranslation H p (x',j)∈A ∧
      (x.val:ZMod p)≠(x'.val:ZMod p) ∧
      b*doubleTranslation H p (i,y)∈A ∧ b*doubleTranslation H p (i,y')∈A ∧
      (y.val:ZMod p)≠(y'.val:ZMod p) := by
  let S := univ.filter (fun z : ZMod H×ZMod H => b*doubleTranslation H p z∈A)
  let R := H/p+1
  let N := min (H:ℝ) p
  have hp : (0:ℝ)<H := Nat.cast_pos.mpr (NeZero.pos H)
  have hN : 0≤N := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hR : (R:ℝ)*N≤2*H := by
    dsimp only [R,N]; rw [←Nat.cast_min]; exact_mod_cast block_budget H p
  change C⁻¹*((H:ℝ)*H)≤(S.card:ℝ) at hmass
  rw [←div_eq_inv_mul,div_le_iff₀ hC] at hmass
  have bound (d : ℝ) (hd : 0≤d) (ht : (S.card:ℝ)≤((H:ℝ)*R)*d) : N≤2*C*d := by
    have hh : (H:ℝ)*H≤(H:ℝ)*(R*d*C) := by
      calc _ ≤ (S.card:ℝ)*C := hmass
           _ ≤ (((H:ℝ)*R)*d)*C := mul_le_mul_of_nonneg_right ht hC.le
           _ = _ := by ring
    have h₁ := (mul_le_mul_iff_right₀ hp).mp hh
    apply (mul_le_mul_iff_right₀ hp).mp
    calc (H:ℝ)*N ≤ (R*d*C)*N := mul_le_mul_of_nonneg_right h₁ hN
         _ = ((R:ℝ)*N)*(C*d) := by ring
         _ ≤ (2*H)*(C*d) := mul_le_mul_of_nonneg_right hR (mul_nonneg hC.le hd)
         _ = _ := by ring
  have hs (w) (hw : w∈S) := (mem_filter.mp hw).2
  refine ⟨bound A.card (Nat.cast_nonneg _) (by exact_mod_cast sample_size A b S hs),?_⟩
  have hgt : H*R<S.card := by
    by_contra! he
    apply hbig.not_ge
    simpa only [mul_one] using bound 1 zero_le_one (by rw [mul_one]; exact_mod_cast he)
  obtain ⟨⟨x,j⟩,h₁,⟨x',j'⟩,h₂,hj,hx⟩ := repeat_key (p:=p) S hgt Prod.fst Prod.snd (fun _ _ => Prod.ext)
  obtain ⟨⟨i,y⟩,h₃,⟨i',y'⟩,h₄,hi,hy⟩ := repeat_key (p:=p) S hgt Prod.snd Prod.fst (fun _ _ h h' => Prod.ext h' h)
  change j=j' at hj; change i=i' at hi
  subst j'; subst i'
  exact ⟨x,x',j,i,y,y',hs _ h₁,hs _ h₂,hx,hs _ h₃,hs _ h₄,hy⟩

end
end Dedekind.PrimeWalk
