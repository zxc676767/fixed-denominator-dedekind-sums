import Dedekind.CoarseLayer

/-! # Additive energy of the modular hyperbola for every positive modulus -/

open Finset
open scoped BigOperators Classical

namespace Dedekind.GeneralKloosterman

noncomputable section

abbrev UnitPair (q : ℕ) := (ZMod q)ˣ × (ZMod q)ˣ

def pairSum {q : ℕ} (p : UnitPair q) : ZMod q × ZMod q :=
  (p.1.val+p.2.val, (p.1⁻¹).val+(p.2⁻¹).val)

abbrev Collision (q : ℕ) := {t : UnitPair q × UnitPair q // pairSum t.1 = pairSum t.2}

/-- Ordered solutions to x+y=z+w and 1/x+1/y=1/z+1/w among units. -/
def energy (q : ℕ) := Nat.card (Collision q)

abbrev ZeroTriple (q : ℕ) := {t : ZMod q × ZMod q × ZMod q // t.1*t.2.1*t.2.2=0}

variable {q : ℕ} [NeZero q]

private theorem kernel_card (a : ZMod q) : Nat.card {x : ZMod q // a*x=0} = q.gcd a.val := by
  let e : {x : ZMod q // a*x=0} ≃ (nsmulAddMonoidHom a.val : ZMod q →+ ZMod q).ker :=
    Equiv.subtypeEquivRight fun x => by
      change a*x=0 ↔ nsmulAddMonoidHom a.val x=0
      simp [nsmul_eq_mul]
  rw [Nat.card_congr e,IsAddCyclic.card_nsmulAddMonoidHom_ker,Nat.card_zmod]

theorem linear_fiber_card_le (a t : ZMod q) :
    Nat.card {x : ZMod q // a*x=t} ≤ q.gcd a.val := by
  classical
  by_cases h : ∃ x : ZMod q, a*x=t
  · obtain ⟨v,hv⟩ := h
    let e : {x : ZMod q // a*x=t} ≃ {x : ZMod q // a*x=0} := {
      toFun := fun x => ⟨x.val-v,by rw [mul_sub,x.property,hv,sub_self]⟩
      invFun := fun x => ⟨x.val+v,by rw [mul_add,x.property,hv,zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.val v)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val v) }
    exact (Nat.card_congr e).le.trans (kernel_card a).le
  · haveI : IsEmpty {x : ZMod q // a*x=t} := ⟨fun x => h ⟨_,x.property⟩⟩
    simp

omit [NeZero q] in
private theorem gcd_mod (a : ℕ) : q.gcd (a%q) = q.gcd a := by
  rw [Nat.gcd_comm q (a%q), ← Nat.gcd_rec q a]

private theorem gcd_sum_bound :
    (∑ x : ZMod q, q.gcd x.val) ≤ q*q.divisors.card := by
  have h := CoarseLayer.shear_energy_le_tau q
  rw [CoarseLayer.sum_squared_fibers,CoarseLayer.shear_collision_count] at h
  exact Nat.le_of_mul_le_mul_left (h.trans_eq (show q^3*q.divisors.card=q^2*(q*q.divisors.card) by ring))
    (Nat.pow_pos (NeZero.pos q))

private def tripleEquiv (q : ℕ) :
    (Σ ab : ZMod q × ZMod q, {t : ZMod q // ab.1*ab.2*t=0}) ≃ ZeroTriple q where
  toFun p := ⟨(p.1.1,p.1.2,p.2.val),p.2.property⟩
  invFun p := ⟨(p.val.1,p.val.2.1),p.val.2.2,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A zero triple is counted by the annihilator of its first two factors. -/
theorem zeroTriple_card (q : ℕ) [NeZero q] :
    Nat.card (ZeroTriple q) ≤ (q*q.divisors.card)^2 := by
  rw [← Nat.card_congr (tripleEquiv q),Nat.card_sigma]
  simp only [kernel_card,Fintype.sum_prod_type]
  have hterm (x y : ZMod q) : q.gcd (x*y).val ≤ q.gcd x.val * q.gcd y.val := by
    rw [ZMod.val_mul,gcd_mod]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))) (gcd_mul_dvd_mul_gcd q x.val y.val)
  calc
    _ ≤ ∑ x : ZMod q, ∑ y : ZMod q, q.gcd x.val * q.gcd y.val :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ = (∑ x : ZMod q, q.gcd x.val)^2 := by rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ ≤ _ := Nat.pow_le_pow_left gcd_sum_bound _

omit [NeZero q] in
private theorem inv_pair (x y : (ZMod q)ˣ) :
    ((x⁻¹).val+(y⁻¹).val)*(x.val*y.val) = x.val+y.val := by
  calc
    _ = ((x⁻¹).val*x.val)*y.val + ((y⁻¹).val*y.val)*x.val := by ring
    _ = _ := by simp [add_comm]

omit [NeZero q] in
private theorem triple_zero (x y z w : (ZMod q)ˣ)
    (hs : x.val+y.val=z.val+w.val) (hi : (x⁻¹).val+(y⁻¹).val=(z⁻¹).val+(w⁻¹).val) :
    (x.val+y.val)*(z.val-x.val)*(z.val-y.val)=0 := by
  have hcross : (x.val+y.val)*(z.val*w.val) = (x.val+y.val)*(x.val*y.val) := by
    calc
      _ = (((x⁻¹).val+(y⁻¹).val)*(x.val*y.val))*(z.val*w.val) := by rw [inv_pair]
      _ = (((z⁻¹).val+(w⁻¹).val)*(z.val*w.val))*(x.val*y.val) := by rw [hi]; ring
      _ = _ := by rw [inv_pair,hs]
  have hw : w.val=x.val+y.val-z.val := by linear_combination -hs
  rw [hw] at hcross
  linear_combination -hcross

private def code (t : Collision q) : ZeroTriple q :=
  let x := t.val.1.1
  let y := t.val.1.2
  let z := t.val.2.1
  ⟨(x.val+y.val,z.val-x.val,z.val-y.val),triple_zero x y z t.val.2.2
    (congrArg Prod.fst t.property) (congrArg Prod.snd t.property)⟩

private theorem code_fiber (b : ZeroTriple q) : Nat.card {u : Collision q // code u=b} ≤ 2 := by
  let f : {u : Collision q // code u=b} →
      {z : ZMod q // 2*z=b.val.1+b.val.2.1+b.val.2.2} :=
    fun u => ⟨u.val.val.2.1.val,by
      apply Eq.trans _ (congrArg (fun t : ZeroTriple q => t.val.1+t.val.2.1+t.val.2.2) u.property)
      dsimp [code]; ring⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have hz := congrArg Subtype.val huv
    change u.val.val.2.1.val=v.val.val.2.1.val at hz
    have h := congrArg Subtype.val (u.property.trans v.property.symm)
    have hS := congrArg Prod.fst h
    have hA := congrArg (fun t : ZMod q × ZMod q × ZMod q => t.2.1) h
    have hB := congrArg (fun t : ZMod q × ZMod q × ZMod q => t.2.2) h
    have hu := congrArg Prod.fst u.val.property
    have hv := congrArg Prod.fst v.val.property
    dsimp [code,pairSum] at hS hA hB hu hv
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Prod.ext <;> apply Units.ext
    · linear_combination hz-hA
    · linear_combination hz-hB
    · exact hz
    · linear_combination hS-hu+hv-hz
  calc
    _ ≤ _ := Nat.card_le_card_of_injective f hinj
    _ ≤ q.gcd (2:ZMod q).val := linear_fiber_card_le _ _
    _ ≤ 2 := by rw [show (2:ZMod q).val=2%q from ZMod.val_natCast q 2,gcd_mod]; exact Nat.gcd_le_right _ (by decide)

/-- A bound for every modulus, with the factor two accounting for the kernel
of the change of three additive coordinates in even characteristic. -/
theorem hyperbola_energy_le (q : ℕ) [NeZero q] :
    energy q ≤ 2*(q*q.divisors.card)^2 := by
  unfold energy
  calc
    _ = ∑ b : ZeroTriple q, Nat.card {u : Collision q // code u=b} := by
      rw [← Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv code)]
    _ ≤ ∑ _b : ZeroTriple q, 2 := Finset.sum_le_sum fun b _ => code_fiber b
    _ = 2*Nat.card (ZeroTriple q) := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (zeroTriple_card q)

end
end Dedekind.GeneralKloosterman
