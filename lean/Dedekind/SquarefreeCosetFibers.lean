import Dedekind.FlatteningEscape
import Dedekind.ConductorMixed

/-! # A sharp simultaneous fiber count for prime-field shear walks in subgroup cosets -/

open Finset
open scoped Classical

namespace Dedekind.SquarefreeCoset

open Nonsplit Conductor FlatteningEscape

noncomputable section

private theorem upper_inv {p : ℕ} (b : ZMod p) : (upperElement p b)⁻¹=upperElement p (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upper_mul,add_neg_cancel]; simpa using (upper_pow_nat p 0).symm

private theorem relative_entry {p : ℕ} (x z y z' y' : ZMod p) :
    ((word p x z y)⁻¹*word p x z' y').val 1 0 = z'-z := by
  have hh : (word p x z y)⁻¹*word p x z' y'=
      (upperElement p y)⁻¹*(lowerElement p z)⁻¹*lowerElement p z'*upperElement p y' := by unfold word; group
  rw [hh,upper_inv]
  simp [upperElement,upper,lowerElement,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- Each admissible pair at fixed `x` is determined by one field coordinate.
The choice of coordinate depends only on the subgroup. -/
theorem local_injective {p : ℕ} [Fact p.Prime] (S : Subgroup (SL p)) (hs : S≠⊤)
    (g : SL p) (x z y z' y' : ZMod p)
    (h : g⁻¹*word p x z y∈S) (h' : g⁻¹*word p x z' y'∈S)
    (he : (if ∀ u, upperElement p u ∈ S then y else z)=
      (if ∀ u, upperElement p u ∈ S then y' else z')) : z=z' ∧ y=y' := by
  have hrel : (word p x z y)⁻¹*word p x z' y'∈S := by simpa [mul_assoc] using S.mul_mem (S.inv_mem h) h'
  by_cases hu : ∀ u, upperElement p u∈S
  · simp only [if_pos hu] at he
    have hc := upper_containing_triangular S hs hu _ hrel
    rw [relative_entry] at hc
    exact ⟨(sub_eq_zero.mp hc).symm,he⟩
  · simp only [if_neg hu] at he
    subst z'
    refine ⟨rfl,?_⟩
    by_contra hne
    have hd : y'-y≠0 := sub_ne_zero.mpr (Ne.symm hne)
    have hword : (word p x z y)⁻¹*word p x z y'=upperElement p (y'-y) := by
      calc
        _ = (upperElement p y)⁻¹*upperElement p y' := by unfold word; group
        _ = _ := by rw [upper_inv,upper_mul]; congr 1; ring
    rw [hword] at hrel
    apply hu
    intro u
    have hm := S.pow_mem hrel (u/(y'-y)).val
    rwa [upper_pow_param,ZMod.natCast_zmod_val,mul_comm (y'-y),div_mul_cancel₀ _ hd] at hm

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]

abbrev Params := ∀ i, ZMod (p i)
abbrev Groups := ∀ i, SL (p i)

def productWord (x z y : Params p) : Groups p := fun i => word (p i) (x i) (z i) (y i)

/-- If every indicated coordinate of a set lies in a proper subgroup, at fixed
`x` at most the product of the primes many pairs `(z,y)` can reach its translate.
No independence between the coordinates of the set is needed. -/
theorem product_fibers (S : Set (Groups p)) (K : ∀ i, Subgroup (SL (p i)))
    (hK : ∀ i, K i≠⊤) (hS : ∀ w∈S, ∀ i, w i∈K i) (g : Groups p) (x : Params p) :
    Nat.card { t : Params p × Params p // g⁻¹*productWord p x t.1 t.2∈S } ≤ ∏ i, p i := by
  let A := { t : Params p × Params p // g⁻¹*productWord p x t.1 t.2∈S }
  let enc (t : A) : Params p := fun i => if ∀ u, upperElement (p i) u∈K i then t.val.2 i else t.val.1 i
  have hinj : Function.Injective enc := by
    intro t t' ht
    have H (i : ι) : t.val.1 i=t'.val.1 i ∧ t.val.2 i=t'.val.2 i :=
      local_injective (K i) (hK i) (g i) (x i) _ _ _ _ (hS _ t.property i) (hS _ t'.property i) (congrFun ht i)
    exact Subtype.ext (Prod.ext (funext fun i => (H i).1) (funext fun i => (H i).2))
  calc
    _ ≤ Nat.card (Params p) := Nat.card_le_card_of_injective enc hinj
    _ = _ := by simp only [Params,Nat.card_eq_fintype_card,Fintype.card_pi,ZMod.card]

/-- Product-coordinate distributions within each of the parameters need not
factor. Only the two full vectors `z` and `y` are weighted separately. -/
theorem product_weight (S : Set (Groups p)) (K : ∀ i, Subgroup (SL (p i)))
    (hK : ∀ i, K i≠⊤) (hS : ∀ w∈S, ∀ i, w i∈K i) (g : Groups p) (x : Params p)
    (Z Y : Params p → ℝ) {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hz : ∀ v, Z v ≤ m) (hy₀ : ∀ v, 0 ≤ Y v) (hy : ∀ v, Y v ≤ k) :
    (∑ t : {t : Params p × Params p // g⁻¹*productWord p x t.1 t.2∈S}, Z t.val.1*Y t.val.2)
      ≤ (∏ i,p i:ℕ)*m*k := by
  let A := {t : Params p × Params p // g⁻¹*productWord p x t.1 t.2∈S}
  calc
    _ ≤ ∑ _t : A, m*k := sum_le_sum (fun t _ => mul_le_mul (hz _) (hy _) (hy₀ _) hm)
    _ = (Nat.card A:ℝ)*(m*k) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ((∏ i,p i:ℕ):ℝ)*(m*k) := mul_le_mul_of_nonneg_right (by exact_mod_cast product_fibers p S K hK hS g x) (mul_nonneg hm hk)
    _ = _ := by ring

end
end Dedekind.SquarefreeCoset
