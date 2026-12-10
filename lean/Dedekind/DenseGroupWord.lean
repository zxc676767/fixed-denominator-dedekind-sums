import Dedekind.ConductorSpectrum
import Dedekind.DenseCoset
import Dedekind.DenseRing

/-! # Extracting ideal shears from dense unipotent and torus parameters -/

open scoped Pointwise Classical
namespace Dedekind.DenseGroup
open Dedekind.Nonsplit

noncomputable section

abbrev U (M : ℕ) := upperElement M

def V (M : ℕ) (x : ZMod M) : SL M := ⟨!![1,0; x,1], by simp [Matrix.det_fin_two]⟩

def shear (upperAxis : Bool) (M : ℕ) (x : ZMod M) : SL M :=
  if upperAxis then U M x else V M x

theorem shear_zero (side : Bool) (M : ℕ) : shear side M 0 = 1 := by
  apply Subtype.ext
  ext i j
  cases side <;> fin_cases i <;> fin_cases j <;> simp [shear, V, U, upperElement, upper]

theorem shear_add (side : Bool) (M : ℕ) (x y : ZMod M) :
    shear side M (x+y) = shear side M x * shear side M y := by
  cases side
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear, V, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · exact (Conductor.upper_mul M x y).symm

theorem shear_neg (side : Bool) (M : ℕ) (x : ZMod M) : shear side M (-x) = (shear side M x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← shear_add, neg_add_cancel, shear_zero]

def shearHom (side : Bool) (M : ℕ) : Multiplicative (ZMod M) →* SL M :=
  MonoidHom.mk' (fun x => shear side M x.toAdd) (shear_add side M)

theorem shearHom_inj (side : Bool) (M : ℕ) : Function.Injective (shearHom side M) := by
  intro x y h
  cases side
  · exact congrArg (fun g : SL M => g.val 1 0) h
  · exact congrArg (fun g : SL M => g.val 0 1) h

def torusHom (M : ℕ) : (ZMod M)ˣ →* SL M := MonoidHom.mk' Conductor.diagonal (by
  intro x y
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Conductor.diagonal, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])

theorem torusHom_inj (M : ℕ) : Function.Injective (torusHom M) := by
  intro u v huv
  exact Units.ext (congrArg (fun g : SL M => g.val 1 1) huv)

theorem torus_shear (side : Bool) (M : ℕ) (t : (ZMod M)ˣ) (x : ZMod M) :
    shear side M (x*(t : ZMod M)^2) =
      if side then torusHom M t⁻¹ * shear side M x * torusHom M t
      else torusHom M t * shear side M x * torusHom M t⁻¹ := by
  apply Subtype.ext
  ext i j
  cases side <;> fin_cases i <;> fin_cases j <;>
    simp [shear, U, V, upperElement, upper, torusHom, Conductor.diagonal,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two, mul_assoc, mul_left_comm, mul_comm]

def differences {G : Type*} [Group G] (B : Finset G) : Set G := ↑(B⁻¹*B)

theorem differences_inv {G : Type*} [Group G] (B : Finset G) : (differences B)⁻¹ = differences B := by
  simp [differences, ← Finset.coe_inv, mul_inv_rev]

theorem inv_mem_word {G : Type*} [Group G] {P : Set G} (hP : P⁻¹ = P) {n : ℕ} {x : G}
    (hx : x ∈ P^n) : x⁻¹ ∈ P^n := by
  have hi : (P^n)⁻¹ = P^n := by rw [← inv_pow, hP]
  rw [← hi]
  simpa using hx

/-- Proportion of parameter values in the difference set for an injective
group parameterization. Both group sizes occur as exact finite cardinalities. -/
theorem parameter_density {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (B : Finset G) (hb : B.Nonempty) (f : H →* G) (hf : Function.Injective f) :
    B.card * Fintype.card H ≤ (Finset.univ.filter (fun x : H => f x ∈ differences B)).card * Fintype.card G := by
  let C := Finset.univ.filter (fun x : H => f x ∈ differences B)
  obtain ⟨b, hb', hc⟩ := DenseCoset.exists_dense_coset f.range B hb
  have hsub : DenseCoset.translatedFiber f.range B b ⊆ C.image f := by
    intro z hz
    have hboth := DenseCoset.translatedFiber_subset f.range B hb' hz
    simp only [DenseCoset.subgroupDifferences, Finset.mem_filter] at hboth
    obtain ⟨hB, hR⟩ := hboth
    obtain ⟨w, rfl⟩ := hR
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, rfl⟩
  have hsize := Finset.card_le_card hsub
  rw [DenseCoset.translatedFiber_card, Finset.card_image_of_injective _ hf] at hsize
  let e : H ≃ f.range := Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨y,w,hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  have hR : Nat.card f.range = Fintype.card H :=
    (Nat.card_congr e).symm.trans Nat.card_eq_fintype_card
  rw [hR, Nat.card_eq_fintype_card] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hsize)

def shearParams (side : Bool) {M : ℕ} [NeZero M] (B : Finset (SL M)) : Finset (ZMod M) :=
  (Finset.univ.filter (fun x : Multiplicative (ZMod M) => shearHom side M x ∈ differences B)).map
    Multiplicative.toAdd.toEmbedding

theorem mem_shearParams {side : Bool} {M : ℕ} [NeZero M] {B : Finset (SL M)} {x : ZMod M} :
    x ∈ shearParams side B ↔ shear side M x ∈ differences B := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    exact Finset.mem_map.mpr ⟨Multiplicative.ofAdd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

def torusParams {M : ℕ} [NeZero M] (B : Finset (SL M)) : Finset (ZMod M)ˣ :=
  Finset.univ.filter (fun t => torusHom M t ∈ differences B)

def squareParams {M : ℕ} [NeZero M] (B : Finset (SL M)) : Finset (ZMod M) :=
  (torusParams B).image (fun (u : (ZMod M)ˣ) => (u : ZMod M)^2)

theorem shear_density (side : Bool) {M : ℕ} [NeZero M] (B : Finset (SL M)) (hb : B.Nonempty) :
    B.card*M ≤ (shearParams side B).card * Fintype.card (SL M) := by
  have h := parameter_density B hb (shearHom side M) (shearHom_inj side M)
  have hc : Fintype.card (Multiplicative (ZMod M)) = M :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card M)
  simpa only [shearParams, Finset.card_map, hc] using h

theorem torus_density {M : ℕ} [NeZero M] (B : Finset (SL M)) (hb : B.Nonempty) :
    B.card * Fintype.card (ZMod M)ˣ ≤ (torusParams B).card * Fintype.card (SL M) :=
  parameter_density B hb (torusHom M) (torusHom_inj M)

private theorem shear_product_word (side : Bool) {M : ℕ} [NeZero M] (B : Finset (SL M))
    (z : ZMod M) (hz : z ∈ DenseRing.products (shearParams side B) (squareParams B)) :
    shear side M z ∈ (differences B)^3 := by
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  have hx' := mem_shearParams.mp hx
  have ht' := (Finset.mem_filter.mp ht).2
  have hti : torusHom M t⁻¹ ∈ differences B := by
    rw [map_inv]
    have h1 : torusHom M t ∈ (differences B)^1 := by simpa using ht'
    simpa using inv_mem_word (differences_inv B) h1
  rw [torus_shear, pow_succ (differences B) 2, pow_two]
  cases side
  · exact Set.mul_mem_mul (Set.mul_mem_mul ht' hx') hti
  · exact Set.mul_mem_mul (Set.mul_mem_mul hti hx') ht'

private theorem shear_list (side : Bool) {M : ℕ} [NeZero M] (B : Finset (SL M))
    (l : List (ZMod M)) (hmem : ∀ z ∈ l, z ∈ DenseRing.products (shearParams side B) (squareParams B)) :
    shear side M l.sum ∈ (differences B)^(3*l.length) := by
  induction l with
  | nil => simp [shear_zero]
  | cons z l ih =>
    rw [List.sum_cons, shear_add, List.length_cons, Nat.mul_succ, Nat.add_comm, pow_add]
    exact Set.mul_mem_mul (shear_product_word side B z (hmem z (by simp))) (ih (fun x hx => hmem x (by simp [hx])))

/-- The same explicit 192-fold difference-set bound holds in either
unipotent direction, with the exact index bound supplied by the ring theorem. -/
theorem exists_shear_ideal (side : Bool) {M : ℕ} [NeZero M] (B : Finset (SL M)) (hb : B.Nonempty) :
    ∃ g : ℕ, g ∣ M ∧ g*(shearParams side B).card^4*(squareParams B).card^4 ≤ M^8 ∧
      ∀ x : ZMod M, shear side M ((g : ZMod M)*x) ∈ (differences B)^192 := by
  have hC := shear_density side B hb
  have hT := torus_density B hb
  have hCp : 0 < (shearParams side B).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hC
    exact (not_lt_of_ge hC) (Nat.mul_pos (Finset.card_pos.mpr hb) (NeZero.pos M))
  have hTp : 0 < (torusParams B).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hT
    exact (not_lt_of_ge hT) (Nat.mul_pos (Finset.card_pos.mpr hb) Fintype.card_pos)
  obtain ⟨g, hg, hind, h⟩ := DenseRing.signed_product_ideal_cover (shearParams side B) (squareParams B)
    (Finset.card_pos.mp hCp) ((Finset.card_pos.mp hTp).image _)
  refine ⟨g,hg,hind,?_⟩
  intro x
  obtain ⟨p,n,hp,hn,hm,hnm,hs⟩ := h x
  have hw := shear_list side B p hm
  have hw' := shear_list side B n hnm
  rw [hp] at hw
  rw [hn] at hw'
  rw [← hs, sub_eq_add_neg, shear_add, shear_neg]
  rw [show 192 = 3*32 + 3*32 by decide, pow_add (differences B)]
  exact Set.mul_mem_mul hw (inv_mem_word (differences_inv B) hw')

end
end Dedekind.DenseGroup
