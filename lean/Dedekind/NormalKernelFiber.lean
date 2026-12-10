import Dedekind.DenseGroup
import Dedekind.NormalMixedBlock

/-! # A dense large-prime projection with another reduction fixed -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.NormalGeneration
open Nonsplit (SL)
noncomputable section

private theorem largest_fiber {α β : Type*} [Fintype β] [Nonempty β]
    (A : Finset α) (f : α→β) :
    ∃ b : β, A.card≤Fintype.card β*(A.filter (fun a => f a=b)).card := by
  let F (b : β) := A.filter (fun a => f a=b)
  obtain ⟨b,_,hb⟩ := exists_max_image (univ : Finset β) (fun c => (F c).card) univ_nonempty
  refine ⟨b,?_⟩
  calc
    _ = ∑ c : β,(F c).card := card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x))
    _ ≤ ∑ _c : β,(F b).card := sum_le_sum hb
    _ = _ := by simp [F]

private theorem prime_power_dense {p e : ℕ} [NeZero p] (hp : p.Prime) (he : 0<e)
    (B : Finset (SL (p^e))) (hB : B.Nonempty)
    (hsize : (Fintype.card (SL (p^e)))^32*8^16<p*B.card^32) :
    ∀ t : SL (p^e),t∈(DenseGroup.differences B)^1344 := by
  obtain ⟨v,hv,hc,hker⟩ := DenseGroup.dense_difference_kernel B hB
  rw [Nat.primeFactors_prime_pow he.ne' hp,card_singleton,pow_one] at hc
  have hlt : v<p := by
    by_contra! hvp
    exact (not_lt_of_ge ((Nat.mul_le_mul_right (B.card^32) hvp).trans hc)) hsize
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  have hj : j=0 := by
    by_contra! hj
    exact hlt.not_ge ((show p=p^1 by simp).trans_le (Nat.pow_le_pow_right hp.pos (by omega)))
  subst j
  letI : Subsingleton (SL (p^0)) := by
    rw [pow_zero]
    constructor
    intro x y
    apply Subtype.ext
    ext i j
    exact Subsingleton.elim _ _
  exact fun t => hker (show DenseGroup.reduction hv t=1 from Subsingleton.elim ..)

/-- A sufficiently dense image on the large prime power is still onto in
2688 letters after imposing the identity in any finite auxiliary group. -/
theorem dense_with_fixed_color {G C : Type*} [Group G] [Group C] [Fintype C]
    {p e : ℕ} [NeZero p] (hp : p.Prime) (he : 0<e)
    (π : G→*SL (p^e)) (φ : G→*C) (P : Set G) (hs : P⁻¹=P)
    (V : Finset (SL (p^e))) (hV : ∀ t∈V,∃ z∈P,π z=t)
    (hsize : (Fintype.card (SL (p^e)))^32*8^16*(Fintype.card C)^32<p*V.card^32) :
    ∀ t : SL (p^e),∃ z∈P^2688,π z=t ∧ φ z=1 := by
  let lift (x : SL (p^e)) := if h : x∈V then (hV x h).choose else 1
  have hlift (x : SL (p^e)) (hx : x∈V) : lift x∈P ∧ π (lift x)=x := by
    simpa only [lift,dif_pos hx] using (hV x hx).choose_spec
  let color (x : SL (p^e)) := φ (lift x)
  obtain ⟨c,hc⟩ := largest_fiber V color
  let B := V.filter (fun x => color x=c)
  have hcard : Fintype.card (SL (p^e))^32*8^16 < p*B.card^32 := by
    have h' : (Fintype.card (SL (p^e)))^32*8^16*(Fintype.card C)^32 <
        (p*B.card^32)*(Fintype.card C)^32 := hsize.trans_le (calc
      _ ≤ p*(Fintype.card C*B.card)^32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
      _ = _ := by rw [mul_pow]; ring)
    exact Nat.lt_of_mul_lt_mul_right h'
  have hB : B.Nonempty := by
    apply card_pos.mp
    by_contra! hempty
    rw [Nat.eq_zero_of_le_zero hempty] at hcard
    simp at hcard
  let S : Set G := P^2 ∩ φ.ker
  have hsub : DenseGroup.differences B ⊆ π '' S := by
    intro z hz
    change z∈B⁻¹*B at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
    have hx' := Finset.mem_filter.mp (show x⁻¹∈B by simpa using hx)
    have hy' := Finset.mem_filter.mp hy
    have hleft := hlift x⁻¹ hx'.1
    have hright := hlift y hy'.1
    have hinv : (lift x⁻¹)⁻¹∈P := hs ▸ (show (lift x⁻¹)⁻¹∈P⁻¹ by simpa using hleft.1)
    refine ⟨(lift x⁻¹)⁻¹*lift y,⟨?_,?_⟩,?_⟩
    · rw [pow_two]; exact Set.mul_mem_mul hinv hright.1
    · change φ ((lift x⁻¹)⁻¹*lift y)=1
      rw [map_mul,map_inv,show φ (lift x⁻¹)=c from hx'.2,show φ (lift y)=c from hy'.2,inv_mul_cancel]
    · rw [map_mul,map_inv,hleft.2,hright.2,inv_inv]
  intro t
  have ht := prime_power_dense hp he B hB hcard t
  have him : t∈(π '' S)^1344 := Set.pow_subset_pow_left hsub ht
  rw [←Set.image_pow] at him
  obtain ⟨z,hz,heq⟩ := him
  refine ⟨z,?_,heq,?_⟩
  · have h := Set.pow_subset_pow_left (Set.inter_subset_left : S⊆P^2) hz
    simpa only [←pow_mul] using h
  · have hφS : φ '' S ⊆ (1 : Set C) := by rintro _ ⟨u,hu,rfl⟩; exact hu.2
    have hφz : φ z∈(φ '' S)^1344 := by rw [←Set.image_pow]; exact ⟨z,hz,rfl⟩
    simpa only [one_pow,Set.mem_one] using Set.pow_subset_pow_left hφS hφz

end
end Dedekind.NormalGeneration
