import Dedekind.NormalKernelFiber
import Dedekind.SLCardinality

/-! # Adjoining a large prime power to a covered smaller congruence kernel -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.NormalGeneration
open Nonsplit (SL)
open DenseGroup (reduction)
noncomputable section

/-- On the small modulus only the stated kernel has to be covered. All
the correspondence and all resulting words use elements of the original set. -/
theorem independent_kernel {G : Type*} [Group G] {d k p e : ℕ} [NeZero p] [NeZero k]
    (hp : p.Prime) (h7 : 7≤p) (he : 0<e) (hd : 0<d) (hk : k∣d)
    (hsmall : ∀ l∈d.primeFactors,l<p) (π : G→*SL (p^e)) (ψ : G→*SL d)
    (P : Set G) (h1 : 1∈P) (hs : P⁻¹=P) (V : Finset (SL (p^e)))
    (hV : ∀ t∈V,∃ z∈P,π z=t)
    (hsize : (Fintype.card (SL (p^e)))^32*8^16*k^96<p*V.card^32)
    (hK : ∀ b∈(reduction hk).ker,∃ z∈P,ψ z=b)
    (t : SL (p^e)) (b : SL d) (hb : b∈(reduction hk).ker) :
    ∃ z∈P^(2688*141),π z=t ∧ ψ z=b := by
  let B := (reduction hk).ker
  let φ := (reduction hk).comp ψ
  let E := φ.ker
  let S : Set E := {g | (g:G)∈P^2688}
  let τ : E→*B := (ψ.comp E.subtype).codRestrict B (fun x => x.property)
  have hc : Fintype.card (SL k)≤k^3 := by
    simpa only [←Nat.card_eq_fintype_card] using SLCardinality.sl_card_upper k (NeZero.pos _)
  have hnum : (Fintype.card (SL (p^e)))^32*8^16*(Fintype.card (SL k))^32<p*V.card^32 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 32))
    simpa only [←pow_mul] using hsize
  have hπ : ∀ t : SL (p^e),∃ z∈S,(π.comp E.subtype) z=t := by
    intro v
    obtain ⟨z,hz,hπz,hφz⟩ := dense_with_fixed_color hp he π φ P hs V hV hnum v
    exact ⟨⟨z,hφz⟩,hz,hπz⟩
  have hτ (u : B) : ∃ z∈S,τ z=u := by
    obtain ⟨z,hz,hψz⟩ := hK u u.property
    have hE : z∈E := by change reduction hk (ψ z)=1; rw [hψz]; exact u.property
    have hw : z∈P^1 := by simpa using hz
    exact ⟨⟨z,hE⟩,Set.pow_subset_pow_right h1 (by decide : 1≤2688) hw,Subtype.ext hψz⟩
  have hS : S⁻¹=S := by
    ext z
    change ((z:G)⁻¹∈P^2688) ↔ (z:G)∈P^2688
    exact ⟨fun h => by simpa using DenseGroup.inv_mem_word hs h,DenseGroup.inv_mem_word hs⟩
  have hS1 : 1∈S := by
    change (1:G)∈P^2688
    simpa only [one_pow] using (Set.pow_mem_pow h1 : (1:G)^2688∈P^2688)
  obtain ⟨z,hz,hfirst,hsecond⟩ := independent_mixed hp h7 he hd hsmall B (π.comp E.subtype) τ
    S hS1 hS hπ hτ t ⟨b,hb⟩
  have hproj : E.subtype '' S ⊆ P^2688 := by rintro _ ⟨x,hx,rfl⟩; exact hx
  have him : (z:G)∈(E.subtype '' S)^141 := by rw [←Set.image_pow]; exact ⟨z,hz,rfl⟩
  exact ⟨z,by simpa only [pow_mul] using Set.pow_subset_pow_left hproj him,hfirst,congrArg Subtype.val hsecond⟩

end
end Dedekind.NormalGeneration
