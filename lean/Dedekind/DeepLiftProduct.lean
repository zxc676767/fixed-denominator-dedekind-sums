import Dedekind.DeepLiftLocal

/-! # One synchronized nine-letter word in a product of unequal local layers -/

open scoped Pointwise
namespace Dedekind.DeepLift
open Dedekind.SevenLayer

noncomputable section

/-- A saturated coordinate stays fixed; an active one grows by the indicated
bracket calculation. No primality assumption is imposed on a fixed factor. -/
inductive Step (p h m l : ℕ) : Prop
  | fixed (heq : m=l)
  | active (a b e : ℕ) (hp : p.Prime) (he : p=2 → 0<e) (hha : h≤a) (hab : a≤b)
      (hm : m=a+b+e) (hl : l≤a+b+a)

theorem manuscript_step {p h m n : ℕ} (hp : p.Prime) (hm : 8 ≤ m)
    (hh : h ≤ (m-1)/2) : Step p h m (min n (m-1+(m-1)/2)) := by
  apply Step.active ((m-1)/2) (m-1-(m-1)/2) 1 hp (by omega) hh <;> omega

theorem odd_step {p h m n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hh : h ≤ m/2) :
    Step p h m (min n (m+m/2)) := by
  apply Step.active (m/2) (m-m/2) 0 hp (fun h => (ho h).elim) hh <;> omega

private theorem agree_full (p l : ℕ) (u v : Local p l) (hv : agrees (p : ZMod (p^l)) l u v) : v=u := by
  obtain ⟨D,hD⟩ := hv
  exact Subtype.ext (by simpa only [pow_zero p l l le_rfl,zero_smul, add_zero] using hD)

private theorem correction (p h m l : ℕ) (hs : Step p h m l) (r : Local p l)
    (hr : depth (p : ZMod (p^l)) m r) :
    ∃ A B C D : Local p l, depth (p : ZMod (p^l)) h A ∧ depth (p : ZMod (p^l)) h B ∧
      depth (p : ZMod (p^l)) h C ∧ depth (p : ZMod (p^l)) h D ∧
      ∀ g t u v : Local p l, agrees (p : ZMod (p^l)) m A g → agrees (p : ZMod (p^l)) m B t →
        agrees (p : ZMod (p^l)) m C u → agrees (p : ZMod (p^l)) m D v → word g t*word u v = r := by
  cases hs with
  | fixed heq =>
    subst m
    have hid : depth (p : ZMod (p^l)) h (1 : Local p l) := ⟨0,by simp⟩
    have hr' : r=1 := agree_full p l 1 r hr
    refine ⟨1,1,1,1,hid,hid,hid,hid,?_⟩
    intro g t u v hg ht hu hv
    rw [agree_full _ _ _ _ hg,agree_full _ _ _ _ ht,agree_full _ _ _ _ hu,agree_full _ _ _ _ hv,hr']
    simp [word]
  | active a b e hp he hha hab hm hl =>
    subst m
    exact active_correction p h a b e l hp he hha hab hl r hr

private theorem residual_depth {k : Type*} [CommRing k] (p : k) (m : ℕ) (u v : SL k)
    (h : agrees p m u v) : depth p m (v⁻¹*u) := by
  obtain ⟨D,hD⟩ := h
  have hu : u.val=v.val-p^m • D := by rw [hD,add_sub_cancel_right]
  refine ⟨-((v⁻¹).val*D),?_⟩
  change (v⁻¹).val*u.val=_
  have hunit : (v⁻¹).val*v.val=1 := congrArg Subtype.val (inv_mul_cancel v)
  rw [hu,mul_sub,hunit,Algebra.mul_smul_comm,smul_neg,sub_eq_add_neg]

private theorem word_mem {G : Type*} [Group G] (P : Set G) (hi : ∀ x∈P,x⁻¹∈P)
    {g t : G} (hg : g∈P) (ht : t∈P) : word g t ∈ P^4 := by
  rw [show 4=3+1 by decide,pow_succ P 3,pow_succ P 2,pow_two]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hg ht) (hi _ hg)) (hi _ ht)

abbrev ProductGroup {ι : Type*} (p l : ι → ℕ) := ∀ i, Local (p i) (l i)

/-- Coverage of the entire product kernel at a tuple of coarse precisions.
The choice of one representative is shared by all coordinates. -/
def jointlyCovers {ι : Type*} (p l h m : ι → ℕ) (P : Set (ProductGroup p l)) : Prop :=
  ∀ u : ProductGroup p l, (∀ i, depth (p i : ZMod (p i^l i)) (h i) (u i)) →
    ∃ v∈P, ∀ i, agrees (p i : ZMod (p i^l i)) (m i) (u i) (v i)

/-- The word is one coarse representative followed by two commutators, and
is chosen in the original product set. Surjectivity of the separate coordinate
projections is insufficient; the hypothesis explicitly provides joint coverage. -/
theorem product_nine {ι : Type*} (p l h m : ι → ℕ) (hs : ∀ i, Step (p i) (h i) (m i) (l i))
    (P : Set (ProductGroup p l)) (hi : ∀ x∈P,x⁻¹∈P) (hc : jointlyCovers p l h m P)
    (u : ProductGroup p l) (hu : ∀ i, depth (p i : ZMod (p i^l i)) (h i) (u i)) : u∈P^9 := by
  classical
  obtain ⟨w,hw,hw'⟩ := hc u hu
  let r := w⁻¹*u
  have hr (i : ι) : depth (p i : ZMod (p i^l i)) (m i) (r i) := residual_depth _ _ _ _ (hw' i)
  choose A B C D hA hB hC hD H using fun i => correction (p i) (h i) (m i) (l i) (hs i) (r i) (hr i)
  obtain ⟨g,hg,hg'⟩ := hc A hA
  obtain ⟨t,ht,ht'⟩ := hc B hB
  obtain ⟨v,hv,hv'⟩ := hc C hC
  obtain ⟨z,hz,hz'⟩ := hc D hD
  have eqn : word g t*word v z = r := funext fun i =>
    H i (g i) (t i) (v i) (z i) (hg' i) (ht' i) (hv' i) (hz' i)
  have h8 : r∈P^8 := by
    rw [←eqn, show 8=4+4 by decide,pow_add]
    exact Set.mul_mem_mul (word_mem P hi hg ht) (word_mem P hi hv hz)
  rw [show 9=1+8 by decide,pow_add,pow_one]
  exact ⟨w,hw,r,h8,by dsimp [r]; group⟩

end
end Dedekind.DeepLift
