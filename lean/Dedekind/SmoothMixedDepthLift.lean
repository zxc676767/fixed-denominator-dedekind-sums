import Dedekind.SmoothMixedDepth

/-! # Restricting a genuine coarse kernel and lifting the retained coordinates -/

open scoped Classical Pointwise
namespace Dedekind.SmoothDepth
open DeepLift
noncomputable section

abbrev Selected {ι : Type*} (L : ℕ) (n h : ι→ℕ) := {i // good L (n i) (h i)}

private def restrict {ι : Type*} (p n : ι→ℕ) (I : Set ι) :
    ProductGroup p n →* ProductGroup (fun j : I => p j) (fun j : I => n j) where
  toFun g j := g j
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem restrict_cover {ι : Type*} (p n h s : ι→ℕ) (hs : ∀i,s i≤n i)
    (S : Set (ProductGroup p n)) (I : Set ι) (hc : coversAt p n h s hs S) :
    coversAt (fun i : I => p i) (fun i : I => n i) (fun i : I => h i) (fun i : I => s i)
      (fun i : I => hs i) (restrict p n I '' S) := by
  classical
  intro y hy
  let v : ProductGroup p s := fun i => if hi : i∈I then y ⟨i,hi⟩ else 1
  have hv (i : ι) : depth (p i:ZMod (p i^s i)) (h i) (v i) := by
    by_cases hi : i∈I
    · simpa only [v,dif_pos hi] using hy ⟨i,hi⟩
    · rw [show v i=1 by simp [v,hi]]
      exact ⟨0,by simp⟩
  obtain ⟨g,hg,he⟩ := hc v hv
  refine ⟨restrict p n I g,⟨g,hg,rfl⟩,?_⟩
  funext i
  have hh := congrFun he i.val
  simpa only [v,dif_pos i.property] using hh

private theorem crt_coarse {ι : Type*} [Fintype ι] (p n h s : ι→ℕ) (hp : ∀i,0<p i)
    (hs : ∀i,s i≤n i) (hh : ∀i,h i≤s i) (hc : CoprimeFactors p n)
    (P : Set (Original p n)) (hk : (originalRed p hh).ker.carrier ⊆ originalRed p hs '' P) :
    coversAt p n h s hs (crt p n hc '' P) := by
  let hsC := factors_mono p hs hc
  let F := crt p s hsC
  intro t ht
  let x := F.symm t
  have hx : x∈(originalRed p hh).ker := by
    change originalRed p hh x=1
    apply (crt p h (factors_mono p hh hsC)).injective
    rw [map_one,←crt_natural p hp hh hsC]
    change project p hh (F (F.symm t))=1
    rw [F.apply_symm_apply]
    exact funext fun i => (depth_iff_reduction_one (p i) (hp i) (hh i) (t i)).mp (ht i)
  obtain ⟨v,hv,hve⟩ := hk hx
  refine ⟨crt p n hc v,⟨_,hv,rfl⟩,?_⟩
  rw [crt_natural p hp hs hc,hve]
  exact F.apply_symm_apply t

/-- The original group's bounded word projects to every prescribed tuple
on the retained full prime powers. The discarded coordinates stay free.
A saturated coordinate can have composite base. -/
theorem lift_selected {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0<L) (p n h : ι→ℕ)
    (hp : ∀i,0<p i) (hpr : ∀i,cut L (n i)≠n i → Nat.Prime (p i))
    (hh : ∀i,h i≤cut L (n i)) (hc : CoprimeFactors p n) (P : Set (Original p n))
    (hP : P⁻¹=P) (hk : (originalRed p hh).ker.carrier ⊆ originalRed p (fun i => cut_le L (n i)) '' P)
    (u : ProductGroup (fun i : Selected L n h => p i) (fun i : Selected L n h => n i))
    (hu : ∀ i : Selected L n h,depth (p i:ZMod (p i^n i)) (h i) (u i)) :
    ∃ x∈P^(9^(12*L)),∀ i : Selected L n h,crt p n hc x i=u i := by
  let S := crt p n hc '' P
  let I : Set ι := {i | good L (n i) (h i)}
  let T := restrict p n I '' S
  have hS : S⁻¹=S := by change (_ '' P)⁻¹=_; rw [←Set.image_inv,hP]
  have hT : T⁻¹=T := by change (_ '' S)⁻¹=_; rw [←Set.image_inv,hS]
  have hco := restrict_cover p n h (fun i => cut L (n i)) (fun i => cut_le L (n i))
    S I (crt_coarse p n h _ hp (fun i => cut_le L (n i)) hh hc P hk)
  have ready (i : I) : Ready (p i) (h i) (cut L (n i)) (n i) := by
    by_cases H : cut L (n i)=n i
    · exact Or.inl H
    · have hlo : h i≤cut L (n i)/4 := i.property.resolve_left H
      have h8 := ((cut_cases hL (n i)).resolve_left H).1
      exact Or.inr ⟨hpr i H,h8,by omega⟩
  have full := full_kernel_cover (fun i : I => p i) (fun i : I => n i) (fun i : I => h i)
    (fun i : I => cut L (n i)) (fun i => hp i) (fun i => cut_le L (n i)) ready
    (2*L) (fun i _ => full_le L (n i) hL) T hT hco u hu
  change u∈(restrict p n I '' (crt p n hc '' P))^(9^(6*(2*L))) at full
  rw [←Set.image_pow,←Set.image_pow] at full
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := full
  exact ⟨x,by simpa only [show 6*(2*L)=12*L by ring] using hx,fun i => congrFun he i⟩

end
end Dedekind.SmoothDepth
