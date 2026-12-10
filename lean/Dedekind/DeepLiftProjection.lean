import Dedekind.DeepLiftProduct

/-! # Lifting the image of one fixed set through actual reduction homomorphisms -/

open scoped Pointwise
namespace Dedekind.DeepLift
open Dedekind.SevenLayer

noncomputable section

abbrev scalarRed (p : ℕ) {n m : ℕ} (h : m≤n) : ZMod (p^n) →+* ZMod (p^m) :=
  ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))

abbrev localRed (p : ℕ) {n m : ℕ} (h : m≤n) : Local p n →* Local p m :=
  Matrix.SpecialLinearGroup.map (scalarRed p h)

def project {ι : Type*} (p : ι→ℕ) {n m : ι→ℕ} (h : ∀i,m i≤n i) :
    ProductGroup p n →* ProductGroup p m where
  toFun g i := localRed (p i) (h i) (g i)
  map_one' := funext fun i => map_one (localRed (p i) (h i))
  map_mul' g t := funext fun i => map_mul (localRed (p i) (h i)) (g i) (t i)

theorem project_comp {ι : Type*} (p : ι→ℕ) (hp : ∀i,0<p i) {n l m : ι→ℕ}
    (hln : ∀i,l i≤n i) (hml : ∀i,m i≤l i) (u : ProductGroup p n) :
    project p hml (project p hln u) = project p (fun i => (hml i).trans (hln i)) u := by
  funext i
  letI : NeZero (p i^n i) := ⟨(pow_pos (hp i) _).ne'⟩
  apply Subtype.ext
  ext a b
  change scalarRed (p i) (hml i) (scalarRed (p i) (hln i) ((u i).val a b)) =
    scalarRed (p i) ((hml i).trans (hln i)) ((u i).val a b)
  rw [← ZMod.natCast_zmod_val ((u i).val a b),map_natCast,map_natCast,map_natCast]

theorem reduction_agrees_iff (p : ℕ) (hp : 0<p) {n m : ℕ} (hm : m≤n) (u v : Local p n) :
    localRed p hm u=localRed p hm v ↔ agrees (p : ZMod (p^n)) m u v := by
  letI : NeZero (p^n) := ⟨(pow_pos hp _).ne'⟩
  let f := scalarRed p hm
  have hf : f ((p : ZMod (p^n))^m)=0 := by rw [map_pow,map_natCast]; exact pow_zero p m m le_rfl
  constructor
  · intro heq
    have hentry (i j : Fin 2) : ∃ t : ZMod (p^n), v.val i j-u.val i j=(p : ZMod (p^n))^m*t := by
      let x := v.val i j-u.val i j
      have ha : f (u.val i j)=f (v.val i j) := congrArg (fun z : Local p m => z.val i j) heq
      have hx : f x=0 := by dsimp [x]; rw [map_sub,ha,sub_self]
      conv_lhs at hx => rw [← x.natCast_zmod_val]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨t,ht⟩ := hx
      have he := congrArg (fun z : ℕ => (z : ZMod (p^n))) ht
      push_cast at he
      exact ⟨(t : ZMod (p^n)),by simpa only [ZMod.natCast_zmod_val] using he⟩
    choose D hD using hentry
    refine ⟨D,?_⟩
    ext i j
    change v.val i j=u.val i j+(p : ZMod (p^n))^m*D i j
    linear_combination hD i j
  · rintro ⟨D,hD⟩
    apply Subtype.ext
    ext i j
    change f (u.val i j)=f (v.val i j)
    rw [hD]
    change _=f (u.val i j+(p : ZMod (p^n))^m*D i j)
    rw [map_add,map_mul,hf,zero_mul,add_zero]

theorem depth_map (p : ℕ) {n m : ℕ} (hm : m≤n) {h : ℕ} {u : Local p n}
    (hu : depth (p : ZMod (p^n)) h u) : depth (p : ZMod (p^m)) h (localRed p hm u) := by
  obtain ⟨D,hD⟩ := hu
  let f := scalarRed p hm
  refine ⟨f.mapMatrix D,?_⟩
  change f.mapMatrix u.val=_
  rw [hD,map_add,map_one]
  congr 1
  ext i j
  change f ((p : ZMod (p^n))^h*D i j)=(p : ZMod (p^m))^h*f (D i j)
  rw [map_mul,map_pow,map_natCast]

/-- The projection of `P` contains all of the indicated coarse congruence
kernel. The target ranges over the full coarse product group. -/
def coversAt {ι : Type*} (p n h m : ι→ℕ) (hm : ∀i,m i≤n i) (P : Set (ProductGroup p n)) : Prop :=
  ∀ u : ProductGroup p m, (∀i,depth (p i : ZMod (p i^m i)) (h i) (u i)) →
    u ∈ project p hm '' P

/-- Each application advances all active coordinates, leaves any saturated
ones fixed, and multiplies the word length by nine in the original group. -/
theorem lift_projected_by_nine {ι : Type*} (p n h m l : ι→ℕ) (hp : ∀i,0<p i)
    (hml : ∀i,m i≤l i) (hln : ∀i,l i≤n i) (hs : ∀i, Step (p i) (h i) (m i) (l i))
    (P : Set (ProductGroup p n)) (hi : ∀x∈P,x⁻¹∈P)
    (hc : coversAt p n h m (fun i => (hml i).trans (hln i)) P) :
    coversAt p n h l hln (P^9) := by
  let S := project p hln '' P
  have his : ∀x∈S,x⁻¹∈S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,hi x hx,map_inv _ x⟩
  have hcs : jointlyCovers p l h m S := by
    intro u hu
    obtain ⟨v,hv,heq⟩ := hc (project p hml u) fun i => depth_map (p i) (hml i) (hu i)
    refine ⟨project p hln v,⟨v,hv,rfl⟩,?_⟩
    intro i
    apply (reduction_agrees_iff (p i) (hp i) (hml i) _ _).mp
    exact (congrFun ((project_comp p hp hln hml v).trans heq) i).symm
  intro u hu
  rw [Set.image_pow]
  exact product_nine p l h m hs S his hcs u hu

end
end Dedekind.DeepLift
