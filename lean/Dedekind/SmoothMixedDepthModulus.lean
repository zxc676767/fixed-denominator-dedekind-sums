import Dedekind.SmoothMixedDepthLift
import Dedekind.PrimeConductorReduction

/-! # Single-modulus statements after discarding exceptionally deep bad coordinates -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.SmoothDepth
open DeepLift
open DenseGroup (reduction)
noncomputable section

variable {ι : Type*} [Fintype ι]

def picked (I : ι→Prop) (a : ι→ℕ) := ∏ i : {i // I i},a i

theorem picked_mul (I : ι→Prop) (a : ι→ℕ) :
    picked I a * picked (fun i => ¬I i) a=∏ i,a i := by
  have he (J : ι→Prop) : picked J a=∏ i∈univ.filter J,a i :=
    (Finset.prod_subtype (univ.filter J) (by simp) a).symm
  rw [he,he]
  convert Finset.prod_filter_mul_prod_filter_not univ I a using 1
  congr 2
  ext i
  simp

theorem picked_dvd (I : ι→Prop) (a : ι→ℕ) : picked I a ∣ ∏ i,a i :=
  ⟨_,(picked_mul I a).symm⟩

theorem crt_at (a : ι→ℕ) (hc : Pairwise fun i j => (a i).Coprime (a j)) (i : ι) (g : Nonsplit.SL (∏ j,a j)) :
    Conductor.finiteSLCRT a hc g i=reduction (dvd_prod_of_mem a (mem_univ i)) g := by
  let f := (Pi.evalRingHom (fun j => ZMod (a j)) i).comp (ZMod.prodEquivPi a hc).toRingHom
  change Matrix.SpecialLinearGroup.map f g=Matrix.SpecialLinearGroup.map _ g
  rw [show f=ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i)) from RingHom.ext_zmod _ _]

theorem retained_bound (L : ℕ) (hL : 0<L) (p n h : ι→ℕ) (hp : ∀i,0<p i) :
    modulus p n ≤ picked (fun i => good L (n i) (h i)) (fun i => p i^n i) *
      (modulus p h)^(8*L) := by
  let I := fun i => good L (n i) (h i)
  have hd := discarded_product L hL p n h hp
  have hb : picked (fun i => ¬I i) (fun i => p i^n i)=
      ∏ i∈univ.filter (fun i => ¬good L (n i) (h i)),p i^n i := by
    exact (Finset.prod_subtype (univ.filter (fun i => ¬I i)) (by simp) (fun i => p i^n i)).symm
  calc
    _ = picked I (fun i => p i^n i)*picked (fun i => ¬I i) (fun i => p i^n i) :=
      (picked_mul I _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (hb.trans_le hd)

/-- Starting from a kernel in the single coarse residue group, this
conclusion supplies the genuine reduction to the product of all retained
full factors, at the same bounded word length. -/
theorem original_selected {L : ℕ} (hL : 0<L) (p n h : ι→ℕ)
    (hp : ∀i,0<p i) (hpr : ∀i,cut L (n i)≠n i → Nat.Prime (p i))
    (hh : ∀i,h i≤cut L (n i)) (hc : CoprimeFactors p n) (P : Set (Original p n)) (hP : P⁻¹=P)
    (hk : (originalRed p hh).ker.carrier ⊆ originalRed p (fun i => cut_le L (n i)) '' P) :
    let I := fun i => good L (n i) (h i)
    let div := picked_dvd I (fun i => p i^n i)
    let low := modulus_dvd (fun i : Selected L n h => p i)
      (fun i : Selected L n h => (hh i).trans (cut_le L (n i)))
    (reduction low).ker.carrier ⊆ reduction div '' (P^(9^(12*L))) := by
  letI : NeZero (modulus p n) := ⟨(Finset.prod_pos (fun i _ => pow_pos (hp i) (n i))).ne'⟩
  let I := fun i => good L (n i) (h i)
  let div := picked_dvd I (fun i => p i^n i)
  let p' := fun i : Selected L n h => p i
  let n' := fun i : Selected L n h => n i
  let h' := fun i : Selected L n h => h i
  have hhn (i : Selected L n h) : h' i≤n' i := (hh i).trans (cut_le L (n i))
  have hcop : CoprimeFactors p' n' := fun i j ij => hc (fun he => ij (Subtype.ext he))
  let F := crt p' n' hcop
  change (reduction (modulus_dvd p' hhn)).ker.carrier ⊆ reduction div '' (P^(9^(12*L)))
  intro t ht
  have hu (i : Selected L n h) : depth (p i:ZMod (p i^n i)) (h i) (F t i) := by
    apply (depth_iff_reduction_one (p i) (hp i) (hhn i) _).mpr
    have eqn := crt_natural p' (fun i => hp i) hhn hcop t
    change originalRed p' hhn t=1 at ht
    rw [ht,map_one] at eqn
    exact congrFun eqn i
  obtain ⟨x,hx,hcoords⟩ := lift_selected hL p n h hp hpr hh hc P hP hk (F t) hu
  refine ⟨x,hx,?_⟩
  apply F.injective
  funext i
  let d1 := dvd_prod_of_mem (fun i : Selected L n h => p i^n i) (mem_univ i)
  have hlocal : F (reduction div x) i=reduction (d1.trans div) x := by
    exact (crt_at _ hcop i _).trans (PrimeConductorReduction.reduction_comp d1 div x)
  exact hlocal.trans ((crt_at (fun i => p i^n i) hc i.val x).symm.trans (hcoords i))

end
end Dedekind.SmoothDepth
