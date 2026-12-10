import Dedekind.PrimeWalkSlices

/-! # Aligning the two shear directions supplied by the actual short walk -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.PrimeWalk
open Nonsplit (SL upperElement upper)
open Conductor (lowerElement weyl)
open SpectralShortWalk (doubleTranslation)
noncomputable section

private theorem upper_difference (p : ℕ) (x y : ZMod p) :
    (upperElement p x)⁻¹*upperElement p y=upperElement p (y-x) := by
  have h : upperElement p x*upperElement p (y-x)=upperElement p y := by
    rw [Conductor.upper_mul]; congr 1; abel
  conv_lhs => arg 2; rw [←h]
  exact inv_mul_cancel_left _ _

private theorem weyl_turn (p : ℕ) (x : ZMod p) :
    (weyl p)⁻¹*upperElement p x*weyl p=lowerElement p (-x) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl,lowerElement,upperElement,upper,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

private theorem difference_mem {G : Type*} [Group G] (A : Finset G) (h : A⁻¹=A) {b x y : G}
    (hx : b*x∈A) (hy : b*y∈A) : x⁻¹*y∈A^2 := by
  have hi := inv_mem_inv hx; rw [h] at hi
  rw [pow_two]
  have hm := mul_mem_mul hi hy
  simpa only [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hm

/-- Conjugation preserves all product-set sizes; the two parameter collisions
give nonzero vertical and horizontal translations in the same square. -/
theorem aligned_shears (H p k : ℕ) [NeZero H] [NeZero p] (A : Finset (SL p)) (g : SL p)
    {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A:Set (SL p)))
    (hbig : 2*C < min (H:ℝ) p)
    (hm : C⁻¹≤∑ z∈({g}*A:Finset _),ProjectedWalk.doubles (CoarseWalk.empirical (CoarseWalk.shortWalk H p)) k z) :
    ∃ t : SL p, ∃ u v : ZMod p, u≠0 ∧ v≠0 ∧ min (H:ℝ) p≤2*C*A.card ∧
      upperElement p u∈(A.image (MulAut.conj t))^2 ∧ lowerElement p v∈(A.image (MulAut.conj t))^2 := by
  obtain ⟨b,hb⟩ := sample_mass H p k A g hm
  obtain ⟨hcard,x,x',j,i,y,y',hx,hx',hux,hy,hy',hvy⟩ := dense_slices A b hC hbig hb
  let U := upperElement p
  let t := U (i.val:ZMod p)
  let u := (x'.val:ZMod p)-x.val
  let v := (y.val:ZMod p)-y'.val
  have hs : A⁻¹=A := Finset.coe_injective (by simpa using hA.inv_eq_self)
  have h₁ := difference_mem A hs hx hx'
  have h₂ := difference_mem A hs hy hy'
  have eq₁ : (doubleTranslation H p (x,j))⁻¹*doubleTranslation H p (x',j)=U u := by
    change ((U _*weyl p)*U _)⁻¹*((U _*weyl p)*U _)=_
    rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact upper_difference p _ _
  have eq₂ : (doubleTranslation H p (i,y))⁻¹*doubleTranslation H p (i,y')=t⁻¹*lowerElement p v*t := by
    calc
      _ = t⁻¹*((weyl p)⁻¹*((U (y.val:ZMod p))⁻¹*U (y'.val:ZMod p))*weyl p)*t := by
        dsimp only [doubleTranslation,t,U]; group
      _ = _ := by rw [show (U (y.val:ZMod p))⁻¹*U (y'.val:ZMod p)=upperElement p ((y'.val:ZMod p)-y.val)
          from upper_difference ..,weyl_turn,neg_sub]
  rw [eq₁] at h₁; rw [eq₂] at h₂
  have hh : t*U u=U u*t := by dsimp only [t,U]; rw [Conductor.upper_mul,Conductor.upper_mul,add_comm]
  refine ⟨t,u,v,sub_ne_zero.mpr (Ne.symm hux),sub_ne_zero.mpr hvy,hcard,?_,?_⟩
  · rw [←Finset.image_pow]
    exact mem_image.mpr ⟨U u,h₁,by rw [MulAut.conj_apply,hh,mul_inv_cancel_right]⟩
  · rw [←Finset.image_pow]
    exact mem_image.mpr ⟨_,h₂,by rw [MulAut.conj_apply]; group⟩

end
end Dedekind.PrimeWalk
