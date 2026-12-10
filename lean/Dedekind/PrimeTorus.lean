import Dedekind.Nonsplit
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Regular centralizers in the two-dimensional special linear group -/

open Matrix
open scoped Classical

namespace Dedekind.PrimeTorus

open Nonsplit (Mat)

variable {K : Type*} [Field K]

abbrev Group₂ (K : Type*) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

def Regular (x : Group₂ K) : Prop := x.val.trace^2≠4

def torus (x : Group₂ K) : Subgroup (Group₂ K) := Subgroup.centralizer {x}

def affine (x : Mat K) (u v : K) : Mat K := u • (1:Mat K)+v • x

def discr (x : Mat K) : K := x.trace^2-4*x.det

theorem trace_affine (x : Mat K) (u v : K) : (affine x u v).trace=2*u+v*x.trace := by
  simp [affine,Matrix.trace_fin_two]; ring

theorem det_affine (x : Mat K) (u v : K) : (affine x u v).det=u^2+u*v*x.trace+v^2*x.det := by
  simp [affine,Matrix.trace_fin_two,Matrix.det_fin_two]; ring

theorem discr_affine (x : Mat K) (u v : K) : discr (affine x u v)=v^2*discr x := by
  simp only [discr,trace_affine,det_affine]; ring

theorem regular_iff (x : Group₂ K) : Regular x ↔ discr x.val≠0 := by
  simp [Regular,discr,x.property,sub_ne_zero]

private def Nonscalar (x : Mat K) : Prop :=
  x 0 1≠0 ∨ x 1 0≠0 ∨ x 0 0≠x 1 1

private theorem nonscalar_of_regular {x : Group₂ K} (hx : Regular x) : Nonscalar x.val := by
  by_contra! h
  apply (regular_iff x).mp hx
  dsimp only [Nonscalar] at h
  push_neg at h
  simp only [discr,Matrix.trace_fin_two,Matrix.det_fin_two,h.1,h.2.1,h.2.2]; ring

private theorem affine_of_matrix_commute {x y : Mat K} (hn : Nonscalar x) (hc : y*x=x*y) :
    ∃ u v : K, y=affine x u v := by
  have he (i j : Fin 2) : y i 0*x 0 j+y i 1*x 1 j=x i 0*y 0 j+x i 1*y 1 j := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun m : Mat K => m i j) hc
  have h00 := he 0 0
  have h01 := he 0 1
  have h10 := he 1 0
  by_cases hb : x 0 1=0
  · by_cases hh : x 1 0=0
    · have hd : x 0 0≠x 1 1 := (hn.resolve_left (not_not.mpr hb)).resolve_left (not_not.mpr hh)
      have hd' := sub_ne_zero.mpr hd
      have hz01 : y 0 1*(x 0 0-x 1 1)=0 := by rw [hb] at h01; linear_combination -h01
      have hz10 : y 1 0*(x 0 0-x 1 1)=0 := by rw [hh] at h10; linear_combination h10
      have hy01 := (mul_eq_zero.mp hz01).resolve_right hd'
      have hy10 := (mul_eq_zero.mp hz10).resolve_right hd'
      let v := (y 0 0-y 1 1)/(x 0 0-x 1 1)
      refine ⟨y 0 0-v*x 0 0,v,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [affine,v,hb,hh,hy01,hy10]
      field_simp [hd']
      ring
    · let v := y 1 0/x 1 0
      refine ⟨y 0 0-v*x 0 0,v,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [affine,v] <;> field_simp [hh] <;>
        first | linear_combination h00 | linear_combination -h00 | linear_combination h10
  · let v := y 0 1/x 0 1
    refine ⟨y 0 0-v*x 0 0,v,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [affine,v] <;> field_simp [hb] <;>
      first | linear_combination h00 | linear_combination -h00 | linear_combination h01 | linear_combination -h01

/-- Every matrix commuting with a regular determinant-one element is a
linear combination of that element and the identity. -/
theorem affine_of_commute {x : Group₂ K} (hx : Regular x) {y : Mat K} (hc : y*x.val=x.val*y) :
    ∃ u v : K,y=affine x.val u v := affine_of_matrix_commute (nonscalar_of_regular hx) hc

theorem mem_span_of_commute {x : Group₂ K} (hx : Regular x) {y : Mat K} (hc : y*x.val=x.val*y) :
    y ∈ Submodule.span K ({1,x.val}:Set (Mat K)) := by
  obtain ⟨u,v,h⟩ := affine_of_commute hx hc
  exact Submodule.mem_span_pair.mpr ⟨u,v,h.symm⟩

theorem mem_torus {x y : Group₂ K} : y∈torus x ↔ y*x=x*y := Subgroup.mem_centralizer_singleton_iff

theorem affine_of_mem {x y : Group₂ K} (hx : Regular x) (h : y∈torus x) :
    ∃ u v : K,y.val=affine x.val u v := by
  apply affine_of_commute hx
  exact congrArg Subtype.val (mem_torus.mp h)

theorem affine_commute (x : Mat K) (a b c d : K) : affine x a b * affine x c d = affine x c d * affine x a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affine,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem torus_commute {x y z : Group₂ K} (hx : Regular x) (hy : y∈torus x) (hz : z∈torus x) :
    y*z=z*y := by
  obtain ⟨a,b,ha⟩ := affine_of_mem hx hy
  obtain ⟨c,d,hc⟩ := affine_of_mem hx hz
  apply Subtype.ext
  change y.val*z.val=z.val*y.val
  rw [ha,hc]
  exact affine_commute x.val a b c d

/-- Two regular elements commuting with each other have identical centralizers. -/
theorem torus_eq_of_mem {x y : Group₂ K} (hx : Regular x) (hy : Regular y) (h : y∈torus x) :
    torus x=torus y := by
  have h' := mem_torus.mpr (mem_torus.mp h).symm
  exact le_antisymm (fun _ hz => mem_torus.mpr (torus_commute hx hz h))
    (fun _ hz => mem_torus.mpr (torus_commute hy hz h'))

def negIdentity (K : Type*) [Field K] : Group₂ K :=
  ⟨-(1:Mat K), by simp [Matrix.det_fin_two]⟩

/-- The only nonregular elements of a regular centralizer are the two
scalar matrices, with possible coincidence in characteristic two. -/
theorem scalar_of_not_regular {x y : Group₂ K} (hx : Regular x) (hy : y∈torus x) (hn : ¬Regular y) :
    y=1 ∨ y=negIdentity K := by
  obtain ⟨u,v,h⟩ := affine_of_mem hx hy
  have hd : discr y.val=0 := not_ne_iff.mp (fun H => hn ((regular_iff y).mpr H))
  rw [h,discr_affine] at hd
  have hv : v=0 := pow_eq_zero (mul_eq_zero.mp hd |>.resolve_right ((regular_iff x).mp hx))
  have hu : u^2=1 := by simpa [h,det_affine,hv] using y.property
  rcases sq_eq_one_iff.mp hu with h₁|h₁
  · left; apply Subtype.ext; simp [h,hv,h₁,affine]
  · right; apply Subtype.ext; simp [h,hv,h₁,affine,negIdentity]

theorem distinct_intersection {x y z : Group₂ K} (hx : Regular x) (hy : Regular y)
    (hne : torus x≠torus y) (hz : z∈torus x) (hz' : z∈torus y) : z=1 ∨ z=negIdentity K := by
  apply scalar_of_not_regular hx hz
  intro hreg
  exact hne ((torus_eq_of_mem hx hreg hz).trans (torus_eq_of_mem hy hreg hz').symm)

theorem negIdentity_central : negIdentity K∈Subgroup.center (Group₂ K) := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  change y.val*(-1:Mat K)=(-1:Mat K)*y.val
  simp

theorem distinct_inf_eq_center {x y : Group₂ K} (hx : Regular x) (hy : Regular y)
    (hne : torus x≠torus y) : torus x ⊓ torus y=Subgroup.center (Group₂ K) := by
  refine le_antisymm ?_ (le_inf (Subgroup.center_le_centralizer _) (Subgroup.center_le_centralizer _))
  intro z hz
  rcases distinct_intersection hx hy hne hz.1 hz.2 with rfl|rfl
  · exact Subgroup.one_mem _
  · exact negIdentity_central

theorem trace_conjugate (g x : Group₂ K) : (g*x*g⁻¹).val.trace=x.val.trace := by
  change (g.val*x.val*(g⁻¹).val).trace=x.val.trace
  rw [Matrix.trace_mul_cycle]
  have he : (g⁻¹).val*g.val=1 := by change (g⁻¹*g).val=_; rw [inv_mul_cancel]; rfl
  rw [he,one_mul]

theorem regular_conjugate {x : Group₂ K} (hx : Regular x) (g : Group₂ K) : Regular (g*x*g⁻¹) := by
  simpa only [Regular,trace_conjugate] using hx

/-- In characteristic different from two, a regular centralizer contains
only the element and its inverse at the trace of the given element. -/
theorem same_trace {x y : Group₂ K} (h₂ : (2:K)≠0) (hx : Regular x) (hy : y∈torus x)
    (ht : y.val.trace=x.val.trace) : y=x ∨ y=x⁻¹ := by
  obtain ⟨u,v,h⟩ := affine_of_mem hx hy
  have he : discr y.val=discr x.val := by simp [discr,ht]
  rw [h,discr_affine] at he
  have hv : v^2=1 := mul_right_cancel₀ ((regular_iff x).mp hx) (he.trans (one_mul _).symm)
  rw [h,trace_affine] at ht
  rcases sq_eq_one_iff.mp hv with h₁|h₁
  · left
    rw [h₁,one_mul] at ht
    have hu : u=0 := (mul_eq_zero.mp (show 2*u=0 by linear_combination ht)).resolve_left h₂
    apply Subtype.ext
    simp [h,hu,h₁,affine]
  · right
    rw [h₁,neg_one_mul] at ht
    have hu : u=x.val.trace := sub_eq_zero.mp ((mul_eq_zero.mp
      (show 2*(u-x.val.trace)=0 by linear_combination ht)).resolve_left h₂)
    apply Subtype.ext
    rw [h,hu,h₁,Matrix.SpecialLinearGroup.coe_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [affine,Matrix.trace_fin_two,Matrix.adjugate_fin_two]

end Dedekind.PrimeTorus
