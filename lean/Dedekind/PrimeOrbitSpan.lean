import Dedekind.ConductorGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Conjugating by two nonzero shears spans the matrix algebra -/

open Finset Matrix
open scoped Pointwise
namespace Dedekind.PrimeOrbit

open Nonsplit (Mat SL upperElement upper)
open Conductor (lowerElement)
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "M" => Mat (ZMod p)

def IsScalar {K : Type*} [CommRing K] (x : Mat K) : Prop := ∃ c : K, x=c • (1 : Mat K)

def adjoint (g : SL p) : M →ₗ[F] M where
  toFun x := g.val*x*(g⁻¹).val
  map_add' x y := by rw [mul_add,add_mul]
  map_smul' t x := by simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

@[simp] theorem adjoint_apply (g : SL p) (x : M) : adjoint g x=g.val*x*(g⁻¹).val := rfl

theorem adjoint_mul (g h : SL p) (x : M) : adjoint (g*h) x=adjoint g (adjoint h x) := by
  simp only [adjoint_apply,_root_.mul_inv_rev,Matrix.SpecialLinearGroup.coe_mul,mul_assoc]

theorem adjoint_unit (g : SL p) : adjoint g (1:M)=1 := by
  change g.val*1*(g⁻¹).val=1
  rw [mul_one,←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel]; rfl

def up {K : Type*} [CommRing K] : Mat K := !![0,1;0,0]
def down {K : Type*} [CommRing K] : Mat K := !![0,0;1,0]
def diagDiff {K : Type*} [CommRing K] : Mat K := !![1,0;0,-1]

theorem upper_second (u : F) (x : M) :
    adjoint (upperElement p u) (adjoint (upperElement p u) x)-
      (2:F) • adjoint (upperElement p u) x+x = (-2*u^2*x 1 0) • up := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [adjoint_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [upperElement,upper,up,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two] <;> ring

theorem lower_second (u : F) (x : M) :
    adjoint (lowerElement p u) (adjoint (lowerElement p u) x)-
      (2:F) • adjoint (lowerElement p u) x+x = (-2*u^2*x 0 1) • down := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [adjoint_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [lowerElement,down,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two] <;> ring

theorem upper_first (u : F) (x : M) (hz : x 1 0=0) :
    adjoint (upperElement p u) x-x=(u*(x 1 1-x 0 0)) • up := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [adjoint_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [upperElement,upper,up,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,hz]
  all_goals ring

theorem lower_up (v : F) :
    adjoint (lowerElement p v) (up:M)-up+v^2 • down=(-v) • diagDiff := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [adjoint_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [lowerElement,up,down,diagDiff,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  all_goals ring

private theorem cancel_scalar {W : Submodule F M} {c : F} (hc : c≠0) {x : M} (hx : c • x∈W) :
    x∈W := by simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using W.smul_mem c⁻¹ hx

/-- The central line and one nonscalar matrix generate all four dimensions
under the adjoint actions of two specified nonzero shears. -/
theorem stable_eq_top (W : Submodule F M) {x : M} (hx : x∈W) (hn : ¬IsScalar x) (h1 : (1:M)∈W)
    {u v : F} (hu : u≠0) (hv : v≠0) (h2 : (2:F)≠0)
    (hU : ∀ y∈W, adjoint (upperElement p u) y∈W) (hV : ∀ y∈W, adjoint (lowerElement p v) y∈W) :
    W=⊤ := by
  have hE {y : M} (hy : y∈W) (hc : y 1 0≠0) : (up:M)∈W := by
    apply cancel_scalar (c:=-2*u^2*y 1 0) (by exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero _ hu)) hc)
    rw [←upper_second]
    exact W.add_mem (W.sub_mem (hU _ (hU _ hy)) (W.smul_mem _ (hU _ hy))) hy
  have hF {y : M} (hy : y∈W) (hc : y 0 1≠0) : (down:M)∈W := by
    apply cancel_scalar (c:=-2*v^2*y 0 1) (by exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero _ hv)) hc)
    rw [←lower_second]
    exact W.add_mem (W.sub_mem (hV _ (hV _ hy)) (W.smul_mem _ (hV _ hy))) hy
  have he : (up:M)∈W := by
    by_cases hc : x 1 0=0
    · by_cases hb : x 0 1=0
      · have ha : x 1 1≠x 0 0 := by
          intro heq
          apply hn; refine ⟨x 0 0,?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [hc,hb,heq]
        apply cancel_scalar (mul_ne_zero hu (sub_ne_zero.mpr ha))
        rw [←upper_first u x hc]; exact W.sub_mem (hU _ hx) hx
      · exact hE (hF hx hb) (by simp [down])
    · exact hE hx hc
  have hf := hF he (by simp [up])
  have hh : (diagDiff:M)∈W := by
    apply cancel_scalar (neg_ne_zero.mpr hv)
    rw [←lower_up]; exact W.add_mem (W.sub_mem (hV _ he) he) (W.smul_mem _ hf)
  apply top_unique
  intro y _
  have hsum : y=((y 0 0+y 1 1)/2) • (1:M)+((y 0 0-y 1 1)/2) • diagDiff+
      (y 0 1) • up+(y 1 0) • down := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagDiff,up,down] <;> field_simp <;> ring
  rw [hsum]
  exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h1) (W.smul_mem _ hh)) (W.smul_mem _ he)) (W.smul_mem _ hf)

end Dedekind.PrimeOrbit
