import Dedekind.DenseGroupElimination
import Dedekind.ConductorGroup

/-! # Explicit two-by-two identities for bounded normal generation -/

namespace Dedekind.NormalMatrix
open Nonsplit (SL upper upperElement)
open DenseGroup (U V)

variable {M : ℕ}

theorem upper_change (x : SL M) (k : ZMod M) :
    (U M k*x*U M (-k)) 0 0=x 0 0+k*x 1 0 ∧
    (U M k*x*U M (-k)) 1 0=x 1 0 := by
  change ((upper k*x.val)*upper (-k)) 0 0=_ ∧ ((upper k*x.val)*upper (-k)) 1 0=_
  simp [upper,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem lower_change (x : SL M) (k : ZMod M) :
    (V M k*x*V M (-k)) 1 0=x 1 0+k*(x 0 0-x 1 1)-k^2*x 0 1 := by
  change ((!![1,0;k,1]*x.val)*!![1,0;-k,1]) 1 0=_
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

theorem exchange (y : SL M) {v w : ZMod M} (hy : y 0 0=0)
    (hw : w=-(y 1 0)^2*v) : y*U M v=V M w*y := by
  have hdet : -(y 0 1*y 1 0)=1 := by
    have h := (Matrix.det_fin_two y.val).symm.trans y.property
    change y 0 0*y 1 1-y 0 1*y 1 0=1 at h
    simpa [hy] using h
  have hwb : w*y 0 1=y 1 0*v := by
    calc
      _ = (-(y 0 1*y 1 0))*(y 1 0*v) := by rw [hw]; ring
      _ = _ := by rw [hdet,one_mul]
  apply Subtype.ext
  change y.val*upper v=!![1,0;w,1]*y.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two,hy,hwb]

theorem triangular_shape {s t w : ZMod M} (hs : s*w=3) (ht : 4*t+3*s=0) :
    (U M s*(V M w*U M (-t))*U M (-s)) 0 0=4 ∧
    (U M s*(V M w*U M (-t))*U M (-s)) 0 1=0 := by
  have hA : 1+s*w=(4:ZMod M) := by rw [hs]; norm_num
  have hB : s-(1+s*w)*t-(1+s*w)*s=0 := by rw [hA]; linear_combination -ht
  change (upper s*(!![1,0;w,1]*upper (-t))*upper (-s)) 0 0=_ ∧
    (upper s*(!![1,0;w,1]*upper (-t))*upper (-s)) 0 1=_
  constructor
  · simpa [upper,Matrix.mul_apply,Fin.sum_univ_two] using hA
  · calc
      _ = s-(1+s*w)*t-(1+s*w)*s := by simp [upper,Matrix.mul_apply,Fin.sum_univ_two]; ring
      _ = _ := hB

theorem lower_scale (z : SL M) (ha : z 0 0=4) (hb : z 0 1=0) (v : ZMod M) :
    z*V M (16*v)=V M v*z := by
  have hd : 4*z 1 1=1 := by
    have he := (Matrix.det_fin_two z.val).symm.trans z.property
    change z 0 0*z 1 1-z 0 1*z 1 0=1 at he
    simpa [ha,hb] using he
  have hv : z 1 1*(16*v)=v*4 := by linear_combination 4*v*hd
  apply Subtype.ext
  change z.val*!![1,0;16*v,1]=!![1,0;v,1]*z.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,ha,hb,hv,add_comm]

theorem axis (v : ZMod M) : Conductor.weyl M*U M v=V M (-v)*Conductor.weyl M := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Conductor.weyl,U,upper,upperElement,V,Matrix.mul_apply,Fin.sum_univ_two]

end Dedekind.NormalMatrix
