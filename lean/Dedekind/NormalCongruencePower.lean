import Dedekind.DeepLiftLocal
import Dedekind.DenseGroupElimination

/-! # The exponent of a principal prime-power congruence kernel -/

namespace Dedekind.NormalGeneration
open Nonsplit (SL)
open DeepLift (depth)
noncomputable section

/-- Retaining the linear term in a scalar matrix perturbation leaves an
actual quadratic scalar factor, over an arbitrary commutative ring. -/
private theorem binomial_remainder {R : Type*} [CommRing R] (u : R)
    (A : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    ∃ B : Matrix (Fin 2) (Fin 2) R, (1+u•A)^k=1+((k:R)*u)•A+u^2•B := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B+(k:R)•(A*A)+u•(B*A),?_⟩
    rw [pow_succ,hB]
    simp only [mul_add,add_mul,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
      smul_add,smul_smul,Nat.cast_succ,add_smul]
    module

private theorem next_depth {l e h : ℕ} (hh : 0<h) (g : SL (l^e))
    (hg : depth (l:ZMod (l^e)) h g) : depth (l:ZMod (l^e)) (h+1) (g^l) := by
  obtain ⟨A,hA⟩ := hg
  let v : ZMod (l^e) := l
  obtain ⟨B,hB⟩ := binomial_remainder (v^h) A l
  refine ⟨A+v^(h-1)•B,?_⟩
  change (g^l).val=1+v^(h+1)•(A+v^(h-1)•B)
  have hx : (v^h)^2=v^(h+1)*v^(h-1) := by rw [←pow_mul,←pow_add]; congr 1; omega
  change g.val=1+v^h•A at hA
  rw [Matrix.SpecialLinearGroup.coe_pow,hA,hB,hx,smul_add,smul_smul]
  change 1+(v*v^h)•A+(v^(h+1)*v^(h-1))•B=_
  rw [←pow_succ',add_assoc]

private theorem iterate_depth {l e h : ℕ} (hh : 0<h) (g : SL (l^e))
    (hg : depth (l:ZMod (l^e)) h g) (j : ℕ) :
    depth (l:ZMod (l^e)) (h+j) (g^(l^j)) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [pow_succ,pow_mul]
    exact next_depth (h:=h+j) (by omega) _ ih

private theorem depth_one {l e : ℕ} (hl : 0<l) (he : 0<e) (g : SL (l^e))
    (hg : DenseGroup.reduction (dvd_pow_self l he.ne') g=1) : depth (l:ZMod (l^e)) 1 g := by
  letI : NeZero (l^e) := ⟨(pow_pos hl e).ne'⟩
  let f := ZMod.castHom (dvd_pow_self l he.ne') (ZMod l)
  have hg' : f.mapMatrix g.val=1 := congrArg Subtype.val hg
  have hdiff : f.mapMatrix (g.val-1)=0 := by rw [map_sub,hg',map_one,sub_self]
  let b := g.val-1
  have hzero (i j : Fin 2) : f (b i j)=0 := congrArg (fun v => v i j) hdiff
  have hd (i j : Fin 2) : l∣(b i j).val := by
    apply (ZMod.natCast_eq_zero_iff _ l).mp
    have h := hzero i j
    rw [←(b i j).natCast_zmod_val,map_natCast] at h
    exact h
  let A : Matrix (Fin 2) (Fin 2) (ZMod (l^e)) := fun i j => ((b i j).val/l:ℕ)
  have hmatrix : b=(l:ZMod (l^e))•A := by
    ext i j
    change b i j=(l:ZMod (l^e))*((b i j).val/l:ℕ)
    calc
      _ = ((b i j).val : ZMod (l^e)) := (b i j).natCast_zmod_val.symm
      _ = _ := by rw [←Nat.cast_mul,Nat.mul_div_cancel' (hd i j)]
  exact ⟨A,by simpa only [pow_one] using (sub_eq_iff_eq_add.mp hmatrix).trans (add_comm ..)⟩

/-- Reduction modulo `l` already kills some power `C`. Multiplying its
exponent by the full local modulus kills the original group element. -/
theorem kill_lift {l e : ℕ} (hl : 0<l) (he : 0<e) (g : SL (l^e)) (C : ℕ)
    (hc : (DenseGroup.reduction (dvd_pow_self l he.ne') g)^C=1) : g^(C*l^e)=1 := by
  have hd := depth_one hl he (g^C) (by rw [map_pow]; exact hc)
  obtain ⟨A,hA⟩ := iterate_depth (by decide : 0<1) (g^C) hd e
  rw [pow_mul]
  apply Subtype.ext
  rw [hA,DeepLift.pow_zero l e (1+e) (by omega),zero_smul,add_zero]
  rfl

end
end Dedekind.NormalGeneration
