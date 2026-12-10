import Dedekind.PrimeOrbitSpan

/-! # Bounded additive length in the adjoint orbit of a traceless matrix -/

namespace Dedekind.NormalLayer
open Nonsplit (Mat SL upperElement)
open PrimeOrbit (adjoint up down diagDiff)
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "M" => Mat (ZMod p)

/-- The length counts signed conjugates of the seed. -/
inductive Expr (x : M) : ℕ→M→Prop
  | seed : Expr x 1 x
  | neg {n y} : Expr x n y → Expr x n (-y)
  | add {n m y z} : Expr x n y → Expr x m z → Expr x (n+m) (y+z)
  | conj {n y} (g : SL p) : Expr x n y → Expr x n (adjoint g y)

private theorem pivot (x : M) (htr : x.trace=0) (hx : x≠0) (h2 : (2:F)≠0) :
    ∃ y : M,Expr x 1 y ∧ y 1 0≠0 := by
  by_cases hc : x 1 0=0
  · by_cases hb : x 0 1=0
    · have ha : x 0 0≠x 1 1 := by
        intro h
        have ht : x 0 0+x 1 1=0 := by simpa only [Matrix.trace_fin_two] using htr
        have hh : 2*x 0 0=0 := by linear_combination ht+h
        have hz := (mul_eq_zero.mp hh).resolve_left h2
        apply hx
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hc,hb,←h,hz]
      refine ⟨_,Expr.conj (Conductor.lowerElement p 1) Expr.seed,?_⟩
      simpa [PrimeOrbit.adjoint_apply,Conductor.lowerElement,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,hc,hb,sub_eq_add_neg] using sub_ne_zero.mpr ha
    · refine ⟨_,Expr.conj (Conductor.weyl p) Expr.seed,?_⟩
      simpa [PrimeOrbit.adjoint_apply,Conductor.weyl,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two] using neg_ne_zero.mpr hb
  · exact ⟨x,Expr.seed,hc⟩

/-- Forty signed conjugates suffice over every odd prime field. The
arbitrary scalar is obtained as a difference of two squares. -/
theorem traceless_orbit {x : M} (htr : x.trace=0) (hx : x≠0) (h2 : (2:F)≠0)
    (y : M) (hy : y.trace=0) : Expr x 40 y := by
  obtain ⟨v,hv,hc⟩ := pivot x htr hx h2
  have hsq (a : F) : Expr x 4 ((-2*a^2*v 1 0) • up) := by
    let g := upperElement p a
    have hs := (hv.conj g).conj g
    have hd := ((hv.conj g).add (hv.conj g)).neg
    have hw := (hs.add hd).add hv
    rw [←PrimeOrbit.upper_second]
    simpa only [show (2:F)=1+1 by norm_num,add_smul,one_smul,sub_eq_add_neg,g] using hw
  have hE (t : F) : Expr x 8 (t • up) := by
    let u := t/(-2*v 1 0)
    let a := (u+1)/2
    let b := (u-1)/2
    have hcoef : -2*a^2*v 1 0-(-2*b^2*v 1 0)=t := by
      dsimp [a,b,u]
      field_simp
      ring
    rw [←hcoef,sub_smul,sub_eq_add_neg]
    exact (hsq a).add (hsq b).neg
  have hexch : adjoint (Conductor.weyl p) (up:M)= -down := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PrimeOrbit.adjoint_apply,Conductor.weyl,up,down,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  have hF (t : F) : Expr x 8 (t • down) := by
    have h := (hE (-t)).conj (Conductor.weyl p)
    rw [(adjoint _).map_smul,hexch,neg_smul,smul_neg,neg_neg] at h
    exact h
  have hH (t : F) : Expr x 24 (t • diagDiff) := by
    have hh := congrArg (fun a : M => (-t) • a) (PrimeOrbit.lower_up (p:=p) 1)
    have he : adjoint (Conductor.lowerElement p 1) ((-t) • up)+t • up+(-t) • down=t • diagDiff := by
      rw [(adjoint _).map_smul]
      simpa only [one_pow,one_smul,neg_one_smul,smul_add,smul_sub,neg_smul,smul_neg,
        sub_eq_add_neg,neg_neg] using hh
    rw [←he]
    exact (((hE (-t)).conj (Conductor.lowerElement p 1)).add (hE t)).add (hF (-t))
  have ht : y 0 0+y 1 1=0 := by simpa only [Matrix.trace_fin_two] using hy
  have he : y 0 0 • diagDiff+y 0 1 • up+y 1 0 • down=y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagDiff,up,down]
    linear_combination -ht
  rw [←he]
  exact ((hH (y 0 0)).add (hE (y 0 1))).add (hF (y 1 0))

end Dedekind.NormalLayer
