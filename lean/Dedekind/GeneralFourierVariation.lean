import Dedekind.AffineWalkVariation
import Dedekind.GeneralKloostermanBound

/-! # Discrete Fourier coefficients of bounded-variation functions on the residue circle -/

open Finset
open scoped BigOperators Classical ComplexConjugate

namespace Dedekind.GeneralFourier

noncomputable section

variable {q : ℕ} [NeZero q]

/-- Frequencies are normalized so that Fourier inversion has no prefactor. -/
def coeff (f : ZMod q → ℂ) (a : ZMod q) : ℂ := (q:ℂ)⁻¹*ZMod.dft f a

theorem inversion (f : ZMod q → ℂ) (x : ZMod q) :
    f x = ∑ a : ZMod q, coeff f a*ZMod.stdAddChar (a*x) := by
  have he := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at he
  rw [← he]
  change (q:ℂ)⁻¹*(∑ j : ZMod q, ZMod.stdAddChar (j*x)*ZMod.dft f j) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by unfold coeff; ring)

theorem coeff_zero (f : ZMod q → ℂ) : coeff f 0 = (∑ x : ZMod q,f x)/(q:ℂ) := by
  rw [coeff,ZMod.dft_apply_zero,div_eq_inv_mul]

/-- Distance of a residue to zero in the cyclic grid. -/
def radius (a : ZMod q) : ℕ := min a.val (-a).val

private theorem low_chord (j : ℕ) (hj : 2*j≤q) :
    4*(j:ℝ)/q ≤ ‖ZMod.stdAddChar (j:ZMod q)-1‖ := by
  let x := Real.pi*(j:ℝ)/q
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hx : 0≤x := by dsimp [x]; positivity
  have h₂ : x≤Real.pi/2 := by
    have hj' : 2*(j:ℝ)≤q := by exact_mod_cast hj
    apply (div_le_iff₀ hq).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hj' Real.pi_pos.le]
  have hs := Real.mul_le_sin hx h₂
  have hsin : 0≤Real.sin x := (by positivity : 0≤2/Real.pi*x).trans hs
  have hchar : ZMod.stdAddChar (j:ZMod q) = Complex.exp (((2*x:ℝ):ℂ)*Complex.I) := by
    rw [show (j:ZMod q) = ((j:ℤ):ZMod q) by simp,ZMod.stdAddChar_coe]
    dsimp [x]
    push_cast
    congr 1
    ring
  have hchord : ‖ZMod.stdAddChar (j:ZMod q)-1‖ = 2*Real.sin x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0≤2*Real.sin x)).mp
    rw [hchar,Complex.norm_sub_one_sq_eq_of_norm_one (Complex.norm_exp_ofReal_mul_I _),
      Complex.exp_ofReal_mul_I_re,Real.cos_two_mul']
    nlinarith only [Real.sin_sq_add_cos_sq x]
  rw [hchord]
  calc
    _ = 2*(2/Real.pi*x) := by dsimp [x]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

private theorem neg_chord (a : ZMod q) :
    ‖ZMod.stdAddChar (-a)-1‖=‖ZMod.stdAddChar a-1‖ := by
  rw [AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  simpa using (Complex.norm_conj (ZMod.stdAddChar a-1))

theorem chord_lower (a : ZMod q) : 4*(radius a:ℝ)/q ≤ ‖ZMod.stdAddChar a-1‖ := by
  by_cases h : a=0
  · subst a; simp [radius]
  letI : NeZero a := ⟨h⟩
  have ha : (-a).val=q-a.val := ZMod.val_neg_of_ne_zero a
  have hl := a.val_lt
  by_cases hle : a.val≤(-a).val
  · rw [radius,min_eq_left hle]
    simpa only [ZMod.natCast_zmod_val] using low_chord (q:=q) a.val (by omega)
  · rw [radius,min_eq_right (le_of_not_ge hle),← neg_chord a]
    simpa only [ZMod.natCast_zmod_val] using low_chord (q:=q) (-a).val (by omega)

private theorem shift_identity (f : ZMod q → ℂ) (a : ZMod q) :
    ZMod.dft (fun x => f (x+1)-f x) a = (ZMod.stdAddChar a-1)*ZMod.dft f a := by
  have hshift : (∑ x : ZMod q, ZMod.stdAddChar (-(x*a))*f (x+1)) =
      ZMod.stdAddChar a * (∑ x : ZMod q, ZMod.stdAddChar (-(x*a))*f x) := by
    calc
      _ = ∑ x : ZMod q, (fun y => ZMod.stdAddChar (-(y*a)+a)*f y) (x+1) := by
        apply Finset.sum_congr rfl
        intro x _
        congr 2
        ring
      _ = ∑ x : ZMod q, ZMod.stdAddChar (-(x*a)+a)*f x :=
        Equiv.sum_comp (Equiv.addRight (1:ZMod q)) (fun y => ZMod.stdAddChar (-(y*a)+a)*f y)
      _ = _ := by simp only [AddChar.map_add_eq_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  simp only [ZMod.dft_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,sub_mul,one_mul,hshift]

theorem variation_coeff (f : ZMod q → ℝ) (a : ZMod q) :
    4*(radius a:ℝ)*‖coeff (fun x => (f x:ℂ)) a‖ ≤ AffineWalkVariation.variation f := by
  let F := fun x => (f x:ℂ)
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hnorm : ∀ z : ZMod q, ‖ZMod.stdAddChar z‖=1 := fun z => by
    rw [ZMod.stdAddChar_apply]
    exact (ZMod.toCircle z).norm_coe
  have hupper : ‖ZMod.dft (fun x => F (x+1)-F x) a‖ ≤ AffineWalkVariation.variation f := by
    rw [ZMod.dft_apply]
    apply (norm_sum_le ..).trans
    simp only [smul_eq_mul,norm_mul,hnorm,one_mul,F,←Complex.ofReal_sub,Complex.norm_real]
    exact le_rfl
  rw [shift_identity,norm_mul] at hupper
  have hle := (mul_le_mul_of_nonneg_right (chord_lower a) (norm_nonneg (ZMod.dft F a))).trans hupper
  change 4*(radius a:ℝ)*‖(q:ℂ)⁻¹*ZMod.dft F a‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  convert hle using 1; ring

end
end Dedekind.GeneralFourier
