import Dedekind.NormalWord
import Dedekind.NormalGenerationMatrix

/-! # Twenty-eight conjugates generate the whole local special linear group -/

open scoped Classical Pointwise
namespace Dedekind.NormalGeneration
open Nonsplit (SL)
open DenseGroup (U V)
open NormalWord (letters)
noncomputable section

private theorem negU {M : ℕ} (t : ZMod M) : U M (-t)=(U M t)⁻¹ :=
  DenseGroup.shear_neg true M t

private theorem negV {M : ℕ} (t : ZMod M) : V M (-t)=(V M t)⁻¹ :=
  DenseGroup.shear_neg false M t

private theorem addV {M : ℕ} (s t : ZMod M) : V M (s+t)=V M s*V M t :=
  DenseGroup.shear_add false M s t

/-- A unit lower-left entry in one conjugate suffices. This form also
holds over composite residue rings with 2 and 15 invertible. -/
theorem unit_pivot {M : ℕ} [NeZero M] (h₂ : IsUnit (2:ZMod M)) (h₁₅ : IsUnit (15:ZMod M))
    {x y₀ : SL M} (hy₀ : y₀∈letters x) (hc₀ : IsUnit (y₀ 1 0)) (g : SL M) :
    g∈letters x^28 := by
  let c := hc₀.unit
  let ci : ZMod M := (c⁻¹:(ZMod M)ˣ)
  have hc : (c:ZMod M)=y₀ 1 0 := hc₀.unit_spec
  have hci : ci*(c:ZMod M)=1 := c.inv_mul
  let k := -(y₀ 0 0)*ci
  let y := U M k*y₀*U M (-k)
  have hy : y∈letters x := by simpa only [y,negU] using NormalWord.conjugate_letter (U M k) hy₀
  obtain ⟨hya,hyc⟩ := NormalMatrix.upper_change y₀ k
  change y 0 0=_ at hya
  change y 1 0=_ at hyc
  have hzero : y 0 0=0 := by rw [hya,←hc]; dsimp [k]; linear_combination -(y₀ 0 0)*hci
  let v₂ := h₂.unit
  let d : ZMod M := 3*((v₂⁻¹:(ZMod M)ˣ):ZMod M)
  have htwo : (2:ZMod M)*((v₂⁻¹:(ZMod M)ˣ):ZMod M)=1 := h₂.unit_spec ▸ v₂.mul_inv
  have hd : 2*d=3 := by dsimp [d]; linear_combination 3*htwo
  let w := -(c:ZMod M)*d
  let t := ci*d
  let s := -2*ci
  have hw : w=-(y 1 0)^2*t := by
    rw [hyc,←hc]
    dsimp only [w,t]
    linear_combination (c:ZMod M)*d*hci
  have hs : s*w=3 := by
    dsimp only [s,w]
    linear_combination 2*d*hci+hd
  have ht : 4*t+3*s=0 := by dsimp only [t,s]; linear_combination 2*ci*hd
  have he : y*U M t*y⁻¹=V M w := by rw [NormalMatrix.exchange y hzero hw]; group
  have hword : V M w*U M (-t)∈letters x^2 := by
    have hin := NormalWord.comm 1 (U M t) (show y∈letters x^1 by simpa using hy)
    simpa only [he,negU] using hin
  let z := U M s*(V M w*U M (-t))*U M (-s)
  have hz : z∈letters x^2 := by
    simpa only [z,negU s] using NormalWord.conjugate 2 (U M s) hword
  obtain ⟨ha,hb⟩ := NormalMatrix.triangular_shape hs ht
  change z 0 0=4 at ha
  change z 0 1=0 at hb
  have hv (b : ZMod M) : V M b∈letters x^4 := by
    let u := h₁₅.unit
    let a := b*((u⁻¹:(ZMod M)ˣ):ZMod M)
    have h15 : (15:ZMod M)*((u⁻¹:(ZMod M)ˣ):ZMod M)=1 := h₁₅.unit_spec ▸ u.mul_inv
    have hn : 16*a+-a=b := by dsimp only [a]; linear_combination b*h15
    have hscale := NormalMatrix.lower_scale z ha hb a
    have hconj : z⁻¹*V M a*z=V M (16*a) := by rw [mul_assoc,←hscale]; group
    have hword' := NormalWord.comm 2 (V M a) (NormalWord.inverse 2 hz)
    rw [inv_inv,hconj,←negV,←addV,hn] at hword'
    exact hword'
  have hu (b : ZMod M) : U M b∈letters x^4 := by
    let W := Conductor.weyl M
    have he' : W⁻¹*V M (-b)*W=U M b := by
      dsimp only [W]
      rw [mul_assoc,←NormalMatrix.axis b]; group
    have hw' := NormalWord.conjugate 4 W⁻¹ (hv (-b))
    rwa [inv_inv,he'] at hw'
  have hsub : Subsingleton (SL (M.gcd (1^2))) := by
    rw [show M.gcd (1^2)=1 by simp]
    refine ⟨fun a b => Subtype.ext ?_⟩; ext i j; exact Subsingleton.elim _ _
  have hfinal : g∈(letters x^4)^7 := by
    apply DenseGroup.kernel_subset_seven_shears (M:=M) 1 (letters x^4)
      (fun b => by simpa using hu b) (fun b => by simpa using hv b)
    exact @Subsingleton.elim _ hsub _ _
  simpa only [←pow_mul] using hfinal

end
end Dedekind.NormalGeneration
