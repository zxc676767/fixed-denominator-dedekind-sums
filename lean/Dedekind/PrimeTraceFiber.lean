import Dedekind.Nonsplit
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Finite trace fibers on the determinant-one quadric -/

open Finset Matrix
namespace Dedekind.PrimeTrace

open Nonsplit (Mat)
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The coefficient linear in the displacement of a two-by-two determinant. -/
def detPolar (y : Mat K) : Mat K →ₗ[K] K where
  toFun x := y 0 0*x 1 1+x 0 0*y 1 1-y 0 1*x 1 0-x 0 1*y 1 0
  map_add' x z := by simp only [Matrix.add_apply]; ring
  map_smul' c x := by simp [Matrix.smul_apply]; ring

theorem det_translate (y x : Mat K) : (y+x).det=y.det+detPolar y x+x.det := by
  simp only [Matrix.det_fin_two,Matrix.add_apply,detPolar,LinearMap.coe_mk,AddHom.coe_mk]; ring

theorem det_scalar (c : K) (x : Mat K) : (c • x).det=c^2*x.det := by
  simp only [Matrix.det_fin_two,Matrix.smul_apply,smul_eq_mul]; ring

/-- Three affine linear trace constraints leave at most two determinant-one
matrices as soon as their common direction is transverse at one solution. -/
theorem section_card_le_two (f : Mat K →ₗ[K] E) (y : Mat K)
    (htrans : ∀ w, f w=0 → detPolar y w=0 → w=0) (S : Finset (Mat K))
    (hS : ∀ z∈S, f z=f y ∧ z.det=y.det) : S.card≤2 := by
  classical
  let L := detPolar y
  have facts {z} (hz : z∈S) : f (z-y)=0 ∧ L (z-y)+(z-y).det=0 := by
    have h := det_translate y (z-y)
    rw [add_sub_cancel] at h
    exact ⟨by rw [map_sub,(hS z hz).1,sub_self], by
      change detPolar y (z-y)+(z-y).det=0
      linear_combination (hS z hz).2-h⟩
  by_cases h : ∃ z∈S, z≠y
  · obtain ⟨z,hz,hzy⟩ := h
    have fu := facts hz
    let u := z-y
    have hu : u≠0 := sub_ne_zero.mpr hzy
    have hLu : L u≠0 := fun h => hu (htrans _ fu.1 h)
    have hdu : u.det≠0 := by
      intro h; apply hLu; have h' := fu.2
      change L u+u.det=0 at h'; rwa [h,add_zero] at h'
    apply (card_le_card (t:={y,z}) ?_).trans card_le_two
    intro a ha
    by_cases hay : a=y
    · simp [hay]
    have fv := facts ha
    let v := a-y
    let c := L v/L u
    have hc : c*L u=L v := div_mul_cancel₀ _ hLu
    have hf : f (v-c • u)=0 := by rw [map_sub,map_smul,fv.1,fu.1,smul_zero,sub_zero]
    have hL : L (v-c • u)=0 := by rw [map_sub,map_smul,smul_eq_mul,hc,sub_self]
    have hvc : v=c • u := sub_eq_zero.mp (htrans _ hf hL)
    have hc0 : c≠0 := by
      intro h; apply sub_ne_zero.mpr hay
      change v=0; rw [hvc,h,zero_smul]
    have he : c*L u+c^2*u.det=0 := by
      have hv := fv.2
      change L v+v.det=0 at hv
      rwa [←hc, hvc, det_scalar] at hv
    have hr : c*(c-1)*u.det=0 := by
      have hsum := fu.2
      change L u+u.det=0 at hsum
      linear_combination he-c*hsum
    have hc1 := sub_eq_zero.mp (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hdu) |>.resolve_left hc0)
    have hva : a-y=z-y := by change v=u; rw [hvc,hc1,one_smul]
    have haz : a=z := by simpa only [sub_add_cancel] using congrArg (fun t => t+y) hva
    simp [haz]
  · push_neg at h
    apply (card_le_card (t:={y}) ?_).trans (by simp)
    exact fun a ha => mem_singleton.mpr (h a ha)

end Dedekind.PrimeTrace
