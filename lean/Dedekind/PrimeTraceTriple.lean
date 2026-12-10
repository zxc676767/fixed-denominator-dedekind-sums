import Dedekind.PrimeTraceFiber
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Transverse trace constraints for the middle matrix in a triple product -/

open Finset Matrix
open scoped Classical
namespace Dedekind.PrimeTrace

open Nonsplit (Mat SL)
variable {K : Type*} [Field K]

def leftTrace (a : Mat K) : Mat K →ₗ[K] K where
  toFun x := (a*x).trace
  map_add' x y := by rw [mul_add,Matrix.trace_add]
  map_smul' c x := by rw [mul_smul_comm,Matrix.trace_smul]; rfl

def adjTwo : Mat K →ₗ[K] Mat K where
  toFun x := x.trace • (1:Mat K)-x
  map_add' x y := by rw [Matrix.trace_add,add_smul]; abel
  map_smul' c x := by rw [Matrix.trace_smul,smul_sub,smul_smul]; rfl

theorem adjTwo_eq (x : Mat K) : adjTwo x=x.adjugate := by
  ext i j
  change (x.trace • (1:Mat K)-x) i j=_
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two,Matrix.adjugate_fin_two]

def three (a b c : Mat K) : Mat K →ₗ[K] K×K×K :=
  (leftTrace a).prod (((leftTrace b).comp adjTwo).prod ((leftTrace c).comp adjTwo))

def Transverse (a b c : Mat K) : Prop := Submodule.span K ({1,a,b,c} : Set (Mat K))=⊤

private theorem trace_separates (w : Mat K) (h : ∀ x : Mat K, (x*w).trace=0) : w=0 := by
  ext i j
  have hx := h (Matrix.single j i 1)
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single] using hx

theorem transverse_section (a b c : Mat K) (ht : Transverse a b c) (S : Finset (Mat K))
    (hS : ∀ y∈S, three a b c y=three a b c 1 ∧ y.det=1) : S.card≤2 := by
  apply section_card_le_two (three a b c) 1 _ S (fun y hy => ⟨(hS y hy).1, by simpa using (hS y hy).2⟩)
  intro w hw hpol
  have hwtr : w.trace=0 := by simpa [detPolar,Matrix.trace_fin_two,add_comm] using hpol
  have hadj : adjTwo w = -w := by change w.trace • (1:Mat K)-w = _; rw [hwtr,zero_smul,zero_sub]
  have ha : (a*w).trace=0 := congrArg Prod.fst hw
  have hb : (b*adjTwo w).trace=0 := congrArg (fun t : K×K×K => t.2.1) hw
  have hc : (c*adjTwo w).trace=0 := congrArg (fun t : K×K×K => t.2.2) hw
  rw [hadj,mul_neg,Matrix.trace_neg,neg_eq_zero] at hb hc
  have hout : Submodule.span K ({1,a,b,c}:Set (Mat K)) ≤ LinearMap.ker (leftTrace w) := by
    apply Submodule.span_le.mpr
    intro x hx
    change (w*x).trace=0
    rw [Matrix.trace_mul_comm]
    rcases hx with rfl|rfl|rfl|hx
    · simpa using hwtr
    · exact ha
    · exact hb
    · rw [Set.mem_singleton_iff.mp hx]; exact hc
  rw [ht] at hout
  apply trace_separates w
  intro x
  rw [Matrix.trace_mul_comm]
  exact hout (Submodule.mem_top)

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def tr (x : SL p) : F := x.val.trace

theorem tr_conjugate (g x : SL p) : tr (g*x*g⁻¹)=tr x := by
  change (g.val*x.val*(g⁻¹).val).trace=x.val.trace
  rw [Matrix.trace_mul_cycle,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel]
  simp

/-- Every ordered triple contributing to the same two products is determined by
its middle entry. A transverse triple bounds the entire fiber by two. -/
theorem triple_fiber_card (x y z a b : SL p)
    (htrans : Transverse y.val (((a*y)⁻¹*x*(a*y)).val) ((b*z*b⁻¹).val))
    (S : Finset (SL p × SL p × SL p))
    (hS : ∀ t∈S, tr t.1=tr x ∧ tr t.2.1=tr y ∧ tr t.2.2=tr z ∧
      t.1*a*t.2.1=x*a*y ∧ t.2.1*b*t.2.2=y*b*z) : S.card≤2 := by
  classical
  let f := fun t : SL p × SL p × SL p => (y⁻¹*t.2.1).val
  have hinj : Set.InjOn f S := by
    rintro ⟨u,v,w⟩ h₁ ⟨u',v',w'⟩ h₂ he
    obtain ⟨_,_,_,h₁a,h₁b⟩ := hS _ h₁
    obtain ⟨_,_,_,h₂a,h₂b⟩ := hS _ h₂
    have hv : v=v' := mul_left_cancel (show y⁻¹*v=y⁻¹*v' from Subtype.ext he)
    subst v'
    have hu : u=u' := mul_right_cancel (mul_right_cancel (h₁a.trans h₂a.symm))
    have hw : w=w' := mul_left_cancel (h₁b.trans h₂b.symm)
    simp [hu,hw]
  rw [←Finset.card_image_of_injOn hinj]
  apply transverse_section _ _ _ htrans
  intro Y hY
  obtain ⟨⟨u,v,w⟩,ht,rfl⟩ := Finset.mem_image.mp hY
  obtain ⟨ht₁,ht₂,ht₃,he₁,he₂⟩ := hS _ ht
  let B := y⁻¹*v
  let C := (a*y)⁻¹*x*(a*y)
  let D := b*z*b⁻¹
  have hu : u=x*a*y*v⁻¹*a⁻¹ := by
    calc u = (u*a*v)*v⁻¹*a⁻¹ := by group
         _ = _ := by rw [he₁]
  have hw : w=b⁻¹*v⁻¹*(y*b*z) := by
    calc w = b⁻¹*v⁻¹*(v*b*w) := by group
         _ = _ := by rw [he₂]
  have hlin₁ : tr (y*B)=tr y := by simpa [B] using ht₂
  have hlin₂ : tr (C*B⁻¹)=tr C := by
    have h : C*B⁻¹=(a*y)⁻¹*u*((a*y)⁻¹)⁻¹ := by rw [hu]; dsimp only [C,B]; group
    rw [h,tr_conjugate,ht₁]
    exact (by simpa [C] using (tr_conjugate (a*y)⁻¹ x).symm)
  have hlin₃ : tr (D*B⁻¹)=tr D := by
    have h : D*B⁻¹=(b*z)*w*(b*z)⁻¹ := by rw [hw]; dsimp only [D,B]; group
    rw [h,tr_conjugate,ht₃]; exact (tr_conjugate b z).symm
  refine ⟨?_,B.property⟩
  change (leftTrace y.val B.val, leftTrace C.val (adjTwo B.val),leftTrace D.val (adjTwo B.val)) =
    (leftTrace y.val 1,leftTrace C.val (adjTwo 1),leftTrace D.val (adjTwo 1))
  rw [adjTwo_eq,adjTwo_eq,Matrix.adjugate_one]
  change (tr (y*B),tr (C*B⁻¹),tr (D*B⁻¹))=((y.val*1).trace,(C.val*1).trace,(D.val*1).trace)
  simp only [mul_one,hlin₁,hlin₂,hlin₃]; rfl

end Dedekind.PrimeTrace
