import Dedekind.PrimeTraceSelection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # A trace-class non-concentration bound for sets with two short shear generators -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.PrimeTrace
open Nonsplit (SL upperElement)
open Conductor (lowerElement)
open PrimeOrbit (IsScalar words words_card)
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "G" => SL p

set_option maxHeartbeats 1600000 in
/-- The two products use the same finite set of conjugating words for all
triples, including the exceptional fibers of any individual pair of words. -/
theorem trace_class_count {u v : F} (hu : u≠0) (hv : v≠0) (h2 : (2:F)≠0)
    (B V : Finset G) (t₀ : F) (ht : ∀ x∈B,tr x=t₀) (hn : ∀ x∈B,¬IsScalar x.val)
    (hp : ∀ s∈words (upperElement p u) (lowerElement p v) 4, ∀ x∈B, ∀ y∈B,
      x*s⁻¹*y∈V ∧ x*s*y∈V) : B.card^3≤2*81^2*V.card^2 := by
  classical
  let T := words (upperElement p u) (lowerElement p v) 4
  let X := B ×ˢ (B ×ˢ B)
  let I := (T ×ˢ T) ×ˢ (V ×ˢ V)
  let fiber (i : (G×G)×(G×G)) := X.filter fun w =>
    w.1*i.1.1⁻¹*w.2.1=i.2.1 ∧ w.2.1*i.1.2*w.2.2=i.2.2 ∧
    Transverse w.2.1.val (((i.1.1⁻¹*w.2.1)⁻¹*w.1*(i.1.1⁻¹*w.2.1)).val)
      ((i.1.2*w.2.2*i.1.2⁻¹).val)
  have cover : X⊆I.biUnion fiber := by
    rintro ⟨x,y,z⟩ hmem
    obtain ⟨hx,hy,hz⟩ := (show x∈B ∧ y∈B ∧ z∈B by simpa only [X,mem_product] using hmem)
    obtain ⟨s,hs,t,ht',hor⟩ := select_conjugators hu hv h2 x y z (hn x hx) (hn y hy) (hn z hz)
    apply mem_biUnion.mpr
    refine ⟨((s,t),(x*s⁻¹*y,y*t*z)),?_,?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨hs,ht'⟩,mem_product.mpr
        ⟨(hp _ hs x hx y hy).1,(hp _ ht' y hy z hz).2⟩⟩
    · apply mem_filter.mpr
      exact ⟨hmem,rfl,rfl,hor⟩
  have small (i) (_ : i∈I) : (fiber i).card≤2 := by
    by_cases he : (fiber i).Nonempty
    · obtain ⟨⟨x,y,z⟩,hx⟩ := he
      obtain ⟨hX,ha,hb,hgood⟩ := mem_filter.mp hx
      obtain ⟨h₁,h₂,h₃⟩ := (show x∈B ∧ y∈B ∧ z∈B by simpa only [X,mem_product] using hX)
      apply triple_fiber_card x y z i.1.1⁻¹ i.1.2 hgood
      rintro ⟨x',y',z'⟩ hy
      obtain ⟨hY,ha',hb',_⟩ := mem_filter.mp hy
      obtain ⟨h₄,h₅,h₆⟩ := (show x'∈B ∧ y'∈B ∧ z'∈B by simpa only [X,mem_product] using hY)
      exact ⟨(ht _ h₄).trans (ht _ h₁).symm,(ht _ h₅).trans (ht _ h₂).symm,
        (ht _ h₆).trans (ht _ h₃).symm,ha'.trans ha.symm,hb'.trans hb.symm⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hT : T.card≤81 := words_card _ _ 4
  calc
    _ = X.card := by simp [X,pow_succ,mul_assoc]
    _ ≤ (I.biUnion fiber).card := Finset.card_le_card cover
    _ ≤ I.card*2 := Finset.card_biUnion_le_card_mul _ _ _ small
    _ ≤ _ := by
      simp only [I,Finset.card_product]
      calc
        _ ≤ (81*81)*(V.card*V.card)*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hT hT))
        _ = _ := by ring

end Dedekind.PrimeTrace
