import Dedekind.NormalWord
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # A three-letter section defect witnessed by a coprime exponent -/

open scoped Classical Pointwise
namespace Dedekind.NormalWord

variable {G B T : Type*} [Group G] [Group B] [Group T]

/-- If the second coordinate satisfies an exponent law which fails on
the first-coordinate generators, a three-letter word separates the two. -/
theorem short_defect (σ : G→*T) (ψ : G→*B) (P : Set G) (h1 : 1∈P) (hs : P⁻¹=P)
    (onto : ∀ b : B, ∃ g∈P,ψ g=b) (N : ℕ) (kill : ∀ b : B,b^N=1)
    (witness : ∃ g∈P,(σ g)^N≠1) : ∃ g∈P^3,ψ g=1 ∧ σ g≠1 := by
  classical
  by_contra hn
  have clean {g : G} (hg : g∈P^3) (he : ψ g=1) : σ g=1 := by
    by_contra h
    exact hn ⟨g,hg,he,h⟩
  let L := fun b : B => (onto b).choose
  have hL (b : B) : L b∈P ∧ ψ (L b)=b := (onto b).choose_spec
  have invP {g : G} (h : g∈P) : g⁻¹∈P := by rw [←hs]; simpa using h
  have three {x y z : G} (hx : x∈P) (hy : y∈P) (hz : z∈P) : x*y*z⁻¹∈P^3 := by
    rw [pow_succ,pow_two]
    exact Set.mul_mem_mul (Set.mul_mem_mul hx hy) (invP hz)
  let f := fun b : B => σ (L b)
  have hmul (b c : B) : f (b*c)=f b*f c := by
    have hh := clean (three (hL b).1 (hL c).1 (hL (b*c)).1)
      (by rw [map_mul,map_mul,map_inv,(hL b).2,(hL c).2,(hL (b*c)).2]; group)
    have hrel : σ (L b)*σ (L c)*(σ (L (b*c)))⁻¹=1 := by simpa only [map_mul,map_inv] using hh
    exact (mul_inv_eq_one.mp hrel).symm
  let φ : B→*T := MonoidHom.mk' f hmul
  obtain ⟨g,hg,hw⟩ := witness
  have hh := clean (three hg h1 (hL (ψ g)).1) (by simp [(hL (ψ g)).2])
  have he : σ g=φ (ψ g) := by
    simpa only [φ,f,map_mul,map_inv,map_one,mul_one,mul_inv_eq_one] using hh
  apply hw
  rw [he,←map_pow,kill,map_one]

end Dedekind.NormalWord
