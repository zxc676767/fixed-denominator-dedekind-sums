import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Group

/-! # Words in the conjugates of one element and its inverse -/

open scoped Pointwise
namespace Dedekind.NormalWord

variable {G : Type*} [Group G]

def letters (x : G) : Set G :=
  {y | y=1 ∨ ∃ a z : G, (z=x ∨ z=x⁻¹) ∧ y=a*z*a⁻¹}

theorem one_mem (x : G) : 1∈letters x := Or.inl rfl

theorem self_mem (x : G) : x∈letters x :=
  Or.inr ⟨1,x,Or.inl rfl,by simp⟩

theorem conjugate_letter {x y : G} (a : G) (h : y∈letters x) : a*y*a⁻¹∈letters x := by
  rcases h with rfl|⟨b,z,hz,rfl⟩
  · simpa using one_mem x
  · exact Or.inr ⟨a*b,z,hz,by group⟩

theorem inverse_letter {x y : G} (h : y∈letters x) : y⁻¹∈letters x := by
  rcases h with rfl|⟨b,z,hz,rfl⟩
  · simpa using one_mem x
  · refine Or.inr ⟨b,z⁻¹,?_,by group⟩
    rcases hz with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl (inv_inv x)

theorem conjugate {x y : G} (n : ℕ) (a : G) (h : y∈letters x^n) :
    a*y*a⁻¹∈letters x^n := by
  induction n generalizing y with
  | zero =>
    obtain rfl : y=1 := by simpa using h
    simp
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    exact ⟨_,ih hu,_,conjugate_letter a hv,by group⟩

theorem inverse {x y : G} (n : ℕ) (h : y∈letters x^n) : y⁻¹∈letters x^n := by
  have he : (letters x)⁻¹=letters x := by
    ext z
    change z⁻¹∈letters x ↔ z∈letters x
    exact ⟨fun h => by simpa using inverse_letter h,inverse_letter⟩
  have hn : (letters x^n)⁻¹=letters x^n := by rw [←inv_pow,he]
  rw [←hn]
  simpa using h

/-- Commuting a word with any element doubles its conjugate length. -/
theorem comm {x y : G} (n : ℕ) (a : G) (h : y∈letters x^n) :
    y*a*y⁻¹*a⁻¹∈letters x^(n+n) := by
  rw [pow_add]
  exact ⟨_,h,_,conjugate n a (inverse n h),by group⟩

/-- Prefixing and suffixing a controlled generator by actual lifts of
conjugators preserves a second coordinate equal to the identity. -/
theorem realize {T B : Type*} [Group T] [Group B] (π : G →* T) (ψ : G →* B)
    (P : Set G) (h1 : 1∈P) (hs : P⁻¹=P) {n : ℕ} (x : G) (hx : x∈P^n)
    (hxB : ψ x=1) (onto : ∀ t : T, ∃ p∈P,π p=t) (k : ℕ) :
    ∀ t∈letters (π x)^k, ∃ z∈P^((n+2)*k),π z=t ∧ ψ z=1 := by
  have hi {j : ℕ} {z : G} (hz : z∈P^j) : z⁻¹∈P^j := by
    have hh : (P^j)⁻¹=P^j := by rw [←inv_pow,hs]
    rw [←hh]; simpa using hz
  have letter {t : T} (ht : t∈letters (π x)) : ∃ z∈P^(n+2),π z=t ∧ ψ z=1 := by
    rcases ht with rfl|⟨a,t,ht,rfl⟩
    · exact ⟨1,by simpa using (Set.pow_mem_pow h1 : (1:G)^(n+2)∈P^(n+2)),map_one _,map_one _⟩
    obtain ⟨b,hb,rfl⟩ := onto a
    have hr (v : G) (hv : v∈P^n) (hvb : ψ v=1) :
        ∃ z∈P^(n+2), π z=π b*π v*(π b)⁻¹ ∧ ψ z=1 := by
      refine ⟨b*v*b⁻¹,?_,by simp,by simp [hvb]⟩
      have hb' : b⁻¹∈P := by simpa only [pow_one] using hi (j:=1) (by simpa using hb)
      rw [show n+2=1+n+1 by omega,pow_add,pow_add,pow_one]
      exact Set.mul_mem_mul (Set.mul_mem_mul hb hv) hb'
    rcases ht with rfl|rfl
    · exact hr x hx hxB
    · simpa only [map_inv] using hr x⁻¹ (hi hx) (by simp [hxB])
  induction k with
  | zero =>
    intro t ht
    obtain rfl : t=1 := by simpa using ht
    exact ⟨1,by simp,map_one _,map_one _⟩
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht
    obtain ⟨u,hu,v,hv,rfl⟩ := ht
    obtain ⟨a,ha,he,hA⟩ := ih _ hu
    obtain ⟨b,hb,hf,hB⟩ := letter hv
    exact ⟨a*b,by rw [Nat.mul_succ,pow_add]; exact Set.mul_mem_mul ha hb,
      by simp [he,hf],by simp [hA,hB]⟩

end Dedekind.NormalWord
