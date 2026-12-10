import Dedekind.DenseGroupElimination

/-! # Isolating coordinates of a short group word by iterated commutators -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

noncomputable section

def comm {G : Type*} [Group G] (a b : G) := a*b*a⁻¹*b⁻¹

def commutators (G : Type*) [Group G] : Set G := {g | ∃ a b : G, g=comm a b}

variable {G : Type*} [Group G] {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)]

/-- A target coordinate is free while the coordinates in `s` are fixed at the identity. -/
def realizes (π : ∀ i, G →* K i) (P : Set G) (n : ℕ) (i : ι) (s : Finset ι) : Prop :=
  ∀ t : K i, ∃ g∈P^n, π i g=t ∧ ∀ j∈s,π j g=1

private theorem append_word {P : Set G} {n m : ℕ} {u v : G} (hu : u∈P^n) (hv : v∈P^m) :
    u*v∈P^(n+m) := pow_add P n m ▸ Set.mul_mem_mul hu hv

private theorem pad {P : Set G} (h1 : 1∈P) {n m : ℕ} (hn : n ≤ m) : P^n⊆P^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x hx
  have ho : (1:G)∈P^k := by simpa only [one_pow] using (Set.pow_mem_pow h1 : (1:G)^k∈P^k)
  simpa only [mul_one] using append_word hx ho

/-- Two independent prescribed coordinates can be killed simultaneously. Their
uncontrolled coordinates are arbitrary and no measure is involved. -/
theorem join {π : ∀ i,G →* K i} {P : Set G} (hP : P⁻¹=P) {i : ι} {s t : Finset ι}
    {n m w : ℕ} (hn : realizes π P n i s) (hm : realizes π P m i t)
    (hw : ∀ x : K i, x∈(commutators (K i))^w) :
    realizes π P ((n+m+n+m)*w) i (s∪t) := by
  let N := n+m+n+m
  have one_comm (z : K i) (hz : z∈commutators (K i)) : ∃ g∈P^N, π i g=z ∧ ∀ j∈s∪t,π j g=1 := by
    obtain ⟨a,b,rfl⟩ := hz
    obtain ⟨x,hx,hxa,hxs⟩ := hn a
    obtain ⟨y,hy,hyb,hyt⟩ := hm b
    refine ⟨comm x y,append_word (append_word (append_word hx hy) (DenseGroup.inv_mem_word hP hx))
      (DenseGroup.inv_mem_word hP hy),by simp [comm,hxa,hyb],?_⟩
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · simp [comm,hxs j hj]
    · simp [comm,hyt j hj]
  have many (k : ℕ) (z : K i) (hz : z∈(commutators (K i))^k) :
      ∃ g∈P^(N*k), π i g=z ∧ ∀ j∈s∪t,π j g=1 := by
    induction k generalizing z with
    | zero =>
      obtain rfl : z=1 := by simpa only [pow_zero,Set.mem_one] using hz
      exact ⟨1,by simp,by simp,fun _ _ => map_one _⟩
    | succ k ih =>
      rw [pow_succ] at hz
      obtain ⟨a,ha,b,hb,rfl⟩ := hz
      obtain ⟨x,hx,hxa,hxs⟩ := ih a ha
      obtain ⟨y,hy,hyb,hys⟩ := one_comm b hb
      exact ⟨x*y,by rw [Nat.mul_succ]; exact append_word hx hy,by simp [hxa,hyb],fun j hj => by simp [hxs j hj,hys j hj]⟩
  exact fun x => many w x (hw x)

/-- A bounded number of pair projections suffices, with word length growing
only in the number of coordinates and their commutator width. -/
theorem shield {π : ∀ i,G →* K i} {P : Set G} (hP : P⁻¹=P) (h1 : 1∈P)
    {n w : ℕ} (hw₀ : 0<w) {i : ι} (hw : ∀ x : K i,x∈(commutators (K i))^w)
    (single : ∀ j, j≠i → realizes π P n i {j}) (base : realizes π P n i ∅)
    (s : Finset ι) (hi : i∉s) : realizes π P (n*(4*w)^s.card) i s := by
  induction s using Finset.induction_on with
  | empty => simpa using base
  | @insert j s hj ih =>
    have hji : j≠i := by intro he; subst j; exact hi (mem_insert_self ..)
    have his : i∉s := fun h => hi (mem_insert_of_mem h)
    let M := n*(4*w)^s.card
    have hM : n≤M := Nat.le_mul_of_pos_right n (pow_pos (by omega) _)
    have hj' : realizes π P M i {j} := by
      intro t; obtain ⟨g,hg,he,hkill⟩ := single j hji t
      exact ⟨g,pad h1 hM hg,he,hkill⟩
    have h := join hP hj' (ih his) hw
    change realizes π P ((M+M+M+M)*w) i ({j}∪s) at h
    rw [card_insert_of_notMem hj,pow_succ,←Nat.mul_assoc]
    have he : (M+M+M+M)*w=M*(4*w) := by ring
    simpa only [he,singleton_union] using h

/-- With all but one coordinate removed in each word, concatenate the words
to prescribe an arbitrary tuple in the true image. -/
theorem cover {π : ∀ i,G →* K i} {P : Set G} (hP : P⁻¹=P) (h1 : 1∈P)
    [Fintype ι] {n w : ℕ} (hw₀ : 0<w) (hw : ∀ i,∀ x : K i,x∈(commutators (K i))^w)
    (single : ∀ i j, j≠i → realizes π P n i {j}) (base : ∀ i,realizes π P n i ∅) :
    ∀ v : (∀ i,K i), ∃ g∈P^((n*(4*w)^(Fintype.card ι))*Fintype.card ι), ∀ i,π i g=v i := by
  intro v
  let N := n*(4*w)^(Fintype.card ι)
  have coords (i : ι) : ∃ g∈P^N, π i g=v i ∧ ∀ j,j≠i → π j g=1 := by
    obtain ⟨g,hg,he,hrest⟩ := shield hP h1 hw₀ (hw i) (single i) (base i) (univ.erase i) (notMem_erase i _) (v i)
    have hn : n*(4*w)^(univ.erase i).card≤N := Nat.mul_le_mul_left n
      (Nat.pow_le_pow_right (by omega : 0<4*w) ((card_erase_le ..).trans_eq card_univ))
    exact ⟨g,pad h1 hn hg,he,fun j hji => hrest j (mem_erase.mpr ⟨hji,mem_univ _⟩)⟩
  have assemble (s : Finset ι) : ∃g∈P^(N*s.card),∀ j,π j g=if j∈s then v j else 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx,he⟩ := ih
      obtain ⟨y,hy,hy₁,hy₂⟩ := coords i
      refine ⟨x*y,by rw [card_insert_of_notMem hi,Nat.mul_succ]; exact append_word hx hy,?_⟩
      intro j
      by_cases hji : j=i
      · subst j; simp [he,hi,hy₁]
      · simp [he,hy₂ j hji,hji]
  simpa only [card_univ,mem_univ,if_true] using assemble univ

end
end Dedekind.BlockGrowth
