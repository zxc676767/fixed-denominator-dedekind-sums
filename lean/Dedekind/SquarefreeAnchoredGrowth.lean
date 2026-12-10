import Dedekind.SquarefreeBlockGrowth

/-! # Keeping a separate coordinate fixed while correcting all the other coordinates -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

noncomputable section

variable {G T : Type*} [Group G] [Group T] {ι : Type*} [Fintype ι]
  {K : ι → Type*} [∀ i,Group (K i)]

private theorem concatenate {P : Set G} {n m : ℕ} {x y : G} (hx : x∈P^n) (hy : y∈P^m) :
    x*y∈P^(n+m) := pow_add P n m ▸ Set.mul_mem_mul hx hy

/-- A whole tuple with uncontrolled anchor and single-coordinate lifts fixing the
anchor suffice. Only the ordinary target groups need bounded commutator width. -/
theorem anchor_tuple (π : ∀ i, G →* K i) (φ : G →* T) {P : Set G} (hP : P⁻¹=P)
    {N n w : ℕ} (hwidth : ∀ i,∀ t : K i,t∈(commutators (K i))^w)
    (hwhole : ∀ v : (∀ i,K i), ∃ g∈P^N,∀ i,π i g=v i)
    (hsingle : ∀ i,∀ t : K i, ∃ g∈P^n,π i g=t ∧ φ g=1) (v : ∀ i,K i) :
    ∃ g∈P^((N+n+N+n)*w*Fintype.card ι), φ g=1 ∧ ∀ i,π i g=v i := by
  let W := N+n+N+n
  have singleComm (i : ι) (z : K i) (hz : z∈commutators (K i)) :
      ∃ g∈P^W, φ g=1 ∧ π i g=z ∧ ∀ j,j≠i → π j g=1 := by
    obtain ⟨a,b,rfl⟩ := hz
    obtain ⟨x,hx,hxt⟩ := hwhole (Function.update (fun j => (1:K j)) i a)
    obtain ⟨y,hy,hyb,hyφ⟩ := hsingle i b
    refine ⟨comm x y,concatenate (concatenate (concatenate hx hy) (DenseGroup.inv_mem_word hP hx))
      (DenseGroup.inv_mem_word hP hy),by simp [comm,hyφ],by simp [comm,hxt,hyb],?_⟩
    intro j hj
    simp [comm,hxt,Function.update_of_ne hj]
  have isolated (i : ι) (k : ℕ) (z : K i) (hz : z∈(commutators (K i))^k) :
      ∃ g∈P^(W*k), φ g=1 ∧ π i g=z ∧ ∀ j,j≠i → π j g=1 := by
    induction k generalizing z with
    | zero =>
      obtain rfl : z=1 := by simpa only [pow_zero,Set.mem_one] using hz
      exact ⟨1,by simp,by simp,by simp,fun _ _ => map_one _⟩
    | succ k ih =>
      rw [pow_succ] at hz
      obtain ⟨a,ha,b,hb,rfl⟩ := hz
      obtain ⟨x,hx,hφ,hxᵢ,hxj⟩ := ih a ha
      obtain ⟨y,hy,hyφ,hyᵢ,hyj⟩ := singleComm i b hb
      exact ⟨x*y,by rw [Nat.mul_succ]; exact concatenate hx hy,by simp [hφ,hyφ],by simp [hxᵢ,hyᵢ],
        fun j hj => by simp [hxj j hj,hyj j hj]⟩
  have collect (s : Finset ι) : ∃g∈P^(W*w*s.card), φ g=1 ∧ ∀ j,π j g=if j∈s then v j else 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx,hφ,hxt⟩ := ih
      obtain ⟨y,hy,hyφ,hyi,hyj⟩ := isolated i w (v i) (hwidth i (v i))
      refine ⟨x*y,by rw [card_insert_of_notMem hi,Nat.mul_succ]; exact concatenate hx hy,by simp [hφ,hyφ],?_⟩
      intro j
      by_cases he : j=i
      · subst j; simp [hxt,hi,hyi]
      · simp [hxt,hyj j he,he]
  simpa only [W,card_univ,mem_univ,if_true] using collect univ

omit [Fintype ι] in
/-- An independent anchor lift may change every ordinary coordinate; a word
fixing the anchor restores the desired tuple. -/
theorem anchor_correct (π : ∀ i,G →* K i) (φ : G →* T) {P : Set G} {m n : ℕ} {z : T}
    (hlift : ∃g∈P^m,φ g=z) (htuple : ∀ v : (∀ i,K i),∃g∈P^n,φ g=1 ∧ ∀ i,π i g=v i) (v : ∀ i,K i) :
    ∃ g∈P^(m+n),φ g=z ∧ ∀ i,π i g=v i := by
  obtain ⟨x,hx,hz⟩ := hlift
  obtain ⟨y,hy,hyz,hyv⟩ := htuple (fun i => (π i x)⁻¹*v i)
  exact ⟨x*y,concatenate hx hy,by simp [hz,hyz],fun i => by simp [hyv i]⟩

end
end Dedekind.BlockGrowth
