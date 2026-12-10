import Dedekind.PrimeOrbitSpan

/-! # A fixed list of short conjugators works for every nonscalar matrix -/

open Finset Matrix
open scoped Classical
namespace Dedekind.PrimeOrbit

open Nonsplit (SL Mat upperElement)
open Conductor (lowerElement)
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "M" => Mat (ZMod p)

noncomputable section

def words {G : Type*} [Group G] (g h : G) : ℕ → Finset G
  | 0 => {1}
  | n+1 => let s := words g h n; s ∪ s.image (g*·) ∪ s.image (h*·)

theorem word_mono {G : Type*} [Group G] (g h : G) (n : ℕ) : words g h n⊆words g h (n+1) :=
  fun _ ht => mem_union_left _ (mem_union_left _ ht)

theorem unit_word {G : Type*} [Group G] (g h : G) (n : ℕ) : (1:G)∈words g h n := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact word_mono g h n ih

theorem words_card {G : Type*} [Group G] (g h : G) (n : ℕ) : (words g h n).card≤3^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    let s := words g h n
    have h₁ := Finset.card_union_le (s ∪ s.image (g*·)) (s.image (h*·))
    have h₂ := Finset.card_union_le s (s.image (g*·))
    have h₃ := Finset.card_image_le (s:=s) (f:=fun x => g*x)
    have h₄ := Finset.card_image_le (s:=s) (f:=fun x => h*x)
    change s.card≤_ at ih
    change (s ∪ s.image (g*·) ∪ s.image (h*·)).card≤_
    rw [pow_succ]; omega

def orbitSpan (g h : SL p) (x : M) (n : ℕ) : Submodule F M :=
  Submodule.span F (insert 1 ((fun a => adjoint a x) '' (words g h n : Set (SL p))))

theorem span_unit (g h : SL p) (x : M) (n : ℕ) : (1:M)∈orbitSpan g h x n :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem span_seed (g h : SL p) (x : M) (n : ℕ) : x∈orbitSpan g h x n := by
  apply Submodule.subset_span
  refine Set.mem_insert_of_mem _ ⟨1,unit_word g h n,?_⟩
  simp [adjoint_apply]

theorem orbitSpan_mono (g h : SL p) (x : M) (n : ℕ) : orbitSpan g h x n≤orbitSpan g h x (n+1) :=
  Submodule.span_mono (Set.insert_subset_insert (Set.image_mono (word_mono g h n)))

private theorem advance (g h a : SL p) (x : M) (n : ℕ)
    (hstep : ∀ t∈words g h n, a*t∈words g h (n+1)) :
    orbitSpan g h x n ≤ (orbitSpan g h x (n+1)).comap (adjoint a) := by
  apply Submodule.span_le.mpr
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨t,ht,rfl⟩
  · change adjoint a (1:M)∈orbitSpan g h x (n+1); rw [adjoint_unit]; exact span_unit g h x (n+1)
  · change adjoint a (adjoint t x)∈orbitSpan g h x (n+1)
    rw [←adjoint_mul]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨a*t,hstep t ht,rfl⟩)

theorem short_span {u v : F} (hu : u≠0) (hv : v≠0) (h2 : (2:F)≠0) (x : M) (hx : ¬IsScalar x) :
    orbitSpan (upperElement p u) (lowerElement p v) x 4=⊤ := by
  let g := upperElement p u
  let h := lowerElement p v
  let A := orbitSpan g h x
  have grow (n : ℕ) (hne : A n≠⊤) : A n<A (n+1) := by
    apply lt_of_le_of_ne (orbitSpan_mono g h x n)
    intro he
    apply hne
    apply stable_eq_top (A n) (span_seed g h x n) hx (span_unit g h x n) hu hv h2
    · have ht := advance g h g x n (fun t hmem =>
        mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨t,hmem,rfl⟩)))
      intro y hy; change adjoint g y∈orbitSpan g h x n; rw [he]; exact ht hy
    · have ht := advance g h h x n (fun t hmem => mem_union_right _ (mem_image.mpr ⟨t,hmem,rfl⟩))
      intro y hy; change adjoint h y∈orbitSpan g h x n; rw [he]; exact ht hy
  have ranks : ∀ n, A n≠⊤ → n+1≤Module.finrank F (A n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hne : A 0≠⊥ := (A 0).ne_bot_iff.mpr ⟨1,span_unit g h x 0,one_ne_zero⟩
      letI := Submodule.nontrivial_iff_ne_bot.mpr hne
      exact Module.finrank_pos
    | succ n ih =>
      intro hs
      have hn : A n≠⊤ := fun he => hs (top_unique (he ▸ orbitSpan_mono g h x n))
      exact (ih hn).trans_lt (Submodule.finrank_lt_finrank_of_lt (grow n hn))
  by_contra hbad
  have hlow := ranks 4 hbad
  have hhigh := (A 4).finrank_le
  have hdim : Module.finrank F M=4 := by simp [Matrix,Module.finrank_pi_fintype]
  omega

end
end Dedekind.PrimeOrbit
