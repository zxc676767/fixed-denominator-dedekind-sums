import Dedekind.MarkedEdges
import Dedekind.SevenParityMarked

/-! # Exact regrouping of counts and intensities on the common endpoint grid -/

open Finset
open scoped Classical
namespace Dedekind.MarkedPartition
open FixedDenominator SevenParity
noncomputable section
variable {m : ℕ} {b : Fin m → Bin}

private def tag (G : Grid b) (i : Fin m) (k : ↥(Ico (G.lo i) (G.top i))) : Index G.d :=
  ((b i).odd,⟨k.val,(mem_Ico.mp k.property).2.trans_le (G.bounds i).2⟩)

def groups (G : Grid b) (i : Fin m) : Finset (Index G.d) :=
  (Ico (G.lo i) (G.top i)).attach.image (tag G i)

private theorem mem_group {G : Grid b} {i : Fin m} {k : Index G.d} (hk : k ∈ groups G i) :
    k.1=(b i).odd ∧ G.lo i≤k.2.val ∧ k.2.val<G.top i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hk
  exact ⟨rfl,mem_Ico.mp j.property⟩

private def witness (G : Grid b) (k : Fin G.d) : ℝ :=
  if k.val+1<G.d then G.r (k.val+1) else G.r k+1

private theorem witness_mem {G : Grid b} {i : Fin m} {k : Index G.d} (hk : k ∈ groups G i) :
    (b i).InAmplitude (witness G k.2) := by
  obtain ⟨_,hl,hu⟩ := mem_group hk
  have hlt : G.r k.2 < witness G k.2 := by
    unfold witness
    split
    · exact G.strict (Nat.lt_succ_self _) ‹_›
    · linarith
  refine ⟨(G.lower i ▸ G.mono hl).trans_lt hlt,?_⟩
  intro u huu
  rw [G.upper] at huu
  split at huu
  · rename_i h
    have he : u=G.r (G.top i) := by symm; simpa using huu
    rw [he,witness,if_pos (show k.2.val+1<G.d by omega)]
    exact G.mono hu
  · simp at huu

theorem disjoint_groups (G : Grid b) (hs : ∀ i j, i≠j → (b i).Separate (b j)) :
    ∀ i j, i≠j → Disjoint (groups G i) (groups G j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro k hi hj
  rcases hs i j hij with h | h
  · exact h ((mem_group hi).1.symm.trans (mem_group hj).1)
  · exact h _ ⟨witness_mem hi,witness_mem hj⟩

private theorem telescope (f : ℕ → ℝ) {l u : ℕ} (hl : l≤u) :
    ∑ j∈Ico l u,(f j-f (j+1))=f l-f u := by
  induction u,hl using Nat.le_induction with
  | base => simp
  | succ u hu ih => rw [sum_Ico_succ_top hu,ih]; ring

/-- A tail functional determines the mass of any bin on this partition. -/
private theorem sum_bins (G : Grid b) (i : Fin m) (M : Bin → ℝ)
    (hs : ∀ l u : ℝ, l≤u → M ⟨(b i).odd,l,some u⟩ =
      M ⟨(b i).odd,l,none⟩-M ⟨(b i).odd,u,none⟩) :
    ∑ k ∈ groups G i,M (gridBin G.r k) = M (b i) := by
  let f := fun j : ℕ => if j<G.d then M ⟨(b i).odd,G.r j,none⟩ else 0
  have htag (k : ↥(Ico (G.lo i) (G.top i))) :
      M (gridBin G.r (tag G i k))=f k.val-f (k.val+1) := by
    have hk := (mem_Ico.mp k.property).2.trans_le (G.bounds i).2
    simp only [gridBin,tag,f,if_pos hk]
    split
    · exact hs _ _ (G.mono (Nat.le_succ _))
    · simp
  have hinj : Function.Injective (tag G i) := by
    intro j k h
    exact Subtype.ext (congrArg (fun z : Index G.d => z.2.val) h)
  rw [groups,sum_image (fun _ _ _ _ h => hinj h)]
  simp_rw [htag]
  rw [sum_attach (Ico (G.lo i) (G.top i)) (fun j => f j-f (j+1)),
    telescope f (G.bounds i).1.le]
  have hb : b i=⟨(b i).odd,G.r (G.lo i),
      if G.top i<G.d then some (G.r (G.top i)) else none⟩ := by
    rw [←G.lower,←G.upper]
  have hlo := (G.bounds i).1.trans_le (G.bounds i).2
  simp only [f,if_pos hlo]
  by_cases ht : G.top i<G.d
  · rw [if_pos ht]
    conv_rhs => rw [hb,if_pos ht]
    exact (hs _ _ (G.mono (G.bounds i).1.le)).symm
  · rw [if_neg ht,sub_zero]
    conv_rhs => rw [hb,if_neg ht]

theorem count_sum (G : Grid b) (i : Fin m) (q a : ℕ) :
    ∑ k ∈ groups G i,markedCount q a (gridBin G.r k)=markedCount q a (b i) := by
  have h := sum_bins G i (fun B => (markedCount q a B:ℝ)) (fun l u hlu => by
    have ht := congrArg (fun k : ℕ => (k:ℝ)) (marked_interval q a (b i).odd l u hlu)
    push_cast at ht
    linarith)
  apply Nat.cast_injective (R:=ℝ)
  simpa only [Nat.cast_sum] using h

theorem intensity_sum (G : Grid b) (i : Fin m) :
    ∑ k ∈ groups G i,(gridBin G.r k).intensity=(b i).intensity :=
  sum_bins G i Bin.intensity (fun l u _ => by simp [Bin.intensity]; ring)

end
end Dedekind.MarkedPartition
