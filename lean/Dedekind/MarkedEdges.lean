import Dedekind.FixedDenominatorLaws
import Mathlib.Data.Finset.Sort

/-! # A common ordered grid for arbitrary marked amplitude intervals -/

open Finset
open scoped Classical
namespace Dedekind.MarkedPartition
open FixedDenominator
noncomputable section

structure Grid {m : ℕ} (b : Fin m → Bin) where
  d : ℕ
  r : ℕ → ℝ
  positive : ∀ k, 0 < r k
  mono : Monotone r
  strict : ∀ {j k : ℕ}, j < k → k < d → r j < r k
  lo : Fin m → ℕ
  top : Fin m → ℕ
  bounds : ∀ i, lo i < top i ∧ top i ≤ d
  lower : ∀ i, (b i).lower = r (lo i)
  upper : ∀ i, (b i).upper = if top i < d then some (r (top i)) else none

def commonGrid {m : ℕ} (b : Fin m → Bin) (hv : ∀ i, (b i).Valid) : Grid b := by
  let s : Finset ℝ := insert 1 (univ.biUnion fun i => insert (b i).lower (b i).upper.toFinset)
  have h₁ : (1:ℝ) ∈ s := mem_insert_self ..
  have hd : 0 < s.card := card_pos.mpr ⟨1,h₁⟩
  have hl (i : Fin m) : (b i).lower ∈ s := by simp [s]; exact Or.inr ⟨i,Or.inl rfl⟩
  have hu (i : Fin m) {u : ℝ} (h : (b i).upper=some u) : u ∈ s := by
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    exact ⟨i, mem_univ _, mem_insert_of_mem (by simp [h])⟩
  have hp (y : ℝ) (hy : y∈s) : 0 < y := by
    rcases mem_insert.mp hy with rfl | h
    · norm_num
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    rcases mem_insert.mp hi with rfl | h
    · exact (hv i).1
    · exact (hv i).1.trans ((hv i).2 _ (by simpa using h))
  let e := s.orderIsoOfFin rfl
  let clip (k : ℕ) : Fin s.card := ⟨min k (s.card-1),by omega⟩
  let r (k : ℕ) := (e (clip k):ℝ)
  have he (j : Fin s.card) : r j.val=(e j:ℝ) := by
    apply congrArg (fun z => (e z:ℝ))
    apply Fin.ext
    exact min_eq_left (by have := j.isLt; omega)
  let idx (y : ℝ) (h : y∈s) : Fin s.card := e.symm ⟨y,h⟩
  have he' (y : ℝ) (h : y∈s) : r (idx y h).val=y := by
    rw [he]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,h⟩)
  have hmono : Monotone r := fun j k hjk => by
    apply e.monotone
    exact min_le_min_right _ hjk
  let lo (i : Fin m) := (idx (b i).lower (hl i)).val
  let top (i : Fin m) := if h : ∃ u, (b i).upper=some u
    then (idx h.choose (hu i h.choose_spec)).val else s.card
  have hnone (i : Fin m) (hh : (b i).upper=none) : top i=s.card := by simp [top,hh]
  have hsome (i : Fin m) {u : ℝ} (hh : (b i).upper=some u) : top i=(idx u (hu i hh)).val := by
    have h : ∃ v, (b i).upper=some v := ⟨u,hh⟩
    simp only [top,dif_pos h]
    have hv' := Option.some.inj (h.choose_spec.symm.trans hh)
    subst u
    rfl
  refine ⟨s.card,r,(fun k => hp _ (e (clip k)).property),hmono,?_,lo,top,?_,
    (fun i => (he' _ (hl i)).symm),?_⟩
  · intro j k hjk hkd
    let j' : Fin s.card := ⟨j,by omega⟩
    let k' : Fin s.card := ⟨k,hkd⟩
    change r j'.val < r k'.val
    rw [he,he]
    exact e.strictMono (show j' < k' from hjk)
  · intro i
    cases hh : (b i).upper with
    | none =>
      rw [hnone i hh]
      exact ⟨(idx _ (hl i)).isLt,le_rfl⟩
    | some u =>
      rw [hsome i hh]
      refine ⟨?_,(idx u (hu i hh)).isLt.le⟩
      apply lt_of_not_ge
      intro hle
      have hru := hmono hle
      change r (idx u (hu i hh)).val ≤ r (idx _ (hl i)).val at hru
      rw [he',he'] at hru
      exact ((hv i).2 u (by simp [hh])).not_ge hru
  · intro i
    cases hh : (b i).upper with
    | none => simp [hnone i hh]
    | some u => simp only [hsome i hh,if_pos (idx u (hu i hh)).isLt,he']

end
end Dedekind.MarkedPartition
