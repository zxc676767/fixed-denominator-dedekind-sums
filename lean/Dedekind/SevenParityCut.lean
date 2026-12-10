import Mathlib

/-! # Uniform rectangle estimates imply the same bound for bounded products -/

open Finset
open scoped Classical
namespace Dedekind.SevenParity

private theorem weight_le_positive {ι : Type*} (W : Finset ι) (f R : ι → ℝ)
    (hf : ∀ i∈W, f i∈Set.Icc 0 1) :
    (∑ i∈W,f i*R i) ≤ ∑ i∈W.filter (fun i => 0≤R i),R i := by
  rw [Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  by_cases h : 0≤R i
  · rw [if_pos h]
    exact mul_le_of_le_one_left h (hf i hi).2
  · rw [if_neg h]
    exact mul_nonpos_of_nonneg_of_nonpos (hf i hi).1 (le_of_not_ge h)

private theorem cut_upper {ι κ : Type*} (W : Finset ι) (V : Finset κ) (K : ι → κ → ℝ) (E : ℝ)
    (cut : ∀ s ⊆ W, ∀ t ⊆ V, (∑ i∈s,∑ j∈t,K i j) ≤ E)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i∈W,f i∈Set.Icc 0 1) (hg : ∀ j∈V,g j∈Set.Icc 0 1) :
    (∑ i∈W, ∑ j∈V, (f i*g j)*K i j) ≤ E := by
  let R := fun i => ∑ j∈V, g j*K i j
  let S := W.filter (fun i => 0≤R i)
  let C := fun j => ∑ i∈S, K i j
  let T := V.filter (fun j => 0≤C j)
  calc
    _ = ∑ i∈W,f i*R i := by simp [R,Finset.mul_sum,mul_assoc]
    _ ≤ ∑ i∈S,R i := weight_le_positive W f R hf
    _ = ∑ j∈V,g j*C j := by unfold R C; rw [sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ j∈T,C j := weight_le_positive V g C hg
    _ = ∑ i∈S, ∑ j∈T,K i j := sum_comm
    _ ≤ E := cut S (filter_subset ..) T (filter_subset ..)

/-- There is no loss in the constant or dependence on the number of values
of `f` and `g`. Both may vary with the finite underlying space. -/
theorem bounded_rectangle {ι κ : Type*} (W : Finset ι) (V : Finset κ) (K : ι → κ → ℝ) (E : ℝ)
    (cut : ∀ s ⊆ W, ∀ t ⊆ V, |∑ i∈s,∑ j∈t,K i j| ≤ E)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i∈W,f i∈Set.Icc 0 1) (hg : ∀ j∈V,g j∈Set.Icc 0 1) :
    |∑ i∈W, ∑ j∈V, (f i*g j)*K i j| ≤ E := by
  have h := cut_upper W V (fun i j => -K i j) E (fun s hs t ht => by
    simp only [Finset.sum_neg_distrib]
    linarith only [(abs_le.mp (cut s hs t ht)).1]) f g hf hg
  apply abs_le.mpr
  refine ⟨?_,cut_upper W V K E (fun s hs t ht => (abs_le.mp (cut s hs t ht)).2) f g hf hg⟩
  simp only [mul_neg,Finset.sum_neg_distrib] at h
  linarith only [h]

end Dedekind.SevenParity
