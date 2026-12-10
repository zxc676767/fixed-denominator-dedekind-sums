import Dedekind.SquarefreeBlockWidth
import Dedekind.SquarefreeBlockLift
import Dedekind.SquarefreeBlockKernel
import Dedekind.SquarefreePowerBlocks

/-! # Global bounded generation after removing the exceptional levels on pairs of blocks -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open DenseGroup (reduction)
open ProjectedWalk (doubles)
open CoarseWalk (empirical shortWalk)

noncomputable section

variable {ι : Type*} [Fintype ι]

def pairMod (D : ι → ℕ) (i j : ι) := if i=j then D i else D i*D j

omit [Fintype ι] in
theorem pair_dvd {M : ℕ} (D : ι → ℕ) (hd : ∀ i,D i∣M) (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (i j : ι) : pairMod D i j∣M := by
  by_cases h : i=j
  · simpa [pairMod,h] using hd j
  · simpa [pairMod,h] using (hc h).mul_dvd_of_dvd_of_dvd (hd i) (hd j)

def blockLength (r : ℕ) := 2688*28^r*r

/-- Each row discards only the exceptional factors from pairs in that row.
Any tuple on the remaining factors is represented by one bounded word. -/
theorem cover_from_kernels_power {M L : ℕ} [NeZero M] (D : ι → ℕ) (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M)
    (hc : Pairwise (fun i j => (D i).Coprime (D j))) (hb : ∀ i,SquarefreeBlocks.bounded L (D i))
    (h₂ : ∀ i,Nat.Coprime 2 (D i)) (h₃ : ∀ i,Nat.Coprime 3 (D i)) (A : Set (SL M)) (hA : A⁻¹=A) (h1 : 1∈A)
    (a : ι → ι → ℕ) (ha : ∀ i j,a i j∣pairMod D i j)
    (hcover : ∀ i j,(reduction (ha i j)).ker.carrier ⊆ reduction (pair_dvd D hd hc i j) '' (A^2688)) :
    ∃ E : ι → ℕ, ∃ hE : ∀ i,E i∣M, (∀ i,E i∣D i) ∧ (∀ i,0<E i) ∧ (∀ i,D i≤E i*(∏ j,a i j)^L) ∧
      ∀ v : (∀ i,SL (E i)), ∃ z∈A^(blockLength (Fintype.card ι)), ∀ i,reduction (hE i) z=v i := by
  let B (i : ι) := ∏ j,a i j
  have hBp (i : ι) : 0<B i := Finset.prod_pos fun j _ =>
    Nat.pos_of_dvd_of_pos ((ha i j).trans (pair_dvd D hd hc i j)) (NeZero.pos M)
  choose E hED hEB hDsize using fun i => SquarefreeBlocks.clean_factor (hp i) (hBp i) (hb i)
  have hEM (i : ι) : E i∣M := (hED i).trans (hd i)
  have hEp (i : ι) : 0<E i := Nat.pos_of_dvd_of_pos (hED i) (hp i)
  have hEa (i j : ι) : (E i).Coprime (a i j) :=
    (hEB i).coprime_dvd_right (dvd_prod_of_mem _ (mem_univ j))
  refine ⟨E,hEM,hED,hEp,hDsize,?_⟩
  let π (i : ι) := reduction (hEM i)
  have base (i : ι) : realizes π A 2688 i ∅ := by
    let R := pairMod D i i
    have hR : R=D i := by simp [R,pairMod]
    haveI : NeZero R := ⟨(hR ▸ hp i).ne'⟩
    letI : NeZero (E i) := ⟨(hEp i).ne'⟩
    intro x
    have hEi : E i∣pairMod D i i := by simpa [pairMod] using hED i
    obtain ⟨z,hz,he,_⟩ := pair_from_kernel (pair_dvd D hd hc i i) hEi (one_dvd R)
      (ha i i) (hEa i i) (Nat.coprime_one_right _) A (hcover i i) x
    exact ⟨z,hz,he,by simp⟩
  have single (i j : ι) (hji : j≠i) : realizes π A 2688 i {j} := by
    let R := pairMod D i j
    have hR : R=D i*D j := by simp [R,pairMod,Ne.symm hji]
    haveI : NeZero R := ⟨(hR ▸ Nat.mul_pos (hp i) (hp j)).ne'⟩
    letI : NeZero (E i) := ⟨(hEp i).ne'⟩
    have hi : E i∣R := hR ▸ (hED i).trans (dvd_mul_right (D i) (D j))
    have hj : E j∣R := hR ▸ (hED j).trans (dvd_mul_left (D j) (D i))
    have hcop := ((hc (Ne.symm hji)).coprime_dvd_left (hED i)).coprime_dvd_right (hED j)
    intro x
    obtain ⟨z,hz,he,hzj⟩ := pair_from_kernel (pair_dvd D hd hc i j) hi hj (ha i j) (hEa i j) hcop A (hcover i j) x
    exact ⟨z,hz,he,fun l hl => by obtain rfl := mem_singleton.mp hl; exact hzj⟩
  have hw (i : ι) (x : SL (E i)) : x∈(commutators (SL (E i)))^7 := by
    letI : NeZero (E i) := ⟨(hEp i).ne'⟩
    exact sl_width _ ((h₂ i).coprime_dvd_right (hED i)) ((h₃ i).coprime_dvd_right (hED i)) x
  exact cover hA h1 (by decide : 0<7) hw single base

theorem cover_from_kernels {M : ℕ} [NeZero M] (D : ι → ℕ) (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M)
    (hc : Pairwise (fun i j => (D i).Coprime (D j))) (hsq : ∀ i,Squarefree (D i))
    (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M) (A : Set (SL M)) (hA : A⁻¹=A) (h1 : 1∈A)
    (a : ι → ι → ℕ) (ha : ∀ i j,a i j∣pairMod D i j)
    (hcover : ∀ i j,(reduction (ha i j)).ker.carrier ⊆ reduction (pair_dvd D hd hc i j) '' (A^2688)) :
    ∃ E : ι → ℕ, ∃ hE : ∀ i,E i∣M, (∀ i,0<E i) ∧ (∀ i,D i≤E i*(∏ j,a i j)) ∧
      ∀ v : (∀ i,SL (E i)), ∃ z∈A^(blockLength (Fintype.card ι)), ∀ i,reduction (hE i) z=v i := by
  obtain ⟨E,hE,_,hpos,hsize,hall⟩ := cover_from_kernels_power D hp hd hc (fun i => (hsq i).natFactorization_le_one)
    (fun i => h₂.coprime_dvd_right (hd i)) (fun i => h₃.coprime_dvd_right (hd i)) A hA h1 a ha hcover
  exact ⟨E,hE,hpos,by simpa only [pow_one] using hsize,hall⟩

/-- The arithmetic short walk itself supplies every pair-kernel hypothesis.
The bound on the removed part is uniform in the translate, time and blocks. -/
theorem actual_cover_power {M L : ℕ} [NeZero M] (D : ι → ℕ) (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M)
    (hc : Pairwise (fun i j => (D i).Coprime (D j))) (hb : ∀ i,SquarefreeBlocks.bounded L (D i))
    (h₂ : ∀ i,Nat.Coprime 2 (D i)) (h₃ : ∀ i,Nat.Coprime 3 (D i)) (H k : ℕ) [NeZero H] (hpair : ∀ i j,D i*D j≤H)
    (A : Finset (SL M)) (g : SL M) {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL M)))
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    ∃ E : ι → ℕ, ∃ hE : ∀ i,E i∣M, (∀ i,E i∣D i) ∧ (∀ i,0<E i) ∧
      (∀ i,(D i:ℝ)≤(E i:ℝ)*(blockCost M C)^(Fintype.card ι*L)) ∧
      ∀ v : (∀ i,SL (E i)), ∃ z∈(A : Set (SL M))^(blockLength (Fintype.card ι)), ∀ i,reduction (hE i) z=v i := by
  have obtainLevel (i j : ι) : ∃ a : ℕ, ∃ ha : a∣pairMod D i j, (a:ℝ)≤blockCost M C ∧
      (reduction ha).ker.carrier ⊆ reduction (pair_dvd D hd hc i j) '' ((A:Set (SL M))^2688) := by
    letI : NeZero (pairMod D i j) := ⟨(Nat.pos_of_dvd_of_pos (pair_dvd D hd hc i j) (NeZero.pos M)).ne'⟩
    have hR : pairMod D i j≤H := by
      by_cases he : i=j
      · subst j; simpa only [pairMod,if_pos rfl] using (Nat.le_mul_of_pos_right (D i) (hp i)).trans (hpair i i)
      · simpa only [pairMod,if_neg he] using hpair i j
    exact kernel_of_mass (pair_dvd D hd hc i j) H k hR A g hC hA hmass
  choose a ha hbound hker using obtainLevel
  obtain ⟨E,hE,hED,hpos,hsize,hall⟩ := cover_from_kernels_power D hp hd hc hb h₂ h₃ A hA.inv_eq_self hA.one_mem a ha hker
  refine ⟨E,hE,hED,hpos,fun i => ?_,hall⟩
  have hs : (D i:ℝ)≤(E i:ℝ)*(∏ j,(a i j:ℝ))^L := by exact_mod_cast hsize i
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [pow_mul]
  apply pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) _ L
  simpa using Finset.prod_le_prod (fun j _ => Nat.cast_nonneg (a i j)) (fun j _ => hbound i j)

theorem actual_cover {M : ℕ} [NeZero M] (D : ι → ℕ) (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M)
    (hc : Pairwise (fun i j => (D i).Coprime (D j))) (hsq : ∀ i,Squarefree (D i))
    (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M) (H k : ℕ) [NeZero H] (hpair : ∀ i j,D i*D j≤H)
    (A : Finset (SL M)) (g : SL M) {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL M)))
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    ∃ E : ι → ℕ, ∃ hE : ∀ i,E i∣M, (∀ i,0<E i) ∧
      (∀ i,(D i:ℝ)≤(E i:ℝ)*(blockCost M C)^(Fintype.card ι)) ∧
      ∀ v : (∀ i,SL (E i)), ∃ z∈(A : Set (SL M))^(blockLength (Fintype.card ι)), ∀ i,reduction (hE i) z=v i := by
  obtain ⟨E,hE,_,hpos,hsize,hall⟩ := actual_cover_power D hp hd hc (fun i => (hsq i).natFactorization_le_one)
    (fun i => h₂.coprime_dvd_right (hd i)) (fun i => h₃.coprime_dvd_right (hd i)) H k hpair A g hC hA hmass
  exact ⟨E,hE,hpos,by simpa only [Nat.mul_one] using hsize,hall⟩

end
end Dedekind.BlockGrowth
