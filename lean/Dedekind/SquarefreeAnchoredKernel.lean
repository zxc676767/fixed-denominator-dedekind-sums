import Dedekind.SquarefreeAnchoredGrowth
import Dedekind.SquarefreeBlockCover

/-! # Joint arithmetic control of all shallow blocks and one deep coarse modulus -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open DenseGroup (reduction)
open PrimeConductorReduction (reduction_comp reduction_surjective)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)

noncomputable section

def anchoredLength (r : ℕ) := 2688+(blockLength r+2688+blockLength r+2688)*7*r

variable {ι : Type*} [Fintype ι]

/-- The special modulus `X` has unrestricted prime exponents. Only the
ordinary factors `Dᵢ` have a multiplicity bound. Simultaneous prescription
preserves every admissible value in the congruence kernel of the special block. -/
theorem anchored_levels {M X L : ℕ} [NeZero M] [NeZero X] (hXM : X∣M) (D : ι→ℕ)
    (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M) (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (hcX : ∀ i,(D i).Coprime X) (hb : ∀ i,SquarefreeBlocks.bounded L (D i))
    (h₂ : ∀ i,Nat.Coprime 2 (D i)) (h₃ : ∀ i,Nat.Coprime 3 (D i)) (H k : ℕ) [NeZero H]
    (hpair : ∀ i j,D i*D j≤H) (hDX : ∀ i,D i*X≤H) (hX : X≤H)
    (A : Finset (SL M)) (g : SL M) {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A:Set (SL M)))
    (hmass : C⁻¹≤∑ x∈({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    ∃ E : ι→ℕ, ∃ hEM : ∀ i,E i∣M, (∀ i,E i∣D i) ∧ (∀ i,0<E i) ∧
      (∀ i,(D i:ℝ)≤(E i:ℝ)*(blockCost M C)^((Fintype.card ι+1)*L)) ∧
      ∃ a : ℕ, ∃ ha : a∣X, (a:ℝ)≤blockCost M C ∧
      ∀ z : SL X,reduction ha z=1 → ∀ v : (∀ i,SL (E i)),
        ∃ y∈(A:Set (SL M))^(anchoredLength (Fintype.card ι)), reduction hXM y=z ∧ ∀ i,reduction (hEM i) y=v i := by
  let r := Fintype.card ι
  let B := blockCost M C
  have hB : 0≤B := by dsimp [B,blockCost]; positivity
  obtain ⟨F,hFM,hFD,hFp,hFsize,hFwhole⟩ := actual_cover_power D hp hd hc hb h₂ h₃ H k hpair A g hC hA hmass
  have hDXM (i : ι) := (hcX i).mul_dvd_of_dvd_of_dvd (hd i) hXM
  have localLevel (i : ι) : ∃ a : ℕ, ∃ h : a∣D i*X, (a:ℝ)≤B ∧
      (reduction h).ker.carrier ⊆ reduction (hDXM i) '' ((A:Set (SL M))^2688) := by
    letI : NeZero (D i*X) := ⟨(Nat.mul_pos (hp i) (NeZero.pos X)).ne'⟩
    exact kernel_of_mass (hDXM i) H k (hDX i) A g hC hA hmass
  choose a ha hab hker using localLevel
  have hap (i : ι) := Nat.pos_of_dvd_of_pos (ha i) (Nat.mul_pos (hp i) (NeZero.pos X))
  choose E hEF hEa hEsize using fun i => SquarefreeBlocks.clean_factor (hFp i) (hap i)
    (SquarefreeBlocks.bounded_of_dvd (hp i).ne' (hFD i) (hb i))
  let hED (i : ι) := (hEF i).trans (hFD i)
  let hEM (i : ι) := (hED i).trans (hd i)
  have hEp (i : ι) := Nat.pos_of_dvd_of_pos (hED i) (hp i)
  letI (i : ι) : NeZero (E i) := ⟨(hEp i).ne'⟩
  letI (i : ι) : NeZero (F i) := ⟨(hFp i).ne'⟩
  refine ⟨E,hEM,hED,hEp,?_,?_⟩
  · intro i
    have he : (F i:ℝ)≤(E i:ℝ)*(a i:ℝ)^L := by exact_mod_cast hEsize i
    calc
      _ ≤ (F i:ℝ)*B^(r*L) := hFsize i
      _ ≤ ((E i:ℝ)*(a i:ℝ)^L)*B^(r*L) := mul_le_mul_of_nonneg_right he (pow_nonneg hB _)
      _ ≤ ((E i:ℝ)*B^L)*B^(r*L) := by gcongr; exact hab i
      _ = _ := by rw [mul_assoc,←pow_add]; congr 2; dsimp [r]; ring
  · let π (i : ι) := reduction (hEM i)
    have hwhole (v : ∀ i,SL (E i)) : ∃y∈(A:Set (SL M))^(blockLength r),∀ i,π i y=v i := by
      choose f hf using fun i => reduction_surjective (hEF i) (v i)
      obtain ⟨y,hy,hv⟩ := hFwhole f
      exact ⟨y,hy,fun i => by dsimp [π]; rw [←reduction_comp (hEF i) (hFM i),hv i,hf i]⟩
    have hsingle (i : ι) (t : SL (E i)) : ∃y∈(A:Set (SL M))^2688,π i y=t ∧ reduction hXM y=1 := by
      letI : NeZero (D i*X) := ⟨(Nat.mul_pos (hp i) (NeZero.pos X)).ne'⟩
      exact pair_from_kernel (hDXM i) ((hED i).trans (dvd_mul_right (D i) X)) (dvd_mul_left X (D i))
        (ha i) (hEa i) ((hcX i).coprime_dvd_left (hED i)) A (hker i) t
    have hw (i : ι) (t : SL (E i)) : t∈(commutators (SL (E i)))^7 :=
      sl_width _ ((h₂ i).coprime_dvd_right (hED i)) ((h₃ i).coprime_dvd_right (hED i)) t
    obtain ⟨a₀,ha₀,haB,hK⟩ := kernel_of_mass hXM H k hX A g hC hA hmass
    refine ⟨a₀,ha₀,haB,?_⟩
    intro z hz v
    exact anchor_correct π (reduction hXM) (hK (show z∈(reduction ha₀).ker from hz))
      (anchor_tuple π (reduction hXM) hA.inv_eq_self hw hwhole hsingle) v

end
end Dedekind.BlockGrowth
