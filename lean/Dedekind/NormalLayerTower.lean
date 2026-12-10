import Dedekind.NormalLayerSquare
import Dedekind.NormalLayerOdd

/-! # Uniform bounded-exponent lifting from the actual prime residue group -/

open scoped Classical Pointwise
namespace Dedekind.NormalLayer
open Nonsplit (SL)
open DenseGroup (reduction)

def wordCost (E : ℕ) := 201*9^E

private theorem equal_moduli {a b : ℕ} (he : a=b) (P : Set (SL a))
    (h : ∀ t : SL b,∃ z∈P,reduction (he ▸ dvd_refl a) z=t) (u : SL a) : u∈P := by
  subst b
  obtain ⟨z,hz,he⟩ := h u
  exact ((PrimeConductorReduction.reduction_self z).symm.trans he) ▸ hz

private theorem residue_local {p e E : ℕ} (hp : p.Prime) (h5 : 5≤p) (he : 0<e) (hE : e≤E)
    (P : Set (SL (p^e))) (h1 : 1∈P) (hs : P⁻¹=P)
    (onto : ∀ t : SL p,∃ z∈P,reduction (dvd_pow_self p he.ne') z=t) (u : SL (p^e)) :
    u∈P^(wordCost E) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : e=1
  · have hh : u∈P^1 := by simpa only [pow_one] using equal_moduli (show p^e=p by simp [h]) P onto u
    have hpos : 0 < wordCost E := by dsimp [wordCost]; positivity
    exact Set.pow_subset_pow_right h1 hpos hh
  have h2 : 2≤e := by omega
  let ρ := DeepLift.localRed p h2
  let T := ρ '' P
  have hT : T⁻¹=T := by change (_ '' P)⁻¹=_; rw [←Set.image_inv,hs]
  have hT1 : 1∈T := ⟨1,h1,map_one _⟩
  have hres (t : SL p) : ∃ z∈T,Nonsplit.reduction p z=t := by
    obtain ⟨z,hz,heq⟩ := onto t
    exact ⟨ρ z,⟨z,hz,rfl⟩,(PrimeConductorReduction.reduction_comp (dvd_pow_self p (by decide : 2≠0))
      (pow_dvd_pow p h2) z).trans heq⟩
  have hsq (t : SL (p^2)) : ∃ z∈P^201,DeepLift.localRed p h2 z=t := by
    have hh := square_full h5 T hT1 hT hres t
    change t∈(ρ '' P)^201 at hh
    rwa [←Set.image_pow] at hh
  have hf := from_square hp (by omega) h2 P hs hsq u
  exact Set.pow_subset_pow_right h1 (Nat.mul_le_mul_left 201
    (Nat.pow_le_pow_right (by decide : 0<9) (by omega : e-2≤E))) hf

/-- An arbitrary original word set need only be onto modulo the prime.
No compatibility condition is imposed on the representatives of the residue classes. -/
theorem prime_power_cover {G : Type*} [Group G] {p e E : ℕ}
    (hp : p.Prime) (h5 : 5≤p) (he : 0<e) (hE : e≤E) (π : G→*SL (p^e))
    (A : Set G) (h1 : 1∈A) (hs : A⁻¹=A) (w : ℕ)
    (onto : ∀ t : SL p,∃ z∈A^w,reduction (dvd_pow_self p he.ne') (π z)=t) (t : SL (p^e)) :
    ∃ z∈A^(w*wordCost E),π z=t := by
  let P := π '' (A^w)
  have hP1 : 1∈P := ⟨1,by simpa only [one_pow] using (Set.pow_mem_pow h1 : (1:G)^w∈A^w),map_one _⟩
  have hPs : P⁻¹=P := by change (_ '' (A^w))⁻¹=_; rw [←Set.image_inv,←inv_pow,hs]
  have hred (x : SL p) : ∃ z∈P,reduction (dvd_pow_self p he.ne') z=x := by
    obtain ⟨z,hz,he⟩ := onto x
    exact ⟨π z,⟨z,hz,rfl⟩,he⟩
  have h := residue_local hp h5 he hE P hP1 hPs hred t
  change t∈(π '' (A^w))^(wordCost E) at h
  rwa [←Set.image_pow,←pow_mul] at h

/-- The two maps in the hypothesis and conclusion are the actual
reductions from the same modulus `q`. -/
theorem reduction_cover {q p e E : ℕ} [NeZero q] (hp : p.Prime) (h5 : 5≤p) (he : 0<e)
    (hE : e≤E) (hd : p^e∣q) (A : Set (SL q)) (h1 : 1∈A) (hs : A⁻¹=A) (w : ℕ)
    (onto : ∀ t : SL p,∃ z∈A^w,reduction ((dvd_pow_self p he.ne').trans hd) z=t) (t : SL (p^e)) :
    ∃ z∈A^(w*wordCost E),reduction hd z=t := by
  apply prime_power_cover hp h5 he hE (reduction hd) A h1 hs w _ t
  intro x
  obtain ⟨z,hz,heq⟩ := onto x
  exact ⟨z,hz,(PrimeConductorReduction.reduction_comp _ hd z).trans heq⟩

end Dedekind.NormalLayer
