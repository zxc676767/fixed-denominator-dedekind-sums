import Dedekind.DenseGroupSquare
import Dedekind.DenseGroupElimination

/-! # Congruence kernels inside bounded powers of dense subsets of SL₂ -/

open scoped Classical Pointwise
namespace Dedekind.DenseGroup
open Dedekind.Nonsplit

noncomputable section

private theorem shear_ideal_with_density (side : Bool) {M : ℕ} [NeZero M]
    (B : Finset (SL M)) (hb : B.Nonempty) :
    ∃ g : ℕ, g ∣ M ∧ g*B.card^8 ≤ (Fintype.card (SL M))^8*(8^M.primeFactors.card)^4 ∧
      ∀ x : ZMod M, shear side M ((g : ZMod M)*x) ∈ (differences B)^192 := by
  obtain ⟨g,hg,hi,hw⟩ := exists_shear_ideal side B hb
  refine ⟨g,hg,?_,hw⟩
  let C := (shearParams side B).card
  let D := (squareParams B).card
  let N := Fintype.card (SL M)
  let L := 8^M.primeFactors.card
  have hC : B.card*M ≤ C*N := shear_density side B hb
  have hD : B.card*M ≤ D*N*L := square_density B hb
  refine Nat.le_of_mul_le_mul_right (c:=M^8) ?_ (pow_pos (NeZero.pos M) 8)
  calc
    (g*B.card^8)*M^8 = g*(B.card*M)^4*(B.card*M)^4 := by ring
    _ ≤ g*(C*N)^4*(D*N*L)^4 := Nat.mul_le_mul (Nat.mul_le_mul_left g (Nat.pow_le_pow_left hC 4))
      (Nat.pow_le_pow_left hD 4)
    _ = (N^8*L^4)*(g*C^4*D^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hi

/-- A uniform form of the dense subgroup covering lemma. The exponent 1344
counts factors from the difference set. The index bound is an exact integer
inequality and covers one, even moduli, and arbitrary composite moduli. -/
theorem dense_difference_kernel {M : ℕ} [NeZero M] (B : Finset (SL M)) (hb : B.Nonempty) :
    ∃ k : ℕ, ∃ hk : k ∣ M,
      k*B.card^32 ≤ (Fintype.card (SL M))^32 * (8^M.primeFactors.card)^16 ∧
      (reduction hk).ker.carrier ⊆ (differences B)^1344 := by
  obtain ⟨u,hu,iu,wu⟩ := shear_ideal_with_density true B hb
  obtain ⟨v,hv,iv,wv⟩ := shear_ideal_with_density false B hb
  let h := u*v
  let C := (Fintype.card (SL M))^8 * (8^M.primeFactors.card)^4
  let W := differences B
  have hpos : 0 < h := Nat.mul_pos (Nat.pos_of_dvd_of_pos hu (NeZero.pos M)) (Nat.pos_of_dvd_of_pos hv (NeZero.pos M))
  have hU (x : ZMod M) : U M ((h : ZMod M)*x) ∈ W^192 := by
    simpa only [h, Nat.cast_mul, mul_assoc] using wu ((v : ZMod M)*x)
  have hV (x : ZMod M) : V M ((h : ZMod M)*x) ∈ W^192 := by
    simpa only [h, Nat.cast_mul, mul_left_comm, mul_comm, mul_assoc] using wv ((u : ZMod M)*x)
  refine ⟨M.gcd (h^2), Nat.gcd_dvd_left _ _, ?_, ?_⟩
  · calc
      (M.gcd (h^2))*B.card^32 ≤ h^2*B.card^32 := Nat.mul_le_mul_right _ (Nat.gcd_le_right M (pow_pos hpos 2))
      _ = ((u*B.card^8)*(v*B.card^8))^2 := by dsimp [h]; ring
      _ ≤ (C*C)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul iu iv) 2
      _ = _ := by dsimp [C]; ring
  · simpa only [← pow_mul] using kernel_subset_seven_shears h (W^192) hU hV

/-- For a symmetric set, the factors can be taken directly from the original
set; no assumption that it contains the identity is necessary. -/
theorem dense_symmetric_kernel {M : ℕ} [NeZero M] (B : Finset (SL M)) (hb : B.Nonempty)
    (hs : B⁻¹=B) : ∃ k : ℕ, ∃ hk : k ∣ M,
      k*B.card^32 ≤ (Fintype.card (SL M))^32 * (8^M.primeFactors.card)^16 ∧
      (reduction hk).ker.carrier ⊆ (B : Set (SL M))^2688 := by
  obtain ⟨k,hk,hi,hw⟩ := dense_difference_kernel B hb
  refine ⟨k,hk,hi,?_⟩
  have hW : differences B = (B : Set (SL M))^2 := by
    unfold differences
    rw [hs, Finset.coe_mul, pow_two]
  rw [hW, ← pow_mul] at hw
  exact hw

/-- A simultaneous subpolynomial index estimate: for each integer `n>0`
this gives an index bounded by the inverse density to the power 32 times
`O_n(M^(1/n))`. The congruence level and the word length are independent
of `n`. -/
theorem dense_symmetric_kernel_subpolynomial {M : ℕ} [NeZero M] (B : Finset (SL M))
    (hb : B.Nonempty) (hs : B⁻¹=B) : ∃ k : ℕ, ∃ hk : k ∣ M,
      (reduction hk).ker.carrier ⊆ (B : Set (SL M))^2688 ∧
      ∀ n : ℕ, (k*B.card^32)^n ≤ ((Fintype.card (SL M))^32)^n *
        ((8^(16*n))^(8^(16*n))*M) := by
  obtain ⟨k,hk,hi,hw⟩ := dense_symmetric_kernel B hb hs
  refine ⟨k,hk,hw,?_⟩
  intro n
  calc
    _ ≤ ((Fintype.card (SL M))^32*(8^M.primeFactors.card)^16)^n := Nat.pow_le_pow_left hi n
    _ = ((Fintype.card (SL M))^32)^n*(8^M.primeFactors.card)^(16*n) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (prime_factor_loss_power M (16*n))

end
end Dedekind.DenseGroup
