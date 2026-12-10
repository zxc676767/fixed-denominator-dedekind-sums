import Dedekind.SquarefreeSmoothCover
import Dedekind.SquarefreeBlockFlattening

/-! # Quantitative obstruction to failed flattening with unrestricted prime exponents -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open DenseGroup (reduction)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)

noncomputable section

theorem image_kernel_volume {q R k : ℕ} [NeZero q] (hR : R∣q) (hk : k∣R)
    (A : Finset (SL q)) (N : ℕ) (hker : (reduction hk).ker.carrier ⊆ reduction hR '' ((A:Set (SL q))^N)) :
    R^3≤q.divisors.card*k^3*(A^N).card := by
  have hRp := Nat.pos_of_dvd_of_pos hR (NeZero.pos q)
  letI : NeZero R := ⟨hRp.ne'⟩
  let π := reduction hk
  have hsub : (π.ker:Set _).toFinset ⊆ (A^N).image (reduction hR) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hker (by simpa using hy)
    apply mem_image_of_mem
    change x∈((A^N:Finset (SL q)):Set (SL q))
    simpa only [coe_pow] using hx
  have hK : Nat.card π.ker≤(A^N).card := by simpa using (card_le_card hsub).trans card_image_le
  have hvol := (SLCardinality.reduction_kernel_lower hRp hk).trans (Nat.mul_le_mul_left (k^3) hK)
  have ht := (GeneralKloosterman.modulus_le_tau_totient R).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hR)))
  calc
    _ = R^2*R := by ring
    _ ≤ R^2*(q.divisors.card*R.totient) := Nat.mul_le_mul_left _ ht
    _ = q.divisors.card*(R^2*R.totient) := by ring
    _ ≤ q.divisors.card*(k^3*(A^N).card) := Nat.mul_le_mul_left _ hvol
    _ = _ := by ring

def smoothLoss (q L : ℕ) (C : ℝ) :=
  (q.divisors.card:ℝ)*((6:ℝ)^(8*L))^3*(blockCost q C)^(3*(smoothLossExponent L+1))

/-- A covered kernel at a divisor, together with the displayed scale losses,
bounds the norm of any heavy approximate group with that cardinality budget. -/
theorem norm_from_kernel {q L N R k : ℕ} [NeZero q] (hN : 0<N) (hR : R∣q) (hk : k∣R)
    (A : Finset (SL q)) {C v : ℝ} (hC : 0<C) (hv : 0<v) (hA : IsApproximateSubgroup C (A:Set (SL q)))
    (hsz : (A.card:ℝ)≤C/v^2) (hkB : (k:ℝ)≤blockCost q C)
    (hQ : (q:ℝ)≤(6:ℝ)^(8*L)*(R:ℝ)*(blockCost q C)^(smoothLossExponent L))
    (hker : (reduction hk).ker.carrier ⊆ reduction hR '' ((A:Set (SL q))^N)) :
    (q:ℝ)^3*v^2≤C^N*smoothLoss q L C := by
  let B := blockCost q C
  let T := smoothLossExponent L
  let K := (6:ℝ)^(8*L)
  have hB : 0≤B := by dsimp [B,blockCost]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hcount : (R:ℝ)^3≤(q.divisors.card:ℝ)*(k:ℝ)^3*((A^N).card:ℝ) := by exact_mod_cast image_kernel_volume hR hk A N hker
  have harr : ((A^N).card:ℝ)*v^2≤C^N := by
    have hh : (A.card:ℝ)*v^2≤C := (le_div_iff₀ (sq_pos_of_pos hv)).mp hsz
    calc
      _ ≤ (C^(N-1)*A.card)*v^2 := mul_le_mul_of_nonneg_right (hA.card_pow_le (n:=N)) (sq_nonneg _)
      _ = C^(N-1)*((A.card:ℝ)*v^2) := by ring
      _ ≤ C^(N-1)*C := mul_le_mul_of_nonneg_left hh (pow_nonneg hC.le _)
      _ = _ := by rw [←pow_succ,Nat.sub_add_cancel hN]
  have hq3 : (q:ℝ)^3≤(K^3*B^(3*T))*((q.divisors.card:ℝ)*B^3*((A^N).card:ℝ)) := calc
    _ ≤ (K*(R:ℝ)*B^T)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 3
    _ = (K^3*B^(3*T))*(R:ℝ)^3 := by rw [Nat.mul_comm 3 T,pow_mul]; ring
    _ ≤ (K^3*B^(3*T))*((q.divisors.card:ℝ)*(k:ℝ)^3*((A^N).card:ℝ)) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ _ := by gcongr
  calc
    _ ≤ ((K^3*B^(3*T))*((q.divisors.card:ℝ)*B^3*((A^N).card:ℝ)))*v^2 := mul_le_mul_of_nonneg_right hq3 (sq_nonneg _)
    _ = ((A^N).card*v^2)*smoothLoss q L C := by
      change _ = _*((q.divisors.card:ℝ)*K^3*B^(3*(T+1)))
      rw [Nat.mul_add,mul_one,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right harr (by dsimp [smoothLoss,blockCost]; positivity)

theorem smooth_obstruction {q H L : ℕ} [NeZero q] [NeZero H] (hL : 0<L) (hsize : q^4≤H^L)
    (hsmall : ∀ p∈q.primeFactors,p^(32*L)≤H) (n : ℕ) (A : Finset (SL q)) (g : SL q)
    {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A:Set (SL q)))
    (hsz : (A.card:ℝ)≤C/(l2 (doubles (empirical (shortWalk H q)) n))^2)
    (hmass : C⁻¹≤∑ x∈({g}*A:Finset _),doubles (empirical (shortWalk H q)) n x) :
    (q:ℝ)^3*(l2 (doubles (empirical (shortWalk H q)) n))^2≤C^(smoothLength L)*smoothLoss q L C := by
  obtain ⟨R,k,hR,hk,hkB,hQ,hker⟩ := smooth_kernel hL hsize hsmall n A g hC hA hmass
  have hv := WeightedBSG.l2_pos_of_sum_one _ (ProjectedWalk.doubles_probability
    (f:=empirical (shortWalk H q)) (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) n).2
  exact norm_from_kernel (by dsimp [smoothLength,anchoredLength]; positivity) hR hk A hC hv hA hsz hkB hQ hker

end
end Dedekind.BlockGrowth
