import Dedekind.SquarefreeBlockCover
import Dedekind.GeneralKloostermanBound

/-! # A quantitative cardinality obstruction to failed flattening on smooth squarefree moduli -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)

noncomputable section

def blockLoss (M r : ℕ) (C : ℝ) := ((M.divisors.card:ℝ)*(blockCost M C)^(3*r))^r

def blockPowerLoss (M r L : ℕ) (C : ℝ) := ((M.divisors.card:ℝ)*(blockCost M C)^(3*(r*L)))^r

theorem sl_lower_in_divisor {M d : ℕ} [NeZero M] (hd : 0<d) (h : d∣M) :
    d^3≤ M.divisors.card*Nat.card (SL d) := by
  letI : NeZero d := ⟨hd.ne'⟩
  have ht := (GeneralKloosterman.modulus_le_tau_totient d).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne M) h)))
  calc
    _ = d^2*d := by ring
    _ ≤ d^2*(M.divisors.card*d.totient) := Nat.mul_le_mul_left _ ht
    _ = M.divisors.card*(d^2*d.totient) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (SLCardinality.sl_card_lower d hd)

theorem obstruction_card_power {L : ℕ} {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M] (D : ι→ℕ)
    (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M) (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (hprod : ∏ i,D i=M) (hb : ∀ i,SquarefreeBlocks.bounded L (D i)) (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M)
    (H k : ℕ) [NeZero H] (hpair : ∀ i j,D i*D j≤H) (A : Finset (SL M)) (g : SL M)
    {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL M)))
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    (M:ℝ)^3≤((A^(blockLength (Fintype.card ι))).card:ℝ)*blockPowerLoss M (Fintype.card ι) L C := by
  let r := Fintype.card ι
  let N := blockLength r
  obtain ⟨E,hEM,_,hEp,hsize,hall⟩ := actual_cover_power D hp hd hc hb
    (fun i => h₂.coprime_dvd_right (hd i)) (fun i => h₃.coprime_dvd_right (hd i)) H k hpair A g hC hA hmass
  letI (i : ι) : NeZero (E i) := ⟨(hEp i).ne'⟩
  let T := A^N
  let f (z : T) := fun i => DenseGroup.reduction (hEM i) z.val
  have hsur : Function.Surjective f := by
    intro v
    obtain ⟨z,hz,he⟩ := hall v
    have hmem : z∈T := by change z∈((A^N:Finset _):Set _); simpa only [coe_pow] using hz
    exact ⟨⟨z,hmem⟩,funext he⟩
  have hcard : (∏ i,(Nat.card (SL (E i)):ℝ))≤(T.card:ℝ) := by
    have h := Nat.card_le_card_of_surjective f hsur
    rw [Nat.card_pi,Nat.card_eq_fintype_card (α:=T),Fintype.card_coe] at h
    exact_mod_cast h
  let B := blockCost M C
  let F := (M.divisors.card:ℝ)*B^(3*(r*L))
  have hB : 0≤B := by dsimp [B,blockCost]; positivity
  have hF : 0≤F := by dsimp [F]; positivity
  have hrow (i : ι) : (D i:ℝ)^3≤(Nat.card (SL (E i)):ℝ)*F := by
    have hL : (E i:ℝ)^3≤(M.divisors.card:ℝ)*(Nat.card (SL (E i)):ℝ) := by exact_mod_cast sl_lower_in_divisor (hEp i) (hEM i)
    calc
      _ ≤ ((E i:ℝ)*B^(r*L))^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hsize i) 3
      _ = (E i:ℝ)^3*B^(3*(r*L)) := by rw [mul_pow,←pow_mul,Nat.mul_comm (r*L) 3]
      _ ≤ ((M.divisors.card:ℝ)*(Nat.card (SL (E i)):ℝ))*B^(3*(r*L)) := mul_le_mul_of_nonneg_right hL (pow_nonneg hB _)
      _ = _ := by dsimp [F]; ring
  calc
    _ = ∏ i,(D i:ℝ)^3 := by rw [←hprod,Nat.cast_prod,Finset.prod_pow]
    _ ≤ ∏ i,(Nat.card (SL (E i)):ℝ)*F := Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => hrow i)
    _ = (∏ i,(Nat.card (SL (E i)):ℝ))*F^r := by simp [prod_mul_distrib,r]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (pow_nonneg hF _)

theorem obstruction_norm_power {L : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ} [NeZero M] (D : ι→ℕ)
    (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M) (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (hprod : ∏ i,D i=M) (hb : ∀ i,SquarefreeBlocks.bounded L (D i)) (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M)
    (H k : ℕ) [NeZero H] (hpair : ∀ i j,D i*D j≤H) (A : Finset (SL M)) (g : SL M)
    {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL M)))
    (hsize : (A.card:ℝ)≤C/(l2 (doubles (empirical (shortWalk H M)) k))^2)
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    (M:ℝ)^3*(l2 (doubles (empirical (shortWalk H M)) k))^2≤C^(blockLength (Fintype.card ι))*blockPowerLoss M (Fintype.card ι) L C := by
  let r := Fintype.card ι
  let N := blockLength r
  let T := l2 (doubles (empirical (shortWalk H M)) k)
  have hT : 0<T := WeightedBSG.l2_pos_of_sum_one _ (ProjectedWalk.doubles_probability
    (f:=empirical (shortWalk H M)) (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) k).2
  have hsz : (A.card:ℝ)*T^2≤C := (le_div_iff₀ (sq_pos_of_pos hT)).mp hsize
  have hr : 0<r := Fintype.card_pos
  have hN : 0<N := by dsimp [N,blockLength]; positivity
  have loss₀ : 0≤blockPowerLoss M r L C := by dsimp [blockPowerLoss,blockCost]; positivity
  have hac : ((A^N).card:ℝ)*T^2≤C^N := by
    calc
      _ ≤ (C^(N-1)*A.card)*T^2 := mul_le_mul_of_nonneg_right (hA.card_pow_le (n:=N)) (sq_nonneg _)
      _ = C^(N-1)*(A.card*T^2) := by ring
      _ ≤ C^(N-1)*C := mul_le_mul_of_nonneg_left hsz (pow_nonneg hC.le _)
      _ = _ := by rw [←pow_succ,Nat.sub_add_cancel hN]
  have hvol := obstruction_card_power D hp hd hc hprod hb h₂ h₃ H k hpair A g hC hA hmass
  calc
    _ ≤ (((A^N).card:ℝ)*blockPowerLoss M r L C)*T^2 := mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
    _ = (((A^N).card:ℝ)*T^2)*blockPowerLoss M r L C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hac loss₀

theorem obstruction_card {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M] (D : ι→ℕ)
    (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M) (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (hprod : ∏ i,D i=M) (hsq : ∀ i,Squarefree (D i)) (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M)
    (H k : ℕ) [NeZero H] (hpair : ∀ i j,D i*D j≤H) (A : Finset (SL M)) (g : SL M)
    {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL M)))
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    (M:ℝ)^3≤((A^(blockLength (Fintype.card ι))).card:ℝ)*blockLoss M (Fintype.card ι) C := by
  simpa only [blockPowerLoss,blockLoss,Nat.mul_one] using obstruction_card_power D hp hd hc hprod
    (fun i => (hsq i).natFactorization_le_one) h₂ h₃ H k hpair A g hC hA hmass

theorem obstruction_norm {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ} [NeZero M] (D : ι→ℕ)
    (hp : ∀ i,0<D i) (hd : ∀ i,D i∣M) (hc : Pairwise (fun i j => (D i).Coprime (D j)))
    (hprod : ∏ i,D i=M) (hsq : ∀ i,Squarefree (D i)) (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M)
    (H k : ℕ) [NeZero H] (hpair : ∀ i j,D i*D j≤H) (A : Finset (SL M)) (g : SL M)
    {C : ℝ} (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL M)))
    (hsize : (A.card:ℝ)≤C/(l2 (doubles (empirical (shortWalk H M)) k))^2)
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x) :
    (M:ℝ)^3*(l2 (doubles (empirical (shortWalk H M)) k))^2≤C^(blockLength (Fintype.card ι))*blockLoss M (Fintype.card ι) C := by
  simpa only [blockPowerLoss,blockLoss,Nat.mul_one] using obstruction_norm_power D hp hd hc hprod
    (fun i => (hsq i).natFactorization_le_one) h₂ h₃ H k hpair A g hC hA hsize hmass

end
end Dedekind.BlockGrowth
