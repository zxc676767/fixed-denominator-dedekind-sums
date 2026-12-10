import Dedekind.SquarefreeBlockObstruction
import Dedekind.SquarefreeBlockPartition

/-! # Unconditional flattening of the true walk on smooth squarefree residue groups -/

open Finset Filter
open scoped Classical Pointwise Topology

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open WeightedBSG (l2 conv)
open ProjectedWalk (doubles)

noncomputable section

private def expense (r L : ℕ) := 12480*blockLength r+(1+798800*(3*(r*L)))*r

private theorem loss_le {M : ℕ} (r L : ℕ) {z : ℝ} (hc : 64≤z)
    (hτ : (M.divisors.card:ℝ)≤z) (hω : (8:ℝ)^M.primeFactors.card≤z) :
    (z^12480)^(blockLength r)*blockPowerLoss M r L (z^12480) ≤ z^(expense r L) := by
  have hB : blockCost M (z^12480) ≤ z^798800 := calc
    _ ≤ z^16*(z*z*(z^12480)^2)^32 := by dsimp [blockCost]; gcongr
    _ = _ := by ring
  have hb₀ : 0≤blockCost M (z^12480) := by dsimp [blockCost]; positivity
  have he : z*(z^798800)^(3*(r*L))=z^(1+798800*(3*(r*L))) := by rw [←pow_mul,pow_add,pow_one]
  have hl : blockPowerLoss M r L (z^12480)≤(z^(1+798800*(3*(r*L))))^r := by
    rw [←he]; dsimp [blockPowerLoss]; gcongr
  calc
    _ ≤ (z^12480)^(blockLength r)*(z^(1+798800*(3*(r*L))))^r := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add]; rfl

private theorem absorb (f : ℕ→ℝ) (h : ∀ δ : ℝ,0<δ → ∃ C : ℝ,0<C ∧ ∀ M : ℕ,0<M → f M≤C*(M:ℝ)^δ)
    {δ : ℝ} (hδ : 0<δ) : ∀ᶠ M : ℕ in atTop,f M≤(M:ℝ)^δ := by
  obtain ⟨C,_,hC⟩ := h (δ/2) (by positivity)
  have ht := (tendsto_rpow_atTop (show 0<δ/2 by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop 1] with M hbig hM
  have hp : (0:ℝ)<M := Nat.cast_pos.mpr hM
  calc
    _ ≤ C*(M:ℝ)^(δ/2) := hC M hM
    _ ≤ (M:ℝ)^(δ/2)*(M:ℝ)^(δ/2) := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [←Real.rpow_add hp]; congr 1; ring

theorem small_losses {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ M : ℕ in atTop,64≤(M:ℝ)^δ ∧ (M.divisors.card:ℝ)≤(M:ℝ)^δ ∧ (8:ℝ)^M.primeFactors.card≤(M:ℝ)^δ := by
  have ht := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hτ := absorb (fun M => (M.divisors.card:ℝ)) (fun _ h => divisors_card_subpower h) hδ
  have h₄ := absorb (fun M => (4:ℝ)^M.primeFactors.card) (fun _ h => four_pow_primeFactors_subpower h) (show 0<δ/2 by positivity)
  filter_upwards [ht.eventually_ge_atTop 64,hτ,h₄,eventually_ge_atTop 1] with M h64 htau hfour hM
  refine ⟨h64,htau,?_⟩
  have hp : (0:ℝ)<M := Nat.cast_pos.mpr hM
  calc
    _ ≤ ((4:ℝ)^2)^M.primeFactors.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((4:ℝ)^M.primeFactors.card)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((M:ℝ)^(δ/2))^2 := pow_le_pow_left₀ (by positivity) hfour 2
    _ = _ := by rw [←Real.rpow_mul_natCast hp.le]; congr 1; norm_num

private theorem flatten_step {M L : ℕ} [NeZero M] (H k r : ℕ) [NeZero H] (hr : 0<r)
    (hb : SquarefreeBlocks.bounded L M) (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M) (hsize : M^4≤H^r)
    (hsmooth : ∀ p∈M.primeFactors,(p^M.factorization p)^4≤H) (δ β : ℝ) (hscale : 2≤(M:ℝ)^δ)
    (hloss : ((M:ℝ)^(12480*δ))^(blockLength r)*blockPowerLoss M r L ((M:ℝ)^(12480*δ))≤(M:ℝ)^(3-2*β))
    (hhigh : (M:ℝ)^(-β) < l2 (doubles (empirical (shortWalk H M)) k)) :
    l2 (doubles (empirical (shortWalk H M)) (k+1))≤(M:ℝ)^(-δ)*l2 (doubles (empirical (shortWalk H M)) k) := by
  letI : NeZero r := ⟨hr.ne'⟩
  obtain ⟨D,hpos,hcop,hprod,hpair,hd⟩ := SquarefreeBlocks.split_prime_powers M H r (NeZero.pos M) hr hsize hsmooth
  have hp : (0:ℝ)<M := Nat.cast_pos.mpr (NeZero.pos M)
  let μ := doubles (empirical (shortWalk H M)) k
  have hprob := ProjectedWalk.doubles_probability (f:=empirical (shortWalk H M))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) k
  by_contra! hfail
  have hflat : l2 μ≤(M:ℝ)^δ*l2 (conv μ μ) := by
    rw [Real.rpow_neg hp.le,←div_eq_inv_mul,div_lt_iff₀ (Real.rpow_pos_of_pos hp _)] at hfail
    simpa only [μ,doubles,mul_comm] using hfail.le
  obtain ⟨A,g,hA,hs,hm,_⟩ := WeightedBSG.weighted_bsg_at_scale μ hprob.1 hprob.2
    (PrimePowerFlattening.doubles_symmetric PrimePowerFlattening.short_walk_symmetric k) (M:ℝ) δ hp hscale hflat
  have hbound := obstruction_norm_power D hpos hd hcop hprod (fun i => SquarefreeBlocks.bounded_of_dvd (NeZero.ne M) (hd i) hb) h₂ h₃ H k hpair A g
    (Real.rpow_pos_of_pos hp _) hA hs hm
  simp only [Fintype.card_fin] at hbound
  have he : (M:ℝ)^(3-2*β)=(M:ℝ)^3*((M:ℝ)^(-β))^2 := by
    rw [show (3-2*β:ℝ)=(3:ℝ)+(-β)*(2:ℕ) by ring,Real.rpow_add hp,Real.rpow_mul_natCast hp.le,
      show ((M:ℝ)^(3:ℝ))=(M:ℝ)^3 by norm_num]
  rw [he] at hloss
  exact (not_lt_of_ge (hbound.trans hloss)) (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hhigh (Real.rpow_nonneg hp.le _) (by decide : 2≠0)) (pow_pos hp 3))

/-- Unconditional counting-ℓ² flattening at the full modulus. A uniformly
bounded number of doublings works for every sufficiently large squarefree
`M` meeting the displayed size and smoothness conditions. -/
theorem eventual_flattening_bounded (L r : ℕ) (hr : 0<r) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (H : ℕ) [NeZero H],
      SquarefreeBlocks.bounded L M → Nat.Coprime 2 M → Nat.Coprime 3 M → M^4≤H^r → (∀ p∈M.primeFactors,(p^M.factorization p)^4≤H) →
      l2 (doubles (empirical (shortWalk H M)) k) ≤ (M:ℝ)^(-(3/2:ℝ)+ζ) := by
  let T := expense r L
  let δ := ζ/((T:ℝ)+1)
  let β := 3/2-ζ
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hd : δ*(T:ℝ)≤2*ζ := by
    have he : δ*((T:ℝ)+1)=ζ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hδ,hζ]
  obtain ⟨k,hk⟩ := exists_nat_ge (β/δ)
  have hk' : β≤(k:ℝ)*δ := (div_le_iff₀ hδ).mp hk
  refine ⟨k,?_⟩
  filter_upwards [small_losses hδ,eventually_ge_atTop 1] with M hl hM
  intro _ H _ hb h₂ h₃ hsize hsmooth
  let q := (M:ℝ)
  let z := q^δ
  have hq : 0<q := Nat.cast_pos.mpr hM
  have hq₁ : 1≤q := by change (1:ℝ)≤M; exact_mod_cast hM
  have hC : q^(12480*δ)=z^12480 := by rw [mul_comm (12480:ℝ) δ]; exact Real.rpow_mul_natCast hq.le δ 12480
  have hbound : (q^(12480*δ))^(blockLength r)*blockPowerLoss M r L (q^(12480*δ))≤q^(3-2*β) := by
    rw [hC]
    apply (loss_le r L hl.1 hl.2.1 hl.2.2).trans
    change (q^δ)^T≤_
    rw [←Real.rpow_mul_natCast hq.le]
    exact Real.rpow_le_rpow_of_exponent_le hq₁ (by dsimp [β]; linarith only [hd])
  have hh := ProjectedWalk.doubling_exponent (f:=empirical (shortWalk H M))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) q δ β hq₁ k hk'
    (fun j _ => flatten_step H j r hr hb h₂ h₃ hsize hsmooth δ β (by linarith only [hl.1]) hbound)
  simpa only [β,neg_sub,neg_add_eq_sub] using hh

theorem eventual_flattening (r : ℕ) (hr : 0<r) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (H : ℕ) [NeZero H],
      Squarefree M → Nat.Coprime 2 M → Nat.Coprime 3 M → M^4≤H^r → (∀ p∈M.primeFactors,p^4≤H) →
      l2 (doubles (empirical (shortWalk H M)) k) ≤ (M:ℝ)^(-(3/2:ℝ)+ζ) := by
  obtain ⟨k,h⟩ := eventual_flattening_bounded 1 r hr ζ hζ
  refine ⟨k,?_⟩
  filter_upwards [h] with q he
  intro _ H _ hs h₂ h₃ hsize hsm
  apply he H hs.natFactorization_le_one h₂ h₃ hsize
  intro p hp
  exact (Nat.pow_le_pow_left (by simpa using Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hs.natFactorization_le_one p)) 4).trans (hsm p hp)

end
end Dedekind.BlockGrowth
