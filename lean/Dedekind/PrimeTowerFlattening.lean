import Dedekind.SquarefreeBlockKernel

/-! # Quantitative flattening on deep prime powers for arbitrary translation intervals -/

open Filter
open scoped Pointwise Classical Topology

namespace Dedekind.PrimeTower

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)
open PrimePowerFlattening (wordLength)
open BlockGrowth (blockCost)

noncomputable section

/-- For a prime power every exceptional level from the coarse projection is a
smaller power of the same prime. The actual interval may have any length above
that projection modulus. -/
theorem finite_step {p n L H : ℕ} [NeZero p] [NeZero H] (hp : p.Prime)
    (hL : 0<L) (h8 : 8≤n/L) (hH : p^(n/L)≤H) (k : ℕ) (δ β : ℝ) :
    let q := (p:ℝ)^n
    let C := q^(12480*δ)
    let X := blockCost (p^n) C
    2≤q^δ → X≤(p:ℝ)^((n/L)/4) →
    2*C^(wordLength L)*X^3≤q^(3-2*β) →
    q^(-β)<l2 (doubles (empirical (shortWalk H (p^n))) k) →
    l2 (doubles (empirical (shortWalk H (p^n))) (k+1)) ≤
      q^(-δ)*l2 (doubles (empirical (shortWalk H (p^n))) k) := by
  intro q C X hscale hidx hloss hhigh
  have hq : 0<q := pow_pos (Nat.cast_pos.mpr hp.pos) _
  apply PrimePowerFlattening.doubling_of_norm_obstruction k hq hscale _ hhigh
  intro A g _ _ hA hsize hmass
  have hC := Real.rpow_pos_of_pos hq (12480*δ)
  let s := n/L
  have hs : s≤n := Nat.div_le_self _ _
  obtain ⟨d,hd,hsmall,hcover⟩ :=
    BlockGrowth.kernel_of_mass (pow_dvd_pow p hs) H k hH A g hC hA hmass
  obtain ⟨h,hh,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hpow : (p:ℝ)^h≤X := by exact_mod_cast hsmall
  have hprob := (ProjectedWalk.doubles_probability (f:=empirical (shortWalk H (p^n)))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) k).2
  have he := PrimePowerFlattening.norm_bound_of_cover hp hs h8 hL le_rfl hh hC hpow hidx A hA
    _ (WeightedBSG.l2_pos_of_sum_one _ hprob) hsize hcover
  rw [Nat.mul_comm 3 n,pow_mul] at he
  exact he.trans hloss

private def expense (L : ℕ) : ℕ := (1+12480*wordLength L)+798800*3

/-- One exponent works for all primes, all intervals, and all sufficiently
deep exponents. The three displayed scale bounds only involve the modulus. -/
theorem choose_scale (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p n : ℕ, p.Prime → 8*L≤n →
      let q := (p:ℝ)^n
      let z := q^δ
      let C := q^(12480*δ)
      let X := blockCost (p^n) C
      64≤z → ((p^n).divisors.card:ℝ)≤z → (8:ℝ)^(p^n).primeFactors.card≤z →
      X≤(p:ℝ)^((n/L)/4) ∧ 2*C^(wordLength L)*X^3≤q^(2*ζ) := by
  have hLr : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  let D := expense L
  let δ := min (ζ/((D:ℝ)+1)) (1/(8*(L:ℝ)*798800))
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hD : δ*(D:ℝ)≤ζ := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<D+1)).mp (min_le_left _ _ : δ≤_)
    nlinarith only [h,hδ]
  have hδL : 8*(L:ℝ)*(δ*798800)≤1 := by
    have h := (le_div_iff₀ (by positivity : 0<8*(L:ℝ)*798800)).mp (min_le_right _ _ : δ≤_)
    linarith only [h]
  refine ⟨δ,hδ,?_⟩
  intro p n hp hn q z C X h64 hτ hω
  have hpr : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  have hq₁ : 1≤q := one_le_pow₀ hpr
  have hq : 0<q := zero_lt_one.trans_le hq₁
  have hz : 0≤z := Real.rpow_nonneg hq.le _
  have hC : C=z^12480 := by
    change q^(12480*δ)=(q^δ)^12480
    rw [mul_comm (12480:ℝ) δ]
    exact Real.rpow_mul_natCast hq.le δ 12480
  have hX : X≤z^798800 := by
    calc
      _ ≤ z^16*(z*z*(z^12480)^2)^32 := by dsimp [X,blockCost]; rw [hC]; gcongr
      _ = z^798800 := by ring
  have hX₀ : 0≤X := by dsimp [X,blockCost]; positivity
  let s := n/L
  have h8 : 8≤s := (Nat.le_div_iff_mul_le hL).mpr hn
  have hnlt : n<(s+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self s)
  have hns : n≤(8*(s/4))*L := hnlt.le.trans (Nat.mul_le_mul_right L (by omega))
  have hnsr : (n:ℝ)≤(8*((s/4:ℕ):ℝ))*L := by exact_mod_cast hns
  have hex : (n:ℝ)*(δ*798800)≤((s/4:ℕ):ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hnsr (show 0≤δ*798800 by positivity),
      mul_le_mul_of_nonneg_left hδL (Nat.cast_nonneg (s/4) : 0≤((s/4:ℕ):ℝ))]
  constructor
  · apply hX.trans
    change (((p:ℝ)^n)^δ)^798800≤(p:ℝ)^(s/4)
    rw [←Real.rpow_mul_natCast hq.le,←Real.rpow_natCast_mul (Nat.cast_nonneg p),
      ←Real.rpow_natCast (p:ℝ) (s/4)]
    exact Real.rpow_le_rpow_of_exponent_le hpr (by exact_mod_cast hex)
  · have h2 : (2:ℝ)≤z := by linarith only [h64]
    calc
      _ ≤ z*(z^12480)^(wordLength L)*(z^798800)^3 := by rw [hC]; gcongr
      _ = z^D := by
        rw [←pow_mul,←pow_mul,show z*z^(12480*wordLength L)=z^(1+12480*wordLength L) by rw [pow_add,pow_one],←pow_add]
        rfl
      _ = q^(δ*(D:ℝ)) := (Real.rpow_mul_natCast hq.le δ D).symm
      _ ≤ q^(2*ζ) := Real.rpow_le_rpow_of_exponent_le hq₁ (by linarith only [hD,hζ])

end
end Dedekind.PrimeTower
