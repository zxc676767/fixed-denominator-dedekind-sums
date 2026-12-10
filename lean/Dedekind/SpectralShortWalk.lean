import Dedekind.SpectralShortWalkOperator
import Dedekind.PrimePowerFlatteningLimit
import Dedekind.Conductor

/-! # High-dimensional spectral decay of the double-translation operator modulo powers of seven -/

open Filter
open scoped Topology

namespace Dedekind.SpectralShortWalk

open Nonsplit (SL)
open SpectralFlattening (Unitary Irreducible)

universe u

noncomputable section

/-- One doubling index works simultaneously for every sufficiently large modulus and
every irreducible unitary representation. -/
theorem eventual_power_bound (L : ℕ) (hL : 0 < L) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V]
        [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
        (ρ : Representation ℂ (SL (7^n)) V), Unitary ρ → Irreducible ρ →
      ‖operator ρ (sigma (7^(n/L)) (7^n))‖ ^ (2 ^ (k+1)) ≤
        ((7:ℝ)^n)^ζ / Real.sqrt (Module.finrank ℂ V : ℝ) := by
  obtain ⟨k, hk⟩ := PrimePowerFlattening.eventual_flattening L hL ζ hζ
  refine ⟨k, ?_⟩
  filter_upwards [hk] with n hn
  intro V _ _ _ _ ρ hu hi
  let q := (7:ℝ)^n
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : (Fintype.card (SL (7^n)) : ℝ) ≤ q^3 := by
    have hc := SLCardinality.sl_card_upper (7^n) (by positivity)
    rw [Nat.card_eq_fintype_card] at hc
    dsimp [q]
    exact_mod_cast hc
  have hroot : Real.sqrt (q^3) = q^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hq.le]
    norm_num
  rw [← norm_shortWalk_doubles (7^(n/L)) (7^n) ρ hu]
  apply SpectralFlattening.fourierOperator_norm_le_of_flattening ρ hu hi _
    (Nat.cast_pos.mpr Module.finrank_pos) le_rfl
  rw [countingL2_real]
  change Real.sqrt (Fintype.card (SL (7^n)) : ℝ) *
    WeightedBSG.l2 (PrimePowerFlattening.law n (n/L) k) ≤ q^ζ
  calc
    _ ≤ Real.sqrt (q^3) * q^(-(3/2:ℝ)+ζ) :=
      mul_le_mul (Real.sqrt_le_sqrt hc) hn (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = q^ζ := by
      rw [hroot, ← Real.rpow_add hq]
      congr 1
      ring

/-- A power-saving for the single double translation on all irreducible unitary
representations of dimension at least a prescribed positive power of the modulus. -/
theorem eventual_dimension_decay (L : ℕ) (hL : 0 < L) (θ : ℝ) (hθ : 0 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V]
        [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
        (ρ : Representation ℂ (SL (7^n)) V), Unitary ρ → Irreducible ρ →
      ((7:ℝ)^n)^θ ≤ Module.finrank ℂ V →
      ‖operator ρ (sigma (7^(n/L)) (7^n))‖ ≤ ((7:ℝ)^n)^(-ε) := by
  obtain ⟨k, hk⟩ := eventual_power_bound.{u} L hL (θ/4) (by positivity)
  let P : ℕ := 2^(k+1)
  have hP : 0 < P := by dsimp [P]; positivity
  let ε := (θ/4) / (P : ℝ)
  refine ⟨ε, by dsimp [ε]; positivity, ?_⟩
  filter_upwards [hk] with n hn
  intro V _ _ _ _ ρ hu hi hdim
  let q := (7:ℝ)^n
  have hq : 0 < q := by dsimp [q]; positivity
  have hsqrt : Real.sqrt (q^θ) = q^(θ/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
    congr 1
    ring
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hq.le _) hP.ne').mp
  calc
    _ ≤ q^(θ/4) / Real.sqrt (Module.finrank ℂ V : ℝ) := hn ρ hu hi
    _ ≤ q^(θ/4) / Real.sqrt (q^θ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hq.le _)
        (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hq _)) (Real.sqrt_le_sqrt hdim)
    _ = (q^(-ε))^P := by
      rw [hsqrt, ← Real.rpow_sub hq, ← Real.rpow_mul_natCast hq.le]
      congr 1
      dsimp [ε]
      field_simp
      ring

/-- The representation factors through level `r+1` and detects the final
reduction kernel at that level. -/
def HasConductor {n r : ℕ} (hr : r+1 ≤ n) {V : Type u}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (SL (7^n)) V) : Prop :=
  ∃ τ : Representation ℂ (SL (7^(r+1))) V,
    ρ = τ.comp (DenseGroup.reduction (pow_dvd_pow 7 hr)) ∧
      ∃ g, Conductor.lastReduction 7 r g = 1 ∧ τ g ≠ 1

/-- The uniform saving holds on every irreducible unitary representation whose
actual conductor at some level in the tower is at least `q^θ`. -/
theorem eventual_high_conductor_decay (L : ℕ) (hL : 0 < L) (θ : ℝ) (hθ : 0 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V]
        [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
        (ρ : Representation ℂ (SL (7^n)) V), Unitary ρ → Irreducible ρ →
      (∃ r : ℕ, ∃ hr : r+1 ≤ n, HasConductor hr ρ ∧ ((7:ℝ)^n)^θ ≤ (7:ℝ)^(r+1)) →
      ‖operator ρ (sigma (7^(n/L)) (7^n))‖ ≤ ((7:ℝ)^n)^(-ε) := by
  obtain ⟨ε, hε, ht⟩ := eventual_dimension_decay.{u} L hL (θ/2) (by positivity)
  have ht8 : Tendsto (fun n : ℕ => ((7:ℝ)^n)^(θ/2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < θ/2 by positivity)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 7))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [ht, ht8.eventually_ge_atTop 8] with n hn h8
  intro V _ _ _ _ ρ hu hi hc
  obtain ⟨r, hr, ⟨τ, _, hτ⟩, hbig⟩ := hc
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hd : (7:ℝ)^(r+1) ≤ 8*(Module.finrank ℂ V : ℝ) := by
    exact_mod_cast Conductor.prime_power_dimension r τ hτ
  apply hn ρ hu hi
  let q := (7:ℝ)^n
  have hq : 0 < q := by dsimp [q]; positivity
  have hpow : q^(θ/2)*q^(θ/2) = q^θ := by
    rw [← Real.rpow_add hq]
    congr 1
    ring
  have h8' : 8*q^(θ/2) ≤ q^θ := by
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hq.le _)
  change q^θ ≤ _ at hbig
  change q^(θ/2) ≤ _
  linarith

/-- In particular the estimate holds for every representation with exact conductor
`7^(n+1)`, expressed by detecting the kernel of the last reduction. -/
theorem eventual_full_conductor_decay (L : ℕ) (hL : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V]
        [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
        (ρ : Representation ℂ (SL (7^(n+1))) V), Unitary ρ → Irreducible ρ →
      (∃ g, Conductor.lastReduction 7 n g = 1 ∧ ρ g ≠ 1) →
      ‖operator ρ (sigma (7^((n+1)/L)) (7^(n+1)))‖ ≤ ((7:ℝ)^(n+1))^(-ε) := by
  obtain ⟨ε, hε, ht⟩ := eventual_dimension_decay.{u} L hL (1/2) (by norm_num)
  rw [eventually_atTop] at ht
  obtain ⟨n₀, ht⟩ := ht
  refine ⟨ε, hε, eventually_atTop.mpr ⟨max n₀ 2, ?_⟩⟩
  intro n hn V _ _ _ _ ρ hu hi hcond
  have hn' : 2 ≤ n := (le_max_right n₀ 2).trans hn
  have ht' := ht (n+1) (by omega) ρ hu hi
  apply ht'
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hd : (7:ℝ)^(n+1) ≤ 8*(Module.finrank ℂ V : ℝ) := by
    exact_mod_cast Conductor.prime_power_dimension n ρ hcond
  let q := (7:ℝ)^(n+1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h64 : 64 ≤ q := calc
    (64:ℝ) ≤ 7^3 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8 : 8 ≤ Real.sqrt q := by
    calc
      (8:ℝ) = Real.sqrt 64 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt h64
  change q^(1/2:ℝ) ≤ _
  rw [← Real.sqrt_eq_rpow]
  change q ≤ _ at hd
  nlinarith only [hd, Real.sq_sqrt hq,
    mul_nonneg (Real.sqrt_nonneg q) (sub_nonneg.mpr h8)]

end
end Dedekind.SpectralShortWalk
