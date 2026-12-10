import Dedekind.GeneralFoldedStop

/-! # Uniform, unrestricted-denominator quantitative separation at a power cutoff -/

open Filter Finset MeasureTheory
open scoped Topology BigOperators Classical

namespace Dedekind.GeneralStopped

open GeneralInverseCorrelation (harmonicFactor meshError)
open GeneralKloosterman (scale)
open SevenStoppedCorrelation (probability mass)
open SevenFoldedCorrelation (endsProbability halfMass branchProbability)

noncomputable section

def cutoff (α : ℝ) (q : ℕ) : ℕ := ⌊(q:ℝ)^α⌋₊

private theorem harmonic_factor_bound {δ : ℝ} (hδ : 0<δ) :
    ∃ C:ℝ, 0<C ∧ ∀ q:ℕ, 0<q → harmonicFactor q ≤ C*(q:ℝ)^δ := by
  have hd : 0<δ/2 := by linarith
  obtain ⟨C,hC,hτ⟩ := divisors_card_subpower hd
  refine ⟨2*C*(1+1/(δ/2)),by positivity,?_⟩
  intro q hq
  let Q := (q:ℝ)
  have hQ : 0<Q := Nat.cast_pos.mpr hq
  have hQ₁ : 1≤Q := by dsimp only [Q]; exact_mod_cast (show 1≤q from hq)
  have hpow : 1≤Q^(δ/2) := Real.one_le_rpow hQ₁ hd.le
  have hH : (harmonic q:ℝ) ≤ (1+1/(δ/2))*Q^(δ/2) := by
    calc
      _ ≤ 1+Real.log Q := harmonic_le_one_add_log _
      _ ≤ Q^(δ/2) + Q^(δ/2)/(δ/2) := add_le_add hpow (Real.log_le_rpow_div hQ.le hd)
      _ = _ := by ring
  have hh : (0:ℝ)≤(harmonic q:ℝ) := by exact_mod_cast (harmonic_pos hq.ne').le
  change 2*(q.divisors.card:ℝ)*(harmonic q:ℝ) ≤ 2*C*(1+1/(δ/2))*Q^δ
  calc
    _ ≤ 2*(C*Q^(δ/2))*((1+1/(δ/2))*Q^(δ/2)) := by gcongr; exact hτ q hq
    _ = (2*C*(1+1/(δ/2)))*(Q^(δ/2)*Q^(δ/2)) := by ring
    _ = _ := by rw [←Real.rpow_add hQ,show δ/2+δ/2=δ by ring]

private theorem mesh_bound {δ : ℝ} (hδ : 0<δ) :
    ∃ C:ℝ, 0<C ∧ ∀ q:ℕ, 0<q → meshError q ≤ C*(q:ℝ)^(δ-1) := by
  obtain ⟨C,hC,h⟩ := four_pow_primeFactors_subpower hδ
  refine ⟨2*C,by positivity,?_⟩
  intro q hq
  have hQ := Nat.cast_pos (α:=ℝ).mpr hq
  unfold meshError
  calc
    _ ≤ 2*(C*(q:ℝ)^δ)/q := by gcongr; exact h q hq
    _ = _ := by rw [Real.rpow_sub hQ,Real.rpow_one]; ring

theorem catalogue_bound {α : ℝ} (hα : 0≤α) {q : ℕ} (hq : 0<q) :
    ((admissibleWords (cutoff α q)).card:ℝ) ≤ 16*(q:ℝ)^(2*α) := by
  have hQ : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from hq)
  have hpow := Real.one_le_rpow hQ hα
  have hf : (cutoff α q:ℝ)≤(q:ℝ)^α := Nat.floor_le (by positivity)
  calc
    _ ≤ (3*(cutoff α q:ℝ)+1)^2 := by exact_mod_cast admissibleWords_card_le (cutoff α q)
    _ ≤ (4*(q:ℝ)^α)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [two_mul,Real.rpow_add (Nat.cast_pos.mpr hq)]; ring

private theorem eventual_cutoff {α : ℝ} (ha : α<1) :
    ∀ᶠ q : ℕ in atTop, 2*cutoff α q<q := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually_gt_atTop 2,eventually_ge_atTop 1] with q hlarge hq
  have hQ : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hreal : (2:ℝ)*(cutoff α q:ℝ)<q := by
    calc
      _ ≤ 2*(q:ℝ)^α := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hQ.le _)) (by norm_num)
      _ < (q:ℝ)^(1-α)*(q:ℝ)^α := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hQ _)
      _ = _ := by rw [←Real.rpow_add hQ,sub_add_cancel,Real.rpow_one]
  exact_mod_cast hreal

/-- The two arithmetic losses, including endpoint discrepancy, are uniformly absorbed into
a power saving when the two catalogue sizes have product below q^(1/4). -/
theorem error_power (α : ℝ) (hα : 0≤α) (ha : α<1/16) :
    ∃ C η:ℝ, 0<C ∧ 0<η ∧ ∀ q:ℕ, 0<q →
      error q ((admissibleWords (cutoff α q)).card:ℝ) ≤ C*(q:ℝ)^(-η) := by
  let δ := (1/4-4*α)/6
  let η := 1/4-4*α-3*δ
  have hd : 0<δ := by dsimp [δ]; linarith
  have hη : 0<η := by dsimp [η,δ]; linarith
  obtain ⟨S,hS,hs⟩ := GeneralKloosterman.scale_le_subpower hd
  obtain ⟨H,hH,hh⟩ := harmonic_factor_bound hd
  obtain ⟨M,hM,hm⟩ := mesh_bound hd
  let B := 32*H
  refine ⟨S*B*(1+B)+32*M,η,by dsimp [B]; positivity,hη,?_⟩
  intro q hq
  let Q := (q:ℝ)
  let J := ((admissibleWords (cutoff α q)).card:ℝ)
  let A := Q^(2*α+δ)
  have hQ : 0<Q := Nat.cast_pos.mpr hq
  have hQ₁ : 1≤Q := by dsimp only [Q]; exact_mod_cast (show 1≤q from hq)
  letI : NeZero q := ⟨hq.ne'⟩
  have hJ : J ≤ 16*Q^(2*α) := catalogue_bound hα hq
  have hA : 1≤A := Real.one_le_rpow hQ₁ (by linarith)
  have hB : 0<B := by dsimp [B]; positivity
  have hHpos := GeneralInverseCorrelation.harmonicFactor_nonneg q
  have hSpos := GeneralKloosterman.scale_nonneg q
  have hMpos : 0 ≤ meshError q := by unfold meshError; positivity
  have hP : 2*J*harmonicFactor q ≤ B*A := by
    calc
      _ ≤ 2*(16*Q^(2*α))*(H*Q^δ) := by gcongr; exact hh q hq
      _ = _ := by dsimp [A,B]; rw [Real.rpow_add hQ]; ring
  have hP' : 1+2*J*harmonicFactor q ≤ (1+B)*A := (add_le_add hA hP).trans_eq (by ring)
  have hcross : scale q*(2*J*harmonicFactor q)*(1+2*J*harmonicFactor q) ≤ S*B*(1+B)*Q^(-η) := by
    calc
      _ ≤ (S*Q^(δ-1/4))*(B*A)*((1+B)*A) := by gcongr; exact hs q hq
      _ = (S*B*(1+B))*(Q^(δ-1/4)*Q^(2*α+δ)*Q^(2*α+δ)) := by dsimp [A]; ring
      _ = _ := by rw [←Real.rpow_add hQ,←Real.rpow_add hQ]; congr 2; dsimp [η]; ring
  have hmesh : 2*J*meshError q ≤ 32*M*Q^(-η) := by
    calc
      _ ≤ 2*(16*Q^(2*α))*(M*Q^(δ-1)) := by gcongr; exact hm q hq
      _ = (32*M)*(Q^(2*α)*Q^(δ-1)) := by ring
      _ ≤ _ := by
        rw [←Real.rpow_add hQ]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ₁ (by dsimp [η]; linarith)) (by positivity)
  exact (add_le_add hcross hmesh).trans_eq (by ring)

/-- Uniform quantitative simultaneous law of the *literal* two ends, along all integers.
Each of the two families of admissible words may vary freely with q. -/
theorem eventual_ends_error (α : ℝ) (hα : 0≤α) (ha : α<1/16) :
    ∃ C η:ℝ, 0<C ∧ 0<η ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (s t : Finset (List ℕ)),
      s⊆admissibleWords (cutoff α q) → t⊆admissibleWords (cutoff α q) →
      |endsProbability q (cutoff α q) s t -
        volume.real (⋃ w∈s, realStoppedCell (cutoff α q) w)*
          (2*volume.real ((⋃ w∈t, realStoppedCell (cutoff α q) w) ∩ Set.Iic (1/2:ℝ)))|
        ≤ C*(q:ℝ)^(-η) := by
  obtain ⟨C,η,hC,hη,h⟩ := error_power α hα ha
  refine ⟨2*C,η,by positivity,hη,?_⟩
  filter_upwards [eventual_cutoff (show α<1 by linarith),eventually_ge_atTop 3] with q hcut hq
  intro _ s t hs ht
  exact (ends_error (by omega) hcut s t hs ht).trans
    ((mul_le_mul_of_nonneg_left (h q (by omega)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

theorem eventual_inverse_error (α : ℝ) (hα : 0≤α) (ha : α<1/16) :
    ∃ C η:ℝ, 0<C ∧ 0<η ∧ ∀ᶠ q : ℕ in atTop, ∀ s t : Finset (List ℕ),
      s⊆admissibleWords (cutoff α q) → t⊆admissibleWords (cutoff α q) →
      |probability q (cutoff α q) s t-mass (cutoff α q) s*mass (cutoff α q) t| ≤ C*(q:ℝ)^(-η) := by
  obtain ⟨C,η,hC,hη,h⟩ := error_power α hα ha
  refine ⟨C,η,hC,hη,?_⟩
  filter_upwards [eventual_cutoff (show α<1 by linarith),eventually_ge_atTop 3] with q hcut hq
  intro s t hs ht
  letI : NeZero q := ⟨by omega⟩
  exact (inverse_error (by omega) hcut s t hs ht).trans (h q (by omega))

end
end Dedekind.GeneralStopped
