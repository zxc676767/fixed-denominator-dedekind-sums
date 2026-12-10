import Dedekind.MixedStoppedEnds

/-! # A near-square-root stopping cutoff in the full mixed denominator -/

open Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace Dedekind.MixedWalk

open GeneralStopped (cutoff)
open SevenFoldedCorrelation (endsProbability branchProbability halfMass)
open SevenStoppedCorrelation (mass)

noncomputable section

private theorem catalogue {α : ℝ} (hα : 0≤α) {q : ℕ} (hq : 0<q) :
    ((admissibleWords (cutoff α q)).card:ℝ)≤16*(q:ℝ)^(2*α) := by
  have h₁ : (1:ℝ)≤q := by exact_mod_cast hq
  have hp := Real.one_le_rpow h₁ hα
  have hf : (cutoff α q:ℝ)≤(q:ℝ)^α := Nat.floor_le (by positivity)
  calc
    _ ≤ (3*(cutoff α q:ℝ)+1)^2 := by exact_mod_cast admissibleWords_card_le (cutoff α q)
    _ ≤ (4*(q:ℝ)^α)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [two_mul,Real.rpow_add (Nat.cast_pos.mpr hq)]; ring

private theorem small_cutoff {α : ℝ} (ha : α<1) : ∀ᶠ q : ℕ in atTop, 2*cutoff α q<q := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 2,eventually_ge_atTop 1] with q hbig hq
  have hQ : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hreal : 2*(cutoff α q:ℝ)<q := by
    calc
      _ ≤ 2*(q:ℝ)^α := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hQ.le _)) (by norm_num)
      _ < (q:ℝ)^(1-α)*(q:ℝ)^α := mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hQ _)
      _ = _ := by rw [←Real.rpow_add hQ,sub_add_cancel,Real.rpow_one]
  exact_mod_cast hreal

private theorem choose_gap {α : ℝ} (ha : α<1/2) :
    ∃ D : ℕ, 0<D ∧ 4*(1/(D:ℝ))<1-2*α := by
  have hd : 0<1-2*α := by linarith
  obtain ⟨D,hD'⟩ := exists_nat_gt (4/(1-2*α))
  have hD : 0<(D:ℝ) := (div_pos (by norm_num) hd).trans hD'
  refine ⟨D,Nat.cast_pos.mp hD,?_⟩
  have hh := (div_lt_iff₀ hd).mp hD'
  have hh' : 4/(D:ℝ)<1-2*α := (div_lt_iff₀ hD).mpr (by linarith only [hh,mul_comm (D:ℝ) (1-2*α)])
  simpa only [mul_one_div] using hh'

set_option maxHeartbeats 400000 in
private theorem first_scale {α : ℝ} (hα : 0≤α) (ha : α<1/2) {D : ℕ} (hDN : 0<D)
    (hgap : 4*(1/(D:ℝ))<1-2*α) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, [NeZero a] → (a:ℝ)≤((7:ℝ)^n)^((1/(D:ℝ))/24) →
      let q := a*7^n
      2<q ∧ 2*cutoff α q<q ∧ ((admissibleWords (cutoff α q)).card:ℝ)≤((7:ℝ)^n)^(1-2/(D:ℝ)) ∧
        (q:ℝ)≤((7:ℝ)^n)^2 := by
  let θ := 1/(D:ℝ)
  have hθ : 0<θ := by dsimp [θ]; positivity
  change 4*θ<1-2*α at hgap
  have hgrowth : Tendsto (fun n : ℕ => ((7:ℝ)^n)^θ) atTop atTop := (tendsto_rpow_atTop hθ).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<7))
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp (small_cutoff (show α<1 by linarith only [ha]))
  have hseq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<7)
  filter_upwards [hgrowth.eventually_ge_atTop 16,hseq.eventually_ge_atTop (max q₀ 3)] with n h16 hN
  intro a _ hco
  let q := a*7^n
  let E := (7:ℝ)^n
  have hE : 1≤E := one_le_pow₀ (by norm_num)
  have hp := zero_lt_one.trans_le hE
  have hq : 7^n≤q := Nat.le_mul_of_pos_left _ (NeZero.pos a)
  have hq₃ : 3≤q := (le_max_right q₀ 3).trans (hN.trans hq)
  have hqpos : 0<q := by omega
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hqpos
  have hqscale : (q:ℝ)≤E^(1+θ/24) := by
    change ((a*(7^n):ℕ):ℝ)≤E^(1+θ/24)
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.rpow_add hp,Real.rpow_one,mul_comm E]
    exact mul_le_mul_of_nonneg_right hco hp.le
  have hscale : θ+(1+θ/24)*(2*α) ≤ 1-2/(D:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (show 2*α≤1 by linarith) (show 0≤θ/24 by positivity)
    have he : 2/(D:ℝ)=2*θ := by dsimp [θ]; ring
    rw [he]; nlinarith only [hh,hgap,hθ]
  have hcat : ((admissibleWords (cutoff α q)).card:ℝ)≤E^(1-2/(D:ℝ)) := by
    apply (catalogue hα hqpos).trans
    calc
      _ ≤ E^θ*(E^(1+θ/24))^(2*α) := mul_le_mul h16 (Real.rpow_le_rpow hq'.le hqscale (by positivity))
        (Real.rpow_nonneg hq'.le _) (Real.rpow_nonneg hp.le _)
      _ = E^(θ+(1+θ/24)*(2*α)) := by rw [←Real.rpow_mul hp.le,←Real.rpow_add hp]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hE hscale
  refine ⟨hq₃,hq₀ q ((le_max_left q₀ 3).trans (hN.trans hq)),hcat,hqscale.trans ?_⟩
  calc
    _ ≤ E^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hE (by linarith only [hgap,hα])
    _ = E^2 := Real.rpow_ofNat E 2

private theorem change_decay {q E η : ℝ} (hq : 0<q) (hE : 0<E) (hη : 0<η) (h : q≤E^2) :
    E^(-η)≤q^(-(η/2)) := by
  have hh := Real.rpow_le_rpow_of_nonpos hq h (show -(η/2)≤0 by linarith)
  rw [←Real.rpow_natCast_mul hE.le] at hh
  simpa only [Nat.cast_ofNat,show (2:ℝ)*(-(η/2)) = -η by ring] using hh

/-- For each `α<1/2` a fixed positive power of `7^n` is allowed in the
cofactor. The cutoff and the power saving are both measured in the *full*
denominator. The two events may vary arbitrarily with the denominator. -/
theorem eventual_ends_power (α : ℝ) (hα : 0≤α) (ha : α<1/2) :
    ∃ ρ C η : ℝ, 0<ρ ∧ 0<C ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ a : ℕ, [NeZero a] → a.Coprime 7 → (a:ℝ)≤((7:ℝ)^n)^ρ →
      let q := a*7^n
      let Q := cutoff α q
      ∀ s t : Finset (List ℕ), s⊆admissibleWords Q → t⊆admissibleWords Q →
      |endsProbability q Q s t - volume.real (⋃ w∈s, realStoppedCell Q w)*
        (2*volume.real ((⋃ w∈t, realStoppedCell Q w) ∩ Set.Iic (1/2:ℝ)))| ≤ C*(q:ℝ)^(-η) := by
  obtain ⟨D,hD,hgap⟩ := choose_gap ha
  obtain ⟨C,η,hC,hη,hb⟩ := eventual_ends D hD
  refine ⟨(1/(D:ℝ))/24,C,η/2,by positivity,hC,by positivity,?_⟩
  filter_upwards [first_scale hα ha hD hgap,hb] with n hn hb
  intro a _ hc hco
  obtain ⟨hq,hQ,hcat,hsize⟩ := hn a hco
  dsimp only
  intro s t hs ht
  exact (hb a hc hco _ hq hQ hcat s t hs ht).trans (mul_le_mul_of_nonneg_left
    (change_decay (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos a) (by positivity))) (by positivity) hη hsize) hC.le)

/-- Both orientations of the negative inverse have their own half-cylinder law. -/
theorem eventual_branch_power (α : ℝ) (hα : 0≤α) (ha : α<1/2) :
    ∃ ρ C η : ℝ, 0<ρ ∧ 0<C ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ a : ℕ, [NeZero a] → a.Coprime 7 → (a:ℝ)≤((7:ℝ)^n)^ρ →
      let q := a*7^n
      let Q := cutoff α q
      ∀ s t : Finset (List ℕ), s⊆admissibleWords Q → t⊆admissibleWords Q → ∀ b : Bool,
      |branchProbability q Q s t b-mass Q s*halfMass Q t|≤C*(q:ℝ)^(-η) := by
  obtain ⟨D,hD,hgap⟩ := choose_gap ha
  obtain ⟨C,η,hC,hη,hb⟩ := eventual_branch D hD
  refine ⟨(1/(D:ℝ))/24,C,η/2,by positivity,hC,by positivity,?_⟩
  filter_upwards [first_scale hα ha hD hgap,hb] with n hn hb
  intro a _ hc hco
  obtain ⟨_,hQ,hcat,hsize⟩ := hn a hco
  dsimp only
  intro s t hs ht b
  exact (hb a hc hco _ hQ hcat s t hs ht b).trans (mul_le_mul_of_nonneg_left
    (change_decay (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos a) (by positivity))) (by positivity) hη hsize) hC.le)

/-- The cofactor is eventually below every fixed positive power of the seven-power part. -/
def SubpowerCofactor (a : ℕ → ℕ) : Prop :=
  ∀ ρ : ℝ, 0<ρ → ∀ᶠ n : ℕ in atTop, (a n:ℝ)≤((7:ℝ)^n)^ρ

theorem eventual_branch_sequence (α : ℝ) (hα : 0≤α) (ha : α<1/2) (a : ℕ → ℕ)
    (hc : ∀ n, 0<a n ∧ (a n).Coprime 7) (hsub : SubpowerCofactor a) :
    ∃ C η : ℝ, 0<C ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop,
      letI : NeZero (a n) := ⟨(hc n).1.ne'⟩
      let q := a n*7^n
      let Q := cutoff α q
      ∀ s t : Finset (List ℕ), s⊆admissibleWords Q → t⊆admissibleWords Q → ∀ b : Bool,
      |branchProbability q Q s t b-mass Q s*halfMass Q t|≤C*(q:ℝ)^(-η) := by
  obtain ⟨ρ,C,η,hρ,hC,hη,h⟩ := eventual_branch_power α hα ha
  refine ⟨C,η,hC,hη,?_⟩
  filter_upwards [h,hsub ρ hρ] with n hn hco
  letI : NeZero (a n) := ⟨(hc n).1.ne'⟩
  exact hn (a n) (hc n).2 hco

theorem eventual_ends_sequence (α : ℝ) (hα : 0≤α) (ha : α<1/2) (a : ℕ → ℕ)
    (hc : ∀ n, 0<a n ∧ (a n).Coprime 7) (hsub : SubpowerCofactor a) :
    ∃ C η : ℝ, 0<C ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop,
      letI : NeZero (a n) := ⟨(hc n).1.ne'⟩
      let q := a n*7^n
      let Q := cutoff α q
      ∀ s t : Finset (List ℕ), s⊆admissibleWords Q → t⊆admissibleWords Q →
      |endsProbability q Q s t - volume.real (⋃ w∈s, realStoppedCell Q w)*
        (2*volume.real ((⋃ w∈t, realStoppedCell Q w) ∩ Set.Iic (1/2:ℝ)))| ≤ C*(q:ℝ)^(-η) := by
  obtain ⟨ρ,C,η,hρ,hC,hη,h⟩ := eventual_ends_power α hα ha
  refine ⟨C,η,hC,hη,?_⟩
  filter_upwards [h,hsub ρ hρ] with n hn hco
  letI : NeZero (a n) := ⟨(hc n).1.ne'⟩
  exact hn (a n) (hc n).2 hco

end
end Dedekind.MixedWalk
