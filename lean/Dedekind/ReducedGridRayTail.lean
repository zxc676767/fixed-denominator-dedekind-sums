import Dedekind.ReducedGridRayOmission

/-! # One uniform bound for the entire omitted tail -/

open Finset
open scoped BigOperators

namespace Dedekind
open Continuant

/-- A reduced numerator with some digit at least T missed by both endpoint cutoffs. -/
noncomputable def omittedTail (q Q T : ℕ) : Finset ℕ := by
  classical
  exact (units q).filter (fun a => ∃ (b : ℕ) (xs ys : List ℕ),
    digits a q = xs++b::ys ∧ T ≤ b ∧ Q < K (xs++[b]) ∧ Q < K (b::ys))

/-- The left cutoff and the size threshold give simultaneous height bounds on every ray. -/
noncomputable def rayCap (Q T u : ℕ) : ℝ := min (1/((T : ℝ)*u)) (2/(Q : ℝ))

theorem omittedTail_card_le {q Q T : ℕ} (hq : 2 ≤ q) (hQ : 0 < Q) (hT : 2 ≤ T) :
    (omittedTail q Q T).card ≤ 2*∑ u ∈ Ioc 0 (q/Q), (rayInterval q u 0 (rayCap Q T u)).card := by
  classical
  let R (u : ℕ) := rayInterval q u 0 (rayCap Q T u)
  let cover (u : ℕ) := R u ∪ (R u).image (fun a => q-a)
  have hqp : 0 < q := by omega
  have hsub : omittedTail q Q T ⊆ (Ioc 0 (q/Q)).biUnion cover := by
    intro a ha
    obtain ⟨hau, b, xs, ys, he, hTb, hleft, hright⟩ := Finset.mem_filter.mp ha
    obtain ⟨har, hac⟩ := Finset.mem_filter.mp hau
    have halt := Finset.mem_range.mp har
    have hapos : 0 < a := by
      by_contra! h
      have hz : a=0 := by omega
      simp [hz] at hac
      omega
    have hb : 0 < b := by omega
    obtain ⟨hu, hw, _, hup, hsize, hsign⟩ :=
      omittedDigit_ray hapos halt hac xs ys he (B := b) le_rfl (by omega) hleft hright
    have hwq : K ys < q := by
      have hp : 2 ≤ b*K xs := by simpa using Nat.mul_le_mul (hT.trans hTb) hu
      have := (Nat.mul_le_mul_right (K ys) hp).trans hsize
      omega
    have hdig := (digits_canonical hapos halt).1
    rw [he] at hdig
    have hbu : Q ≤ 2*(b*K xs) := calc
      _ ≤ K (xs++[b]) := hleft.le
      _ ≤ (b+1)*K xs := K_append_digit_le xs b (fun k hk => hdig k (by simp [hk]))
      _ ≤ (2*b)*K xs := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    have hcap : (K ys : ℝ)/q ≤ rayCap Q T (K xs) := by
      apply le_min
      · apply (div_le_div_iff₀ (Nat.cast_pos.mpr hqp)
          (mul_pos (by exact_mod_cast (show 0 < T by omega)) (Nat.cast_pos.mpr hu))).mpr
        rw [one_mul, mul_comm (K ys : ℝ)]
        exact_mod_cast (Nat.mul_le_mul_right (K ys) (Nat.mul_le_mul_right (K xs) hTb)).trans hsize
      · apply (div_le_div_iff₀ (Nat.cast_pos.mpr hqp) (Nat.cast_pos.mpr hQ)).mpr
        have hn : K ys*Q ≤ 2*q := calc
          _ ≤ K ys*(2*(b*K xs)) := Nat.mul_le_mul_left _ hbu
          _ = 2*(b*K xs*K ys) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hsize
        exact_mod_cast hn
    apply Finset.mem_biUnion.mpr
    exact ⟨K xs, mem_Ioc.mpr ⟨hu, (Nat.le_div_iff_mul_le hQ).mpr hup.le⟩,
      signed_ray_mem_cover hqp hau hapos hw hwq hcap hsign⟩
  calc
    _ ≤ ((Ioc 0 (q/Q)).biUnion cover).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ Ioc 0 (q/Q), (cover u).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ Ioc 0 (q/Q), 2*(R u).card := by
      refine Finset.sum_le_sum fun u _ => ?_
      exact (Finset.card_union_le _ _).trans (by
        have := Finset.card_image_le (s := R u) (f := fun a => q-a); omega)
    _ = _ := (Finset.mul_sum ..).symm

/-- Only a single cumulative discrepancy error is needed for all large digits. -/
theorem omittedTail_mass_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q Q T : ℕ) (_ : 2 ≤ q) (_ : 0 < Q) (_ : 2 ≤ T),
      ((omittedTail q Q T).card : ℝ)/(units q).card ≤
        2*(∑ u ∈ Ioc 0 (q/Q), rayCap Q T u) + C*((q/Q : ℕ) : ℝ)*(q : ℝ)^(δ-1) := by
  obtain ⟨C, hC, he⟩ := rayInterval_sum_error_subpower hδ
  refine ⟨2*C, by positivity, ?_⟩
  intro q Q T hq hQ hT
  let U := q/Q
  let m (u : ℕ) : ℝ := ((rayInterval q u 0 (rayCap Q T u)).card : ℝ)/(units q).card
  have hqp : 0 < q := by omega
  have hpos : 0 < ((units q).card : ℝ) := by
    rw [units_card_eq_totient]; exact Nat.cast_pos.mpr (Nat.totient_pos.mpr hqp)
  have hI (u : ℕ) (hu : u ∈ Ioc 0 U) :
      0 ≤ (0 : ℝ) ∧ 0 ≤ rayCap Q T u ∧ rayCap Q T u ≤ 1 := by
    have hu1 : 1 ≤ u := (mem_Ioc.mp hu).1
    have htu : 1 ≤ T*u := by simpa using Nat.mul_le_mul (show 1 ≤ T by omega) hu1
    have hreal : (1 : ℝ) ≤ (T : ℝ)*u := by exact_mod_cast htu
    exact ⟨le_rfl, le_min (by positivity) (by positivity),
      (min_le_left _ _).trans ((div_le_one (by linarith)).mpr hreal)⟩
  have herr : ∑ u ∈ Ioc 0 U, |m u-rayCap Q T u| ≤ C*(U : ℝ)*(q : ℝ)^(δ-1) := by
    simpa only [sub_zero, m] using he q U hqp (fun _ => 0) (rayCap Q T) hI
  have hm : (∑ u ∈ Ioc 0 U, m u) ≤ (∑ u ∈ Ioc 0 U, rayCap Q T u)+
      C*(U : ℝ)*(q : ℝ)^(δ-1) := by
    have hp := (Finset.sum_le_sum (s := Ioc 0 U)
      (fun u _ => le_abs_self (m u-rayCap Q T u))).trans herr
    rw [Finset.sum_sub_distrib] at hp
    linarith
  have hc := Nat.cast_le (α := ℝ).mpr (omittedTail_card_le hq hQ hT)
  push_cast at hc
  calc
    _ ≤ (2*∑ u ∈ Ioc 0 U, ((rayInterval q u 0 (rayCap Q T u)).card : ℝ))/(units q).card :=
      div_le_div_of_nonneg_right hc hpos.le
    _ = 2*∑ u ∈ Ioc 0 U, m u := by simp only [m, ← Finset.sum_div]; ring
    _ ≤ _ := by dsimp [U] at hm; linarith

end Dedekind
