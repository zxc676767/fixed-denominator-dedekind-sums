import Dedekind.ReducedGridRayBounds
import Dedekind.ReducedGridRayGeometry

/-! # Counting the sample with an omitted digit in a dyadic block -/

open Finset
open scoped BigOperators

namespace Dedekind
open Continuant

/-- At least one digit in [B,2B) belongs to neither completed endpoint word. -/
noncomputable def omittedBlock (q Q B : ℕ) : Finset ℕ := by
  classical
  exact (units q).filter (fun a => ∃ (b : ℕ) (xs ys : List ℕ),
    digits a q = xs++b::ys ∧ B ≤ b ∧ b < 2*B ∧ Q < K (xs++[b]) ∧ Q < K (b::ys))

private theorem ray_mem_of_cap {a q u w : ℕ} (hq : 0 < q) (ha : a ∈ units q)
    (hw : 0 < w) (hwq : w < q) {cap : ℝ} (hcap : (w : ℝ)/q ≤ cap)
    (hc : a*u ≡ w [MOD q]) : a ∈ rayInterval q u 0 cap := by
  apply mem_filter.mpr
  refine ⟨ha, ?_⟩
  have he : a*u % q = w := (show a*u%q=w%q from hc).trans (Nat.mod_eq_of_lt hwq)
  rw [he]
  exact ⟨div_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hq), hcap⟩

theorem signed_ray_mem_cover {a q u w : ℕ} (hq : 0 < q) (ha : a ∈ units q)
    (hapos : 0 < a) (hw : 0 < w) (hwq : w < q) {cap : ℝ} (hcap : (w : ℝ)/q ≤ cap)
    (hsign : (a*u ≡ w [MOD q]) ∨ (a*u+w ≡ 0 [MOD q])) :
    a ∈ rayInterval q u 0 cap ∪ (rayInterval q u 0 cap).image (fun x => q-x) := by
  obtain ⟨har, hac⟩ := Finset.mem_filter.mp ha
  have halt := Finset.mem_range.mp har
  rcases hsign with hs | hs
  · exact mem_union_left _ (ray_mem_of_cap hq ha hw hwq hcap hs)
  · apply mem_union_right
    have href : q-a ∈ units q := mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.coprime_self_sub_left halt.le).mpr hac⟩
    have hc : (q-a)*u ≡ w [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hz
      rw [Nat.cast_mul, Nat.cast_sub halt.le, ZMod.natCast_self, zero_sub, neg_mul]
      linear_combination -hz
    exact mem_image.mpr ⟨q-a, ray_mem_of_cap hq href hw hwq hcap hc, by omega⟩

/-- The count of the actual omitted-digit event is bounded by two copies of
a union of positive short rays, with no independent-sampling assumption. -/
theorem omittedBlock_card_le {q Q B : ℕ} (hq : 2 ≤ q) (hQ : 0 < Q) (hB : 2 ≤ B) :
    (omittedBlock q Q B).card ≤ 2*∑ u ∈ Ioc (Q/(2*B+1)) (q/Q),
      (rayInterval q u 0 (1/((B : ℝ)*u))).card := by
  classical
  let R (u : ℕ) := rayInterval q u 0 (1/((B : ℝ)*u))
  let window := Ioc (Q/(2*B+1)) (q/Q)
  let cover (u : ℕ) := R u ∪ (R u).image (fun a => q-a)
  have hqp : 0 < q := by omega
  have hBp : 0 < B := by omega
  have hsub : omittedBlock q Q B ⊆ window.biUnion cover := by
    intro a ha
    obtain ⟨hau, b, xs, ys, he, hBb, hb, hleft, hright⟩ := Finset.mem_filter.mp ha
    obtain ⟨har, hac⟩ := Finset.mem_filter.mp hau
    have halt := Finset.mem_range.mp har
    have hapos : 0 < a := by
      by_contra! h
      have hz : a=0 := by omega
      simp [hz] at hac
      omega
    obtain ⟨hu, hw, hlow, hup, hsize, hsign⟩ :=
      omittedDigit_ray hapos halt hac xs ys he hBb hb hleft hright
    have hwq : K ys < q := by
      have hp : 2 ≤ B*K xs := by simpa using Nat.mul_le_mul hB hu
      have := (Nat.mul_le_mul_right (K ys) hp).trans hsize
      omega
    have hwin : K xs ∈ window := Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hlow),
       (Nat.le_div_iff_mul_le hQ).mpr hup.le⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨K xs, hwin, ?_⟩
    apply signed_ray_mem_cover hqp hau hapos hw hwq _ hsign
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hqp) (mul_pos (Nat.cast_pos.mpr hBp)
      (Nat.cast_pos.mpr hu))).mpr
    rw [one_mul, mul_comm (K ys : ℝ)]
    exact_mod_cast hsize
  calc
    _ ≤ (window.biUnion cover).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ window, (cover u).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ window, 2*(R u).card := by
      refine Finset.sum_le_sum fun u _ => ?_
      exact (Finset.card_union_le _ _).trans (by
        have := Finset.card_image_le (s := R u) (f := fun a => q-a); omega)
    _ = _ := (Finset.mul_sum ..).symm

/-- One dyadic block contributes its harmonic main term and a uniform
U q^(-1+δ) error, with U=floor(q/Q). -/
theorem omittedBlock_mass_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q Q B : ℕ) (_ : 2 ≤ q) (_ : 0 < Q) (_ : 2 ≤ B),
      ((omittedBlock q Q B).card : ℝ)/(units q).card ≤
      2*(∑ u ∈ Ioc (Q/(2*B+1)) (q/Q), 1/((B : ℝ)*u)) +
        C*((q/Q : ℕ) : ℝ)*(q : ℝ)^(δ-1) := by
  obtain ⟨C, hC, he⟩ := rayInterval_sum_error_subpower hδ
  refine ⟨2*C, by positivity, ?_⟩
  intro q Q B hq hQ hB
  let U := q/Q
  let window := Ioc (Q/(2*B+1)) U
  let θ (u : ℕ) : ℝ := 1/((B : ℝ)*u)
  let m (u : ℕ) : ℝ := ((rayInterval q u 0 (θ u)).card : ℝ)/(units q).card
  have hqp : 0 < q := by omega
  have hpos : 0 < ((units q).card : ℝ) := by
    rw [units_card_eq_totient]; exact Nat.cast_pos.mpr (Nat.totient_pos.mpr hqp)
  have hwin : window ⊆ Ioc 0 U := fun _ hu =>
    mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hu).1, (mem_Ioc.mp hu).2⟩
  have hI (u : ℕ) (hu : u ∈ Ioc 0 U) : 0 ≤ (0 : ℝ) ∧ 0 ≤ θ u ∧ θ u ≤ 1 := by
    have hu1 : 1 ≤ u := (mem_Ioc.mp hu).1
    have hb1 : 1 ≤ B := by omega
    have hbu : 1 ≤ B*u := by simpa using Nat.mul_le_mul hb1 hu1
    have hreal : (1 : ℝ) ≤ (B : ℝ)*u := by exact_mod_cast hbu
    exact ⟨le_rfl, by dsimp [θ]; positivity, (div_le_one (by linarith)).mpr hreal⟩
  have herr : ∑ u ∈ window, |m u - θ u| ≤ C*(U : ℝ)*(q : ℝ)^(δ-1) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hwin (fun _ _ _ => abs_nonneg _)).trans
    simpa only [sub_zero, m] using he q U hqp (fun _ => 0) θ hI
  have hm : (∑ u ∈ window, m u) ≤ (∑ u ∈ window, θ u) + C*(U : ℝ)*(q : ℝ)^(δ-1) := by
    have h := (Finset.sum_le_sum (s := window) (fun u _ => le_abs_self (m u-θ u))).trans herr
    rw [Finset.sum_sub_distrib] at h
    linarith
  have hc := Nat.cast_le (α := ℝ).mpr (omittedBlock_card_le hq hQ hB)
  push_cast at hc
  calc
    _ ≤ (2*∑ u ∈ window, ((rayInterval q u 0 (θ u)).card : ℝ))/(units q).card :=
      div_le_div_of_nonneg_right hc hpos.le
    _ = 2*∑ u ∈ window, m u := by simp only [m, ← Finset.sum_div]; ring
    _ ≤ _ := by dsimp [window, θ, U] at hm; linarith

end Dedekind
