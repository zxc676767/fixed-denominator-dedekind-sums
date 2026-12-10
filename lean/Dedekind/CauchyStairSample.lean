import Dedekind.CauchyStairExponent
import Dedekind.SevenEntireMaximum

/-! # Approximation of the actual alternating sample by finite Poisson bins -/

open Finset Filter Real
open scoped BigOperators Topology Classical

namespace Dedekind.CauchyStair
open FixedDenominator PricingMedian
noncomputable section

def raw (q a : ℕ) : ℝ := (alternating (digits a q):ℝ)/log q
def stepped (q j a : ℕ) : ℝ := alt (fun b => approx j ((b:ℝ)/log q)) (digits a q)

theorem cf_sub_le (q : ℕ) (X Y : ℕ→ℝ) (t : ℝ) :
    ‖cf q X t - cf q Y t‖ ≤ average q (fun a => ‖phase t (X a)-phase t (Y a)‖) := by
  rw [cf,cf,←sub_div,←sum_sub_distrib,norm_div]
  simp only [Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg _)

private theorem indicator_mean (q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    average q (fun a => if P a then (1:ℝ) else 0) = sampleMass (units q) P := by
  unfold average sampleMass
  rw [Finset.sum_boole]
  apply congrArg (fun S : Finset ℕ => (S.card:ℝ)/(units q).card)
  ext a; simp

private theorem tail_max (q : ℕ) (hq : 2≤q) (u : ℝ) :
    sampleMass (units q) (fun a => u<(digitMax (digits a q):ℝ)/log q) =
      1-SevenEntire.empiricalCDF q u := by
  let X := fun a => (digitMax (digits a q):ℝ)/log q
  have h : average q (fun a => (if u<X a then (1:ℝ) else 0)+(if X a≤u then 1 else 0))=1 := by
    have he (a : ℕ) : (if u<X a then (1:ℝ) else 0)+(if X a≤u then 1 else 0)=1 := by
      rcases lt_or_ge u (X a) with h|h
      · simp [h,h.not_ge]
      · simp [h,h.not_gt]
    simp_rw [he]
    exact average_const hq 1
  rw [average_add,indicator_mean,indicator_mean] at h
  have hCDF : sampleMass (units q) (fun a => X a≤u) = SevenEntire.empiricalCDF q u := by
    unfold sampleMass SevenEntire.empiricalCDF
    rw [units_card_eq_totient]
  rw [hCDF] at h
  exact eq_sub_of_add_eq h

/-- The characteristic functions differ only through the genuinely truncated
small digits, the maximum tail, and the mesh times the number of large digits. -/
theorem sample_error (q j : ℕ) (hq : 2≤q) (t : ℝ) {u : ℝ} (hu : 0≤u) :
    ‖cf q (raw q) t-cf q (stepped q j) t‖ ≤
      |t| * (u+mesh j*average q (fun a => (exceed q a (low j):ℝ))) +
      2*GaussAlternating.smallJumpProbability q (low j) u + 2*(1-SevenEntire.empiricalCDF q (high j)) := by
  let L := log (q:ℝ)
  have hL : 0<L := log_pos (by exact_mod_cast hq)
  let B := ⌊low j*L⌋₊
  let P := fun a => u < |GaussAlternating.signed B (digits a q)/L|
  let H := fun a => high j<(digitMax (digits a q):ℝ)/L
  let V := fun a => (exceed q a (low j):ℝ)
  let iP := fun a => if P a then (1:ℝ) else 0
  let iH := fun a => if H a then (1:ℝ) else 0
  have hpoint (a : ℕ) : ‖phase t (raw q a)-phase t (stepped q j a)‖ ≤
      |t| * (u+mesh j*V a) + 2*iP a + 2*iH a := by
    have hT : ‖phase t (raw q a)-phase t (stepped q j a)‖ ≤ 2 := by
      simpa [phase_norm,one_add_one_eq_two] using norm_sub_le (phase t (raw q a)) (phase t (stepped q j a))
    have hpos : 0 ≤ |t| * (u+mesh j*V a) :=
      mul_nonneg (abs_nonneg _) (add_nonneg hu (mul_nonneg (mesh_pos j).le (Nat.cast_nonneg _)))
    by_cases hp : P a
    · have hnn : 0 ≤ iH a := by dsimp [iH]; split <;> norm_num
      simp only [iP,if_pos hp]; linarith
    by_cases hh : H a
    · simp only [iP,if_neg hp,iH,if_pos hh]; linarith
    have hsm : |GaussAlternating.signed B (digits a q)/L| ≤ u := le_of_not_gt hp
    have hmx : (digitMax (digits a q):ℝ)/L ≤ high j := le_of_not_gt hh
    have hb (b : ℕ) (h : b∈digits a q) : (b:ℝ)/L ≤ edge (low j) (mesh j) (bins j) := by
      have hle := (SevenEntire.max_le_iff (digits a q) (digitMax (digits a q))).mp le_rfl b h
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hL.le).trans hmx
    have hw := word_error (low_pos j) (mesh_pos j) hL (bins j) (digits a q) hb
    let s := GaussAlternating.signed B (digits a q)/L
    change |raw q a-s-stepped q j a| ≤ mesh j*V a at hw
    have he : |raw q a-stepped q j a| ≤ u+mesh j*V a := by
      rw [show raw q a-stepped q j a=s+(raw q a-s-stepped q j a) by ring]
      exact (abs_add_le ..).trans (add_le_add hsm hw)
    simp only [iP,iH,if_neg hp,if_neg hh,mul_zero,add_zero]
    exact (phase_lip ..).trans (mul_le_mul_of_nonneg_left he (abs_nonneg _))
  refine (cf_sub_le ..).trans ((Dedekind.average_mono (fun a _ => hpoint a)).trans_eq ?_)
  simp only [average_add,average_mul,average_const hq]
  have hP : average q iP = GaussAlternating.smallJumpProbability q (low j) u :=
    indicator_mean q P
  have hH : average q iH = 1-SevenEntire.empiricalCDF q (high j) :=
    (indicator_mean q H).trans (tail_max q hq (high j))
  rw [hP,hH]

end
end Dedekind.CauchyStair
