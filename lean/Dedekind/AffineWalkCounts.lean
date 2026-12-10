import Dedekind.ProjectiveFibers
import Dedekind.SpectralShortWalkLaw
import Dedekind.InverseMixing

/-! # Affine matrix coefficients and independent shifts of the negative inverse graph -/

open scoped Classical

namespace Dedekind.AffineWalkCounts

open Nonsplit (SL)
open ProjectiveFibers (affine shiftedInversion affinePairEquiv)
open SpectralShortWalk (doubleTranslation)
open InverseMixing (graphCount translate intervalUnion)
open Finset

noncomputable section

variable {M : ℕ} [NeZero M]

/-- An affine-to-affine matrix coefficient, with the initial and terminal
weights ordered along the left action on projective points. -/
def affineTestSum {R : Type*} [Semiring R] (S : SL M) (f g : ZMod M → R) : R :=
  ∑ x : ZMod M, ∑ y : ZMod M, if S • affine x = affine y then f x * g y else 0

theorem shifted_sum {R : Type*} [Semiring R] (i j : ZMod M) (f g : ZMod M → R) :
    affineTestSum (shiftedInversion i j) f g =
      ∑ u : (ZMod M)ˣ, f ((u : ZMod M) - i) * g (j - ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) := by
  let P := fun p : ZMod M × ZMod M => shiftedInversion i j • affine p.1 = affine p.2
  let w := fun p : ZMod M × ZMod M => f p.1 * g p.2
  calc
    _ = ∑ p : ZMod M × ZMod M, if P p then w p else 0 := by
      simp [affineTestSum, P, w, Fintype.sum_prod_type]
    _ = ∑ p : {p // P p}, w p.val := by
      rw [← Finset.sum_filter]
      apply Finset.sum_subtype
      simp
    _ = _ := (Equiv.sum_comp (affinePairEquiv i j) (fun p => w p.val)).symm

theorem doubleTranslation_sum {H : ℕ} {R : Type*} [Semiring R]
    (t : ZMod H × ZMod H) (f g : ZMod M → R) :
    affineTestSum (doubleTranslation H M t) f g =
      ∑ u : (ZMod M)ˣ, f ((u : ZMod M) - (t.1.val : ZMod M)) *
        g ((t.2.val : ZMod M) - ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) :=
  shifted_sum (t.1.val : ZMod M) (t.2.val : ZMod M) f g

theorem constant_sum {R : Type*} [Semiring R] (i j : ZMod M) :
    affineTestSum (shiftedInversion i j) (fun _ => (1 : R)) (fun _ => 1) =
      (M.totient : R) := by
  rw [shifted_sum]
  simp [ZMod.card_units_eq_totient]

def mask {R : Type*} [Zero R] [One R] (A : Finset (ZMod M)) (x : ZMod M) : R :=
  if x ∈ A then 1 else 0

/-- The two independently shifted coordinate tests on the negative inverse graph. -/
def eventCount (A B : Finset (ZMod M)) (i j : ZMod M) : ℕ :=
  (Finset.univ.filter fun u : (ZMod M)ˣ =>
    (u : ZMod M) - i ∈ A ∧ j - ((u⁻¹ : (ZMod M)ˣ) : ZMod M) ∈ B).card

def negativeInverseCount (A B : Finset (ZMod M)) : ℕ :=
  graphCount (Finset.univ : Finset (ZMod M)ˣ) (fun u => u.val) (fun u => -(u⁻¹).val) A B

theorem shifted_sum_mask {R : Type*} [Semiring R] (A B : Finset (ZMod M)) (i j : ZMod M) :
    affineTestSum (shiftedInversion i j) (mask (R := R) A) (mask B) = (eventCount A B i j : R) := by
  rw [shifted_sum]
  simp only [eventCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases ha : (u : ZMod M)-i ∈ A <;>
      by_cases hb : j-((u⁻¹ : (ZMod M)ˣ) : ZMod M) ∈ B <;> simp [mask, ha, hb]

theorem eventCount_eq_graph (A B : Finset (ZMod M)) (i j : ZMod M) :
    eventCount A B i j = negativeInverseCount (translate A i) (translate B (-j)) := by
  unfold eventCount negativeInverseCount graphCount InverseMixing.events
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and, InverseMixing.mem_translate, sub_neg_eq_add]
  rw [show -((u⁻¹ : (ZMod M)ˣ) : ZMod M)+j = j-((u⁻¹ : (ZMod M)ˣ) : ZMod M) by abel]

omit [NeZero M] in
theorem card_sdiff_translate_neg (B : Finset (ZMod M)) (j : ZMod M) :
    (B \ translate B (-j)).card = (B \ translate B j).card := by
  have he : translate (B \ translate B (-j)) j = translate B j \ B := by
    ext x
    simp only [InverseMixing.mem_translate, mem_sdiff, sub_neg_eq_add, sub_add_cancel]
  calc
    _ = (translate (B \ translate B (-j)) j).card := (InverseMixing.card_translate _ _).symm
    _ = (translate B j \ B).card := congrArg Finset.card he
    _ = _ := Finset.card_sdiff_comm (InverseMixing.card_translate B j)

/-- Each shifted cyclic interval loses at most its shift length on its own
axis. This is a one-sided set-difference bound; no factor of two occurs. -/
theorem interval_count_error (A B : Finset (ZMod M × ℕ)) (i j : ℕ) :
    |(eventCount (intervalUnion A) (intervalUnion B) (i : ZMod M) (j : ZMod M) : ℝ) -
        negativeInverseCount (intervalUnion A) (intervalUnion B)| ≤
      A.card * (i : ℝ) + B.card * (j : ℝ) := by
  rw [abs_sub_comm, eventCount_eq_graph]
  let l := fun u : (ZMod M)ˣ => u.val
  let r := fun u : (ZMod M)ˣ => -(u⁻¹).val
  have hr : Function.Injective r := neg_injective.comp (Units.val_injective.comp inv_injective)
  have h := InverseMixing.graphCount_abs_sub_of_card_eq Finset.univ l r
    Units.val_injective.injOn hr.injOn
    (intervalUnion A) (translate (intervalUnion A) (i : ZMod M))
    (intervalUnion B) (translate (intervalUnion B) (-(j : ZMod M)))
    (InverseMixing.card_translate _ _).symm (InverseMixing.card_translate _ _).symm
  apply h.trans
  rw [card_sdiff_translate_neg]
  exact_mod_cast Nat.add_le_add (InverseMixing.card_sdiff_intervalUnion_translate A i)
    (InverseMixing.card_sdiff_intervalUnion_translate B j)

/-- The group matrix coefficient, weighted by the actual double-translation law. -/
def sigmaSum (H : ℕ) [NeZero H] (f g : ZMod M → ℝ) : ℝ :=
  ∑ S : SL M, SpectralShortWalk.sigma H M S * affineTestSum S f g

theorem sigma_sum (H : ℕ) [NeZero H] (f g : ZMod M → ℝ) :
    sigmaSum H f g =
      (∑ t : ZMod H × ZMod H, ∑ u : (ZMod M)ˣ,
        f ((u : ZMod M) - (t.1.val : ZMod M)) *
          g ((t.2.val : ZMod M) - ((u⁻¹ : (ZMod M)ˣ) : ZMod M))) / (H : ℝ)^2 := by
  rw [sigmaSum, SpectralShortWalk.sigma, CoarseWalk.empirical_test]
  simp only [doubleTranslation_sum, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two]

theorem sigma_sum_mask (H : ℕ) [NeZero H] (A B : Finset (ZMod M)) :
    sigmaSum H (mask A) (mask B) =
      (∑ t : ZMod H × ZMod H, (eventCount A B (t.1.val : ZMod M) (t.2.val : ZMod M) : ℝ)) /
        (H : ℝ)^2 := by
  rw [sigmaSum, SpectralShortWalk.sigma, CoarseWalk.empirical_test]
  have h (t : ZMod H × ZMod H) : affineTestSum (doubleTranslation H M t) (mask (R:=ℝ) A) (mask B) =
      (eventCount A B (t.1.val : ZMod M) (t.2.val : ZMod M) : ℝ) :=
    shifted_sum_mask A B (t.1.val : ZMod M) (t.2.val : ZMod M)
  simp only [h, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two]

theorem sigma_constant (H : ℕ) [NeZero H] :
    sigmaSum (M:=M) H (fun _ => 1) (fun _ => 1) = M.totient := by
  rw [sigma_sum]
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp [ZMod.card_units_eq_totient, ZMod.card, Fintype.card_prod, pow_two, hH]

private theorem sum_val (H : ℕ) [NeZero H] :
    (∑ i : ZMod H, (i.val : ℝ)) = (H : ℝ) * ((H-1 : ℕ) : ℝ)/2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  have h : (∑ i : ZMod H, i.val)*2 = H*(H-1) := by
    cases H with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      change (∑ i : Fin (n+1), i.val) * 2 = (n+1)*(n+1-1)
      simpa only [Fin.sum_univ_eq_sum_range (fun i : ℕ => i)] using
        (Finset.sum_range_id_mul_two (n+1))
  exact_mod_cast h

/-- Removing both independent uniform shifts costs their common mean length
times the total number of cyclic intervals. -/
theorem sigma_interval_error (H : ℕ) [NeZero H] (A B : Finset (ZMod M × ℕ)) :
    |sigmaSum H (mask (intervalUnion A)) (mask (intervalUnion B)) -
        negativeInverseCount (intervalUnion A) (intervalUnion B)| ≤
      ((A.card : ℝ) + B.card) * ((H-1 : ℕ) : ℝ) / 2 := by
  let C : ℝ := negativeInverseCount (intervalUnion A) (intervalUnion B)
  let E := fun t : ZMod H × ZMod H => (eventCount (intervalUnion A) (intervalUnion B)
    (t.1.val : ZMod M) (t.2.val : ZMod M) : ℝ)
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hsum : sigmaSum H (mask (intervalUnion A)) (mask (intervalUnion B)) - C =
      (∑ t : ZMod H × ZMod H, (E t - C)) / (H : ℝ)^2 := by
    rw [sigma_sum_mask, Finset.sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
    change (∑ t : ZMod H × ZMod H, E t) / (H : ℝ)^2 - C = _
    field_simp [hH]
  have hcost : |∑ t : ZMod H × ZMod H, (E t - C)| ≤
      ∑ t : ZMod H × ZMod H, (A.card * (t.1.val : ℝ) + B.card * (t.2.val : ℝ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => interval_count_error A B _ _)
  have hex :
      (∑ t : ZMod H × ZMod H, (A.card * (t.1.val : ℝ) + B.card * (t.2.val : ℝ))) =
      (H : ℝ)^2 * (((A.card : ℝ) + B.card) * ((H-1 : ℕ) : ℝ) / 2) := by
    rw [Finset.sum_add_distrib]
    simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      ← Finset.mul_sum, sum_val]
    ring
  change |sigmaSum H _ _ - C| ≤ _
  rw [hsum, abs_div, abs_of_nonneg (sq_nonneg (H : ℝ))]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hH)).mpr
  rw [mul_comm]
  exact hcost.trans_eq hex

end
end Dedekind.AffineWalkCounts
