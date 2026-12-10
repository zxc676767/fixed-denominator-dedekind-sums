import Dedekind.CoarseWalk
import Dedekind.ConductorGroup

/-! # The four-parameter walk as the autocorrelation of two short translations -/

open scoped Classical

namespace Dedekind.SpectralShortWalk

open Nonsplit (SL upperElement)
open CoarseWalk (empirical shortWalk Triple)
open WeightedBSG (conv)
open Finset

noncomputable section

variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

def reflect (f : G → ℝ) (g : G) : ℝ := f g⁻¹

omit [Group G] [Fintype G] in
theorem empirical_reindex (e : J ≃ I) (f : I → G) :
    empirical (fun j => f (e j)) = empirical f := by
  funext g
  unfold empirical
  rw [Fintype.card_congr e]
  congr 2
  apply Finset.card_equiv e
  intro j
  simp

omit [Fintype G] in
theorem empirical_inv (f : I → G) :
    empirical (fun i => (f i)⁻¹) = reflect (empirical f) := by
  funext g
  simp [empirical, reflect, inv_eq_iff_eq_inv]

theorem empirical_product (f : I → G) (h : J → G) :
    empirical (fun t : I × J => f t.1 * h t.2) = conv (empirical f) (empirical h) := by
  have ht (v : G → ℝ) :
      (∑ z, empirical (fun t : I × J => f t.1 * h t.2) z * v z) =
      ∑ z, conv (empirical f) (empirical h) z * v z := by
    rw [CoarseWalk.empirical_test, ProjectedWalk.conv_test, CoarseWalk.empirical_test]
    simp_rw [CoarseWalk.empirical_test]
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
    ring
  funext g
  simpa using ht (fun z => if z = g then 1 else 0)

/-- For the sample `(i,j)`, the matrix is `U(j) W U(i)`, with both parameters
represented by their least nonnegative residues modulo the sample length. -/
def doubleTranslation (H M : ℕ) (u : ZMod H × ZMod H) : SL M :=
  upperElement M (u.2.val : ZMod M) * Conductor.weyl M * upperElement M (u.1.val : ZMod M)

def sigma (H M : ℕ) [NeZero H] [NeZero M] : SL M → ℝ :=
  empirical (doubleTranslation H M)

theorem sigma_probability (H M : ℕ) [NeZero H] [NeZero M] :
    (∀ g, 0 ≤ sigma H M g) ∧ ∑ g, sigma H M g = 1 :=
  ⟨fun _ => by unfold sigma empirical; positivity, CoarseWalk.empirical_total _⟩

private def samplePairs (H : ℕ) :
    Triple H × ZMod H ≃ (ZMod H × ZMod H) × (ZMod H × ZMod H) where
  toFun s := ((s.1.1, s.2), (s.1.2.2, s.1.2.1))
  invFun t := ((t.1.1, t.2.2, t.2.1), t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem doubleTranslation_matrix (H M : ℕ) (t : ZMod H × ZMod H) :
    (doubleTranslation H M t).1 =
      !![(t.2.val : ZMod M), (t.2.val : ZMod M) * (t.1.val : ZMod M) - 1;
         1, (t.1.val : ZMod M)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubleTranslation, upperElement, Nonsplit.upper, Conductor.weyl, Matrix.mul_apply,
      Fin.sum_univ_two]
  ring

theorem shortWalk_sample (H M : ℕ) (s : Triple H × ZMod H) :
    shortWalk H M s =
      (doubleTranslation H M (s.1.1, s.2))⁻¹ *
        doubleTranslation H M (s.1.2.2, s.1.2.1) := by
  apply (eq_inv_mul_iff_mul_eq).mpr
  apply Subtype.ext
  change (doubleTranslation H M _).1 * CoarseLayer.shearProduct (_,_,_) =
    (doubleTranslation H M _).1
  rw [doubleTranslation_matrix, doubleTranslation_matrix, CoarseLayer.shearProduct_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The four coordinates in the flattening theorem are exactly two independent
samples of the double translation. -/
theorem shortWalk_law (H M : ℕ) [NeZero H] [NeZero M] :
    empirical (shortWalk H M) = conv (reflect (sigma H M)) (sigma H M) := by
  let f := doubleTranslation H M
  let prod := fun t : (ZMod H × ZMod H) × (ZMod H × ZMod H) => (f t.1)⁻¹ * f t.2
  have he : shortWalk H M = fun s => prod (samplePairs H s) := funext (shortWalk_sample H M)
  rw [he, empirical_reindex]
  change empirical (fun t : (ZMod H × ZMod H) × (ZMod H × ZMod H) => (f t.1)⁻¹ * f t.2) = _
  rw [empirical_product (fun t => (f t)⁻¹) f, empirical_inv]
  rfl

end
end Dedekind.SpectralShortWalk
