import Dedekind.WeightedBSGReduction
import Mathlib.Combinatorics.Additive.ApproximateSubgroup

/-! # Popular products and the weighted approximate-subgroup conclusion -/

open scoped Classical Pointwise

namespace Dedekind.WeightedBSG

variable {G : Type*} [Group G]

noncomputable def multiplicity (A B : Finset G) (z : G) : ℕ :=
  ((A ×ˢ B).filter (fun t => t.1*t.2 = z)).card

noncomputable def restrictedPairs (A B P : Finset G) : Finset (G × G) :=
  (A ×ˢ B).filter (fun t => t.1*t.2 ∈ P)

theorem sum_multiplicity (A B P : Finset G) :
    ∑ z ∈ P, multiplicity A B z = (restrictedPairs A B P).card :=
  Finset.sum_card_fiberwise_eq_card_filter _ _ _

theorem multiplicity_le_left (A B : Finset G) (z : G) :
    multiplicity A B z ≤ A.card := by
  rw [multiplicity, pairs_card]
  exact Finset.card_filter_le _ _

variable [Fintype G]

/-- Popular products of a high-energy set support a dense bipartite graph.
The two factors are in the specified order. -/
theorem popular_products (A : Finset G) (hA : A.Nonempty) (K : ℝ) (hK : 0 < K)
    (hE : (A.card : ℝ)^3 ≤ K*(A.mulEnergy A : ℝ)) :
    ∃ P : Finset G, (P.card : ℝ) ≤ 2*K*A.card ∧
      (A.card : ℝ)^2 ≤ 2*K*(restrictedPairs A A P).card := by
  classical
  let n : ℝ := A.card
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hA.card_pos
  let r (z : G) : ℝ := multiplicity A A z
  have hr (z) : 0 ≤ r z := by dsimp [r]; positivity
  have hrn (z) : r z ≤ n := by dsimp [r,n]; exact_mod_cast multiplicity_le_left A A z
  let P := Finset.univ.filter (fun z => n ≤ 2*K*r z)
  have hP (z) : z ∈ P ↔ n ≤ 2*K*r z := by simp [P]
  have hsum (Q : Finset G) : ∑ z ∈ Q, r z = ((restrictedPairs A A Q).card : ℝ) := by
    dsimp [r]; exact_mod_cast sum_multiplicity A A Q
  have hall : ∑ z, r z = n^2 := by
    rw [hsum]
    simp [restrictedPairs, n, pow_two]
  have heq : ∑ z, (r z)^2 = (A.mulEnergy A : ℝ) := by
    dsimp [r, multiplicity]
    exact_mod_cast (Finset.mulEnergy_eq_sum_sq A A).symm
  have hsize : n * P.card ≤ 2*K*n^2 := by
    calc
      _ = ∑ z ∈ P, n := by simp [mul_comm]
      _ ≤ ∑ z ∈ P, 2*K*r z := Finset.sum_le_sum fun z hz => (hP z).mp hz
      _ ≤ ∑ z, 2*K*r z := Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (by positivity) (hr z)
      _ = _ := by rw [← Finset.mul_sum, hall]
  have hpoint (z) : 2*K*(r z)^2 ≤ n*r z + (if z ∈ P then (2*K*n)*r z else 0) := by
    by_cases hz : z ∈ P
    · rw [if_pos hz]
      have hbound := mul_le_mul_of_nonneg_left (hrn z) (mul_nonneg (show 0 ≤ 2*K by positivity) (hr z))
      nlinarith only [hbound, mul_nonneg hn.le (hr z)]
    · rw [if_neg hz, add_zero]
      have hbound := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge ((hP z).not.mp hz))) (hr z)
      nlinarith only [hbound]
  have hsignal := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpoint z)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, heq, hall, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at hsignal
  rw [hsum] at hsignal
  refine ⟨P, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hn).mp
    change n*P.card ≤ n*(2*K*n)
    nlinarith only [hsize]
  · apply (mul_le_mul_iff_right₀ hn).mp
    change n*(n^2) ≤ n*(2*K*(restrictedPairs A A P).card)
    change n^3 ≤ _ at hE
    nlinarith only [hsignal, hE]

noncomputable def rightTranslate (S : Finset G) (g : G) : Finset G :=
  S.map (Equiv.mulRight g).toEmbedding

omit [Fintype G] in
theorem small_tripling_coset (S : Finset G) (g : G) (T : ℝ) (hOne : 1 ∈ S)
    (hSym : S⁻¹ = S) (hTrip : ((S^3).card : ℝ) ≤ T*S.card) :
    IsApproximateSubgroup (T^3) ((S^2 : Finset G) : Set G) ∧
    ((S^2).card : ℝ) ≤ T*S.card ∧ rightTranslate S g ⊆ rightTranslate (S^2) g := by
  classical
  have hs : S ⊆ S^2 := by simpa using Finset.pow_subset_pow_right hOne (show 1 ≤ 2 by decide)
  exact ⟨by simpa using IsApproximateSubgroup.of_small_tripling hOne hSym hTrip,
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.pow_subset_pow_right hOne (show 2 ≤ 3 by decide)))).trans hTrip,
    Finset.map_subset_map.mpr hs⟩

/-- Squaring a symmetric small-tripling set produces a genuine approximate
subgroup. The overlap with the retained block gives counting-probability
mass on a coset of this same approximate subgroup. -/
theorem weighted_coset_of_small_tripling (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (A S : Finset G) (g : G) (K C T : ℝ) (hK : 0 < K) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hAtoms : ∀ x ∈ A, (l2 μ / (8*K))^2 ≤ μ x)
    (hLower : 1 ≤ 16*K^2*(A.card*(l2 μ)^2))
    (hUpper : A.card*(l2 μ)^2 ≤ 64*K^2)
    (hOne : 1 ∈ S) (hSym : S⁻¹ = S) (hTrip : ((S^3).card : ℝ) ≤ T*S.card)
    (hSize : (S.card : ℝ) ≤ C*A.card)
    (hOverlap : (A.card : ℝ) ≤ C*(A ∩ rightTranslate S g).card) :
    ∃ H : Finset G, IsApproximateSubgroup (T^3) (H : Set G) ∧
      H.card*(l2 μ)^2 ≤ 64*K^2*C*T ∧
      1 ≤ 1024*K^4*C * ∑ x ∈ rightTranslate H g, μ x := by
  classical
  obtain ⟨hApprox, hSquare, hTrans⟩ := small_tripling_coset S g T hOne hSym hTrip
  refine ⟨S^2, hApprox, ?_, ?_⟩
  · have hSizes := hSquare.trans (mul_le_mul_of_nonneg_left hSize hT)
    nlinarith only [mul_le_mul_of_nonneg_right hSizes (sq_nonneg (l2 μ)),
      mul_le_mul_of_nonneg_left hUpper (mul_nonneg hT hC)]
  · let O := A ∩ rightTranslate S g
    have hos : O ⊆ rightTranslate (S^2) g := Finset.inter_subset_right.trans hTrans
    have hmass : (O.card : ℝ)*(l2 μ/(8*K))^2 ≤ ∑ x ∈ rightTranslate (S^2) g, μ x := by
      calc
        _ = ∑ _x ∈ O, (l2 μ/(8*K))^2 := by simp
        _ ≤ ∑ x ∈ O, μ x := Finset.sum_le_sum fun x hx => hAtoms x (Finset.mem_inter.mp hx).1
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hos (fun x _ _ => hμ x)
    have hmul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 1024*K^4*C by positivity)
    have hrewrite : 1024*K^4*C*((O.card : ℝ)*(l2 μ/(8*K))^2) =
        (16*K^2*(l2 μ)^2) * (C*O.card) := by field_simp; ring
    rw [hrewrite] at hmul
    exact (by nlinarith only [hLower,
      mul_le_mul_of_nonneg_left hOverlap (show 0 ≤ 16*K^2*(l2 μ)^2 by positivity)] :
        1 ≤ (16*K^2*(l2 μ)^2)*(C*O.card)).trans hmul

end Dedekind.WeightedBSG
