import Mathlib

/-!
# Density on a genuine subgroup coset

For a finite group, a nonempty set has a coset on which its relative
density is at least its density in the group. Translating that particular
fiber by an actual point of the set gives distinct elements of the
subgroup in the left difference set. Normality is not required.
-/

open scoped Classical Pointwise

namespace Dedekind.DenseCoset

noncomputable section

variable {G : Type*} [Group G]

def cosetFiber (H : Subgroup G) (B : Finset G) (b : G) : Finset G :=
  B.filter (fun x => b⁻¹ * x ∈ H)

def translatedFiber (H : Subgroup G) (B : Finset G) (b : G) : Finset G :=
  (cosetFiber H B b).image (fun x => b⁻¹ * x)

def subgroupDifferences (H : Subgroup G) (B : Finset G) : Finset G :=
  (B⁻¹ * B).filter (fun x => x ∈ H)

theorem exists_dense_coset [Fintype G] (H : Subgroup G) (B : Finset G) (hB : B.Nonempty) :
    ∃ b ∈ B, B.card * Nat.card H ≤ (cosetFiber H B b).card * Nat.card G := by
  let f : G → G ⧸ H := QuotientGroup.mk
  let F (c : G ⧸ H) := B.filter (fun x => f x = c)
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (G ⧸ H))
    (fun z => (F z).card) Finset.univ_nonempty
  have hbound : B.card ≤ (F c).card * H.index := by
    calc
      _ = ∑ z : G ⧸ H, (F z).card :=
        Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (f a))
      _ ≤ ∑ _ : G ⧸ H, (F c).card := Finset.sum_le_sum hc
      _ = _ := by simp [H.index_eq_card, Nat.card_eq_fintype_card, Nat.mul_comm]
  have hFc : (F c).Nonempty := by
    by_contra! h
    have hz : (F c).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    rw [hz, zero_mul] at hbound
    exact (not_lt_of_ge hbound) (Finset.card_pos.mpr hB)
  obtain ⟨b, hb⟩ := hFc
  obtain ⟨hbB, hbc⟩ := Finset.mem_filter.mp hb
  refine ⟨b, hbB, ?_⟩
  have heq : F c = cosetFiber H B b := by
    ext x
    simp only [F, cosetFiber, Finset.mem_filter]
    rw [← hbc, eq_comm (a := f x), QuotientGroup.eq]
  calc
    B.card * Nat.card H ≤ ((F c).card * H.index) * Nat.card H :=
      Nat.mul_le_mul_right _ hbound
    _ = _ := by rw [mul_assoc, H.index_mul_card, heq]

theorem translatedFiber_card (H : Subgroup G) (B : Finset G) (b : G) :
    (translatedFiber H B b).card = (cosetFiber H B b).card :=
  Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)

theorem translatedFiber_subset (H : Subgroup G) (B : Finset G) {b : G} (hb : b ∈ B) :
    translatedFiber H B b ⊆ subgroupDifferences H B := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hyB, hyH⟩ := Finset.mem_filter.mp hy
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mul_mem_mul (by simpa using hb) hyB, hyH⟩

/-- The true intersection `(B⁻¹ B) ∩ H` has density in `H` at least
the original density. The intersection may be larger than the selected
translated fiber. -/
theorem subgroupDifferences_density [Fintype G] (H : Subgroup G) (B : Finset G) :
    (B.card : ℝ) / (Nat.card G : ℝ) ≤
      ((subgroupDifferences H B).card : ℝ) / (Nat.card H : ℝ) := by
  by_cases hB : B.Nonempty
  · obtain ⟨b, hb, hc⟩ := exists_dense_coset H B hB
    have hle := Finset.card_le_card (translatedFiber_subset H B hb)
    rw [translatedFiber_card] at hle
    have hn := hc.trans (Nat.mul_le_mul_right (Nat.card G) hle)
    have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast (Nat.card_pos : 0 < Nat.card G)
    have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast (Nat.card_pos : 0 < Nat.card H)
    exact (div_le_div_iff₀ hG hH).mpr (by exact_mod_cast hn)
  · have hb : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [hb, subgroupDifferences]

end

end Dedekind.DenseCoset
