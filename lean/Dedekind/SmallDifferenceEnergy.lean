import Mathlib

/-! # Popular right differences for a small left difference set -/

open Finset
open scoped Classical Pointwise BigOperators

namespace Dedekind.WeightedBSG

variable {G : Type*} [Group G] [Fintype G]

noncomputable def rightStarts (U : Finset G) (s : G) : Finset G :=
  U.filter fun u => u*s ∈ U

noncomputable def popularDifferences (U : Finset G) (t : ℝ) : Finset G :=
  univ.filter fun s => t ≤ ((rightStarts U s).card : ℝ)

omit [Fintype G] in
theorem rightStarts_inv (U : Finset G) (s : G) :
    (rightStarts U s⁻¹).card = (rightStarts U s).card := by
  apply Finset.card_bij' (fun x _ => x*s⁻¹) (fun y _ => y*s)
  · intro x hx
    obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hs, by simpa using hu⟩
  · intro y hy
    obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hs, by simpa using hu⟩
  · intro _ _; simp
  · intro _ _; simp

omit [Fintype G] in
private theorem rightStarts_card_fiber (U : Finset G) (s : G) :
    (rightStarts U s).card = ((U⁻¹ ×ˢ U).filter (fun z => z.1*z.2=s)).card := by
  apply Finset.card_bij' (fun x _ => (x⁻¹,x*s)) (fun z _ => z.1⁻¹)
  · intro x hx
    obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa using hu, hs⟩, by simp⟩
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    change x*y=s at he
    refine Finset.mem_filter.mpr ⟨by simpa using hx, ?_⟩
    simp [← he, hy]
  · intro _ _; simp
  · rintro ⟨x,y⟩ hz
    have he : x*y=s := (Finset.mem_filter.mp hz).2
    simp [← he]

omit [Fintype G] in
private theorem mulEnergy_inv_order (U : Finset G) :
    U.mulEnergy U⁻¹ = U⁻¹.mulEnergy U := by
  rw [Finset.mulEnergy_eq_card_filter, Finset.mulEnergy_eq_card_filter]
  apply Finset.card_bij'
    (fun z _ => ((z.2.1⁻¹,z.1.1),(z.2.2,z.1.2⁻¹)))
    (fun z _ => ((z.1.2,z.2.2⁻¹),(z.1.1⁻¹,z.2.1)))
  case hi =>
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩, he⟩ := h
    refine ⟨⟨⟨by simpa using hc, ha⟩, hd, by simpa using hb⟩, ?_⟩
    calc
      c⁻¹*a = c⁻¹*(a*b)*b⁻¹ := by group
      _ = _ := by rw [he]; group
  case hj =>
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩, he⟩ := h
    refine ⟨⟨⟨hb, by simpa using hd⟩, by simpa using ha, hc⟩, ?_⟩
    calc
      b*d⁻¹ = a⁻¹*(a*b)*d⁻¹ := by group
      _ = _ := by rw [he]; group
  all_goals rintro ⟨⟨_,_⟩,_,_⟩ _; simp

theorem sum_rightStarts (U : Finset G) :
    ∑ s : G, (rightStarts U s).card = U.card^2 := by
  simp_rw [rightStarts_card_fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter (U⁻¹ ×ˢ U) (univ : Finset G)
    (fun z => z.1*z.2)]
  simp [pow_two]

theorem rightStarts_energy_lower (U : Finset G) (hU : U.Nonempty) {K : ℝ}
    (hD : ((U*U⁻¹).card : ℝ) ≤ K*U.card) :
    (U.card : ℝ)^3 ≤ K * ∑ s : G, ((rightStarts U s).card : ℝ)^2 := by
  have hE : (∑ s : G, ((rightStarts U s).card : ℝ)^2) = (U.mulEnergy U⁻¹ : ℝ) := by
    rw [mulEnergy_inv_order]
    simp_rw [rightStarts_card_fiber]
    exact_mod_cast (Finset.mulEnergy_eq_sum_sq (U⁻¹) U).symm
  rw [hE]
  have h := Finset.le_card_mul_mul_mulEnergy U (U⁻¹)
  rw [Finset.card_inv] at h
  have h' : (U.card : ℝ)^2*(U.card : ℝ)^2 ≤ ((U*U⁻¹).card : ℝ)*(U.mulEnergy U⁻¹ : ℝ) := by
    exact_mod_cast h
  have h'' := h'.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ).mpr hU.card_pos)).mp
  linarith only [h'']

theorem popular_size (U : Finset G) (hU : U.Nonempty) {K : ℝ} (hK : 0<K)
    (hD : ((U*U⁻¹).card : ℝ) ≤ K*U.card) :
    (U.card : ℝ)/(2*K) ≤ (popularDifferences U ((U.card : ℝ)/(2*K))).card := by
  let n : ℝ := U.card
  let t := n/(2*K)
  let S := popularDifferences U t
  let r (s : G) : ℝ := (rightStarts U s).card
  have hn : 0<n := Nat.cast_pos.mpr hU.card_pos
  have ht : 0<t := div_pos hn (by positivity)
  have htK : K*t=n/2 := by dsimp [t]; field_simp
  have hr (s : G) : r s ≤ n := by
    dsimp [r, n, rightStarts]
    exact_mod_cast Finset.card_filter_le U (fun u => u*s ∈ U)
  have hs (s : G) : r s^2 ≤ (if s ∈ S then n^2 else 0) + t*r s := by
    by_cases h : s ∈ S
    · rw [if_pos h]
      have hsq := pow_le_pow_left₀ (by dsimp [r]; positivity) (hr s) 2
      linarith [mul_nonneg ht.le (show 0 ≤ r s by dsimp [r]; positivity)]
    · rw [if_neg h, zero_add]
      have hlt : r s < t := by simpa [S, popularDifferences, r] using h
      simpa [sq] using mul_le_mul_of_nonneg_right hlt.le (show 0 ≤ r s by dsimp [r]; positivity)
  have hsum : ∑ s : G, r s = n^2 := by
    dsimp [r, n]
    exact_mod_cast sum_rightStarts U
  have hL : (∑ s : G, r s^2) ≤ (S.card : ℝ)*n^2+t*n^2 := calc
    _ ≤ ∑ s : G, ((if s ∈ S then n^2 else 0)+t*r s) := Finset.sum_le_sum fun s _ => hs s
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ← Finset.sum_filter]; simp
  have he := (rightStarts_energy_lower U hU hD).trans (mul_le_mul_of_nonneg_left hL hK.le)
  have hcancel : n ≤ K*((S.card : ℝ)+t) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn)).mp
    change n^3 ≤ _ at he
    linarith only [he]
  change n/(2*K) ≤ (S.card : ℝ)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hcancel, htK]

end Dedekind.WeightedBSG
