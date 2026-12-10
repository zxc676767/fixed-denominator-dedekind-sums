import Dedekind.Basic

/-! The exact finite midpoint pricing identity and its scaled absolute-error bound. -/

open scoped BigOperators

namespace Dedekind

private theorem sum_mul_mod_eq_sum {a N : ℕ} (hN : 0 < N) (ha : a.Coprime N)
    (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, f (a * j % N)) = ∑ j ∈ Finset.range N, f j := by
  let r : ℕ → ℕ := fun j => a * j % N
  have hinj : Set.InjOn r (Finset.range N) := by
    intro i hi j hj h
    have hc : a * i ≡ a * j [MOD N] := h
    have hij := Nat.ModEq.cancel_left_of_coprime ha.symm hc
    change i % N = j % N at hij
    simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using hij
  have hsub : (Finset.range N).image r ⊆ Finset.range N := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  have himg : (Finset.range N).image r = Finset.range N :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  calc
    _ = ∑ j ∈ (Finset.range N).image r, f j := (Finset.sum_image hinj).symm
    _ = _ := by rw [himg]

private theorem sum_centered {N : ℕ} (hN : 2 ≤ N) :
    (∑ j ∈ Finset.range N, ((j : ℝ) / (N : ℝ) - 1 / 2)) = -(1 / 2 : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 : 1 ≤ N := by omega
  have hs : (∑ j ∈ Finset.range N, (j : ℝ)) * 2 =
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using
      congrArg (fun k : ℕ => (k : ℝ)) (Finset.sum_range_id_mul_two N)
  rw [Nat.cast_sub h1, Nat.cast_one] at hs
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn]
  nlinarith [hs]

/-- Manuscript (13). Both price and correction use the discount factor `d`. -/
theorem midpoint_price_error {a N : ℕ} (hN : 2 ≤ N) (ha : a.Coprime N) (d : ℝ) :
    midpointPrice a N d - d / 4 =
      d / (N : ℝ) * (sawSum a N + ((N : ℝ) - 1) / (4 * (N : ℝ))) := by
  have hpos : 0 < N := by omega
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  let A : ℕ → ℝ := fun j => (j : ℝ) / (N : ℝ) - 1 / 2
  let B : ℕ → ℝ := fun j => A (a * j % N)
  let c : ℝ := 1 / 2 + 1 / (2 * (N : ℝ))
  have hA : ∑ j ∈ Finset.range N, A j = -(1 / 2 : ℝ) := sum_centered hN
  have hB : ∑ j ∈ Finset.range N, B j = -(1 / 2 : ℝ) :=
    (sum_mul_mod_eq_sum hpos ha A).trans hA
  have hAB : (∑ j ∈ Finset.range N, A j * B j) = sawSum a N + 1 / 4 := by
    unfold sawSum
    rw [Finset.sum_Ico_eq_sub _ (show 1 ≤ N by omega)]
    simp [A, B]
    ring
  have hshift (j : ℕ) : ((j : ℝ) + 1 / 2) / (N : ℝ) = A j + c := by
    dsimp [A, c]
    field_simp [hn]
    ring
  have hfull :
      (∑ j ∈ Finset.range N, (A j + c) * (B j + c)) =
      (∑ j ∈ Finset.range N, A j * B j) +
        c * (∑ j ∈ Finset.range N, A j) + c * (∑ j ∈ Finset.range N, B j) +
        (N : ℝ) * c ^ 2 := by
    calc
      _ = ∑ j ∈ Finset.range N, (A j * B j + c * A j + c * B j + c ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
  unfold midpointPrice
  simp_rw [hshift]
  change d / (N : ℝ) * (∑ j ∈ Finset.range N, (A j + c) * (B j + c)) - d / 4 = _
  rw [hfull, hAB, hA, hB]
  dsimp [c]
  field_simp [hn]
  ring

/-- The absolute risk statistic used in the tail theorem differs from `|12s|` by at most 3. -/
theorem midpoint_scaled_abs_error_bound {a N : ℕ} (hN : 2 ≤ N) (ha : a.Coprime N)
    {d : ℝ} (hd : 0 < d) :
    abs (12 * (N : ℝ) * |midpointPrice a N d - d / 4| / d - |normalizedSum a N|) ≤ 3 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let e : ℝ := 12 * (N : ℝ) * (midpointPrice a N d - d / 4) / d
  have hid : e - normalizedSum a N = 3 * ((N : ℝ) - 1) / (N : ℝ) := by
    dsimp [e, normalizedSum]
    rw [midpoint_price_error hN ha]
    field_simp [hd.ne', hn.ne']
    ring
  have habs : |e| = 12 * (N : ℝ) * |midpointPrice a N d - d / 4| / d := by
    dsimp [e]
    rw [abs_div, abs_mul, abs_of_pos (show 0 < 12 * (N : ℝ) by positivity), abs_of_pos hd]
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  rw [← habs]
  apply (abs_abs_sub_abs_le_abs_sub e (normalizedSum a N)).trans
  rw [hid, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) hn.le)]
  apply (div_le_iff₀ hn).mpr
  linarith

end Dedekind
