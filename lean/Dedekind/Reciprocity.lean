import Dedekind.Basic

/-!
# Dedekind reciprocity by counting a rectangle two ways

The ordinate below the diagonal in a column is a Euclidean quotient.
Weighting the rectangle by its ordinate relates the two weighted quotient sums.
The permutation of the residues supplies their first and second moments.
-/

open scoped BigOperators

namespace Dedekind

private noncomputable def linSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (j : ℝ)

private noncomputable def sqSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (j : ℝ) ^ 2

private theorem linSum_eval (n : ℕ) : 2 * linSum n = (n : ℝ) * (n - 1 : ℝ) := by
  induction n with
  | zero => simp [linSum]
  | succ n ih =>
    simp only [linSum, Finset.sum_range_succ] at ih ⊢
    push_cast
    linarith

private theorem sqSum_eval (n : ℕ) :
    6 * sqSum n = (n : ℝ) * (n - 1 : ℝ) * (2 * n - 1) := by
  induction n with
  | zero => simp [sqSum]
  | succ n ih =>
    simp only [sqSum, Finset.sum_range_succ] at ih ⊢
    push_cast
    linarith

private noncomputable def quotient (a b j : ℕ) : ℝ := ((a * j / b : ℕ) : ℝ)
private noncomputable def residue (a b j : ℕ) : ℝ := ((a * j % b : ℕ) : ℝ)
private noncomputable def floorSum (a b : ℕ) : ℝ :=
  ∑ j ∈ Finset.range b, quotient a b j
private noncomputable def weightedFloor (a b : ℕ) : ℝ :=
  ∑ j ∈ Finset.range b, (j : ℝ) * quotient a b j
private noncomputable def squareFloor (a b : ℕ) : ℝ :=
  ∑ j ∈ Finset.range b, (quotient a b j) ^ 2

private theorem residue_add_quotient (a b j : ℕ) :
    residue a b j + b * quotient a b j = (a : ℝ) * j := by
  unfold residue quotient
  exact_mod_cast Nat.mod_add_div (a * j) b

private theorem sum_residue_permutation {a b : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range b, f (a * j % b)) = ∑ j ∈ Finset.range b, f j := by
  let r (j : ℕ) := a * j % b
  have hi : Set.InjOn r (Finset.range b) := by
    intro i hi j hj h
    have h' : a * i ≡ a * j [MOD b] := h
    have hij := Nat.ModEq.cancel_left_of_coprime hc.symm h'
    change i % b = j % b at hij
    simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using hij
  have hs : (Finset.range b).image r ⊆ Finset.range b := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
  have he : (Finset.range b).image r = Finset.range b :=
    Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_image_of_injOn hi])
  calc
    _ = ∑ j ∈ (Finset.range b).image r, f j := (Finset.sum_image hi).symm
    _ = _ := by rw [he]

private theorem floor_first {a b : ℕ} (hb : 0 < b) (hc : a.Coprime b) :
    (b : ℝ) * floorSum a b = (a - 1 : ℝ) * linSum b := by
  have hr : (∑ j ∈ Finset.range b, residue a b j) = linSum b :=
    sum_residue_permutation hb hc fun j => (j : ℝ)
  have hs := Finset.sum_congr (s₁ := Finset.range b) rfl
    (fun j _ => residue_add_quotient a b j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr] at hs
  change linSum b + b * floorSum a b = a * linSum b at hs
  linarith

private theorem floor_second {a b : ℕ} (hb : 0 < b) (hc : a.Coprime b) :
    2 * (a : ℝ) * b * weightedFloor a b =
      ((a : ℝ) ^ 2 - 1) * sqSum b + (b : ℝ) ^ 2 * squareFloor a b := by
  have hr : (∑ j ∈ Finset.range b, residue a b j ^ 2) = sqSum b :=
    sum_residue_permutation hb hc fun j => (j : ℝ) ^ 2
  have hp (j : ℕ) : residue a b j ^ 2 =
      (a : ℝ)^2 * (j : ℝ)^2 - (2 * a * b : ℝ) * ((j : ℝ) * quotient a b j)
        + (b : ℝ)^2 * quotient a b j ^ 2 := by
    have h := residue_add_quotient a b j
    rw [show residue a b j = (a : ℝ) * j - b * quotient a b j by linarith]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.range b) rfl (fun j _ => hp j)
  rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  simp only [← Finset.mul_sum] at hs
  change sqSum b = (a : ℝ)^2 * sqSum b - 2*a*b*weightedFloor a b +
    (b : ℝ)^2 * squareFloor a b at hs
  linarith

private theorem le_filter_range {k n : ℕ} (hk : k < n) :
    (Finset.range n).filter (fun j => j ≤ k) = Finset.range (k+1) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem indicator_ordinate {k n : ℕ} (hk : k < n) :
    2 * (∑ j ∈ Finset.range n, if j ≤ k then (j : ℝ) else 0) =
      (k : ℝ)^2 + k := by
  have he : (∑ j ∈ Finset.range n, if j ≤ k then (j : ℝ) else 0) = linSum (k+1) := by
    rw [← Finset.sum_filter, le_filter_range hk]
    rfl
  rw [he, linSum_eval]
  push_cast
  ring

private theorem indicator_count {k n : ℕ} (hk : k < n) (u : ℝ) :
    (∑ j ∈ Finset.range n, if j ≤ k then u else 0) = (k + 1 : ℝ) * u := by
  rw [← Finset.sum_filter, le_filter_range hk]
  simp

private theorem rectangle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    squareFloor a b + floorSum a b + 2 * weightedFloor b a =
      2 * (b - 1 : ℝ) * linSum a := by
  let low (x y : ℕ) : ℝ := if y ≤ a*x/b then y else 0
  let high (x y : ℕ) : ℝ := if x ≤ b*y/a then y else 0
  have split (x y : ℕ) (hy : y < a) : low x y + high x y = (y : ℝ) := by
    by_cases hz : y = 0
    · simp [low, high, hz]
    have hne : a*x ≠ b*y := by
      intro he
      have hdiv : a ∣ b*y := ⟨x, he.symm⟩
      have hdy : a ∣ y := hc.dvd_of_dvd_mul_left hdiv
      exact (Nat.not_le_of_gt hy) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdy)
    simp only [low, high, Nat.le_div_iff_mul_le hb, Nat.le_div_iff_mul_le ha,
      Nat.mul_comm y b, Nat.mul_comm x a]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h.le, h.not_ge]
    · simp [h.le, h.not_ge]
  have rows (x : ℕ) (hx : x < b) :
      2 * (∑ y ∈ Finset.range a, low x y) = quotient a b x ^ 2 + quotient a b x := by
    apply indicator_ordinate
    exact (Nat.div_lt_iff_lt_mul hb).mpr (Nat.mul_lt_mul_of_pos_left hx ha)
  have cols (y : ℕ) (hy : y < a) :
      (∑ x ∈ Finset.range b, high x y) = (quotient b a y + 1) * y := by
    apply indicator_count
    exact (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mul_lt_mul_of_pos_left hy hb)
  have hs : (∑ x ∈ Finset.range b, ∑ y ∈ Finset.range a, low x y) +
      (∑ x ∈ Finset.range b, ∑ y ∈ Finset.range a, high x y) = (b : ℝ) * linSum a := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ Finset.range b, linSum a := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy => split x y (Finset.mem_range.mp hy)
      _ = _ := by simp
  have hrow : 2 * (∑ x ∈ Finset.range b, ∑ y ∈ Finset.range a, low x y) =
      squareFloor a b + floorSum a b := by
    rw [Finset.mul_sum]
    unfold squareFloor floorSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => rows x (Finset.mem_range.mp hx)
  have hcol : (∑ x ∈ Finset.range b, ∑ y ∈ Finset.range a, high x y) =
      weightedFloor b a + linSum a := by
    rw [Finset.sum_comm]
    unfold weightedFloor linSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    rw [cols y (Finset.mem_range.mp hy)]
    ring
  linarith

private theorem saw_polynomial {a b : ℕ} (hb : 0 < b) (hc : a.Coprime b) :
    4 * (b : ℝ)^2 * sawSum a b =
      4 * a * sqSum b - 4 * b * weightedFloor a b - (b : ℝ)^2 * (b - 1 : ℝ) := by
  let w (j : ℕ) := ((j : ℝ)/(b : ℝ) - 1/2) * (residue a b j / b - 1/2)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hall : (∑ j ∈ Finset.range b, w j) = sawSum a b + 1/4 := by
    unfold sawSum
    rw [Finset.sum_Ico_eq_sub _ (show 1 ≤ b by omega)]
    simp [w, residue]
    ring
  have hp (j : ℕ) : 4 * (b : ℝ)^2 * w j =
      (4 * a : ℝ) * (j : ℝ)^2 - (4 * b : ℝ) * ((j : ℝ) * quotient a b j)
        - (2 * b : ℝ) * j - (2 * b : ℝ) * residue a b j + (b : ℝ)^2 := by
    have he := residue_add_quotient a b j
    dsimp [w]
    rw [show residue a b j = (a : ℝ) * j - b * quotient a b j by linarith]
    field_simp [hb']
    ring
  have hr : (∑ j ∈ Finset.range b, residue a b j) = linSum b :=
    sum_residue_permutation hb hc fun j => (j : ℝ)
  have hs := Finset.sum_congr (s₁ := Finset.range b) rfl (fun j _ => hp j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [hall, hr] at hs
  change 4*(b : ℝ)^2*(sawSum a b+1/4) =
    4*a*sqSum b-4*b*weightedFloor a b-2*b*linSum b-2*b*linSum b+
    b*(b : ℝ)^2 at hs
  linear_combination hs - 2 * (b : ℝ) * linSum_eval b

/-- The polynomial form of Dedekind reciprocity, with the two denominators cleared. -/
theorem saw_reciprocity_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    12 * (a : ℝ) * b * (sawSum a b + sawSum b a) =
      (a : ℝ)^2 + (b : ℝ)^2 + 1 - 3*a*b := by
  have hn : (a : ℝ) * b ≠ 0 := by positivity
  apply sub_eq_zero.mp
  suffices hz : ((a : ℝ) * b) * (12 * (a : ℝ) * b * (sawSum a b + sawSum b a) -
      ((a : ℝ)^2 + (b : ℝ)^2 + 1 - 3*a*b)) = 0 by
    exact (mul_eq_zero.mp hz).resolve_left hn
  linear_combination
    3 * (a : ℝ)^2 * saw_polynomial hb hc +
    3 * (b : ℝ)^2 * saw_polynomial ha hc.symm -
    6 * (a : ℝ) * floor_second hb hc -
    6 * (a : ℝ) * (b : ℝ)^2 * rectangle ha hb hc +
    6 * (a : ℝ) * (b : ℝ) * floor_first hb hc +
    (a^3 + a : ℝ) * sqSum_eval b +
    2 * (b : ℝ)^3 * sqSum_eval a -
    6 * (a : ℝ) * (b : ℝ)^2 * (b-1 : ℝ) * linSum_eval a +
    3 * (a : ℝ) * b * (a-1 : ℝ) * linSum_eval b

/-- Dedekind reciprocity for the normalized residue sum in `Basic`. -/
theorem normalized_reciprocity {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    normalizedSum a b + normalizedSum b a =
      (a : ℝ)/b + (b : ℝ)/a + 1/((a : ℝ)*b) - 3 := by
  have hr := saw_reciprocity_mul ha hb hc
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  unfold normalizedSum
  field_simp [ha', hb']
  linear_combination hr

end Dedekind
