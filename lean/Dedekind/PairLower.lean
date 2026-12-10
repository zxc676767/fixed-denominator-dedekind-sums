import Dedekind.TypicalScale

/-! The finite ordered-pair accounting behind the two-endpoint lower bound. -/

open scoped BigOperators Topology
open Filter

namespace Dedekind

/-- At a digit `b`, write the left continuants as `x,h` and the right
continuants as `y,r`. The same digit cannot be completed by both stops
when the product of their two denominator cutoffs is below `N`. -/
theorem disjoint_completed_cuts {b x h y r N Q R : ℕ} (hb : 1 ≤ b)
    (hN : N = b * x * y + h * y + x * r) (hsmall : Q * R < N)
    (hleft : b * x + h ≤ Q) : R < b * y + r := by
  have hid : (b * x + h) * (b * y + r) = b * N + h * r := by
    rw [hN]
    ring
  have hbound : N ≤ (b * x + h) * (b * y + r) := by
    rw [hid]
    calc
      N = 1 * N := by simp
      _ ≤ b * N := Nat.mul_le_mul_right N hb
      _ ≤ _ := Nat.le_add_right _ _
  by_contra! hright
  exact (not_le_of_gt hsmall) (hbound.trans (Nat.mul_le_mul hleft hright))

/-- Orient the right-hand bins in reverse order. For a bin strictly above
`i` in this indexing, the two scaled upper endpoints sum to at most `m`. -/
theorem triangle_cell_cut {i j m : ℕ} (hi : i < j) (hj : j < m) :
    i + 1 + (m - j) ≤ m := by omega

/-- Weighted cells in the interior of the cross-endpoint triangle. -/
def trianglePairSum (m : ℕ) (left right : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, left i * right j

theorem trianglePairSum_le_product (m : ℕ) (left right : ℕ → ℕ) :
    trianglePairSum m left right ≤
      (∑ i ∈ Finset.range m, left i) * (∑ j ∈ Finset.range m, right j) := by
  unfold trianglePairSum
  calc
    _ ≤ ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, left i * right j := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum_of_subset
      exact Finset.range_mono (Finset.mem_range.mp hj).le
    _ = _ := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem fallingTwo_add (l r : ℕ) :
    fallingTwo (l + r) = fallingTwo l + fallingTwo r + 2 * (l * r) := by
  cases l with
  | zero => simp [fallingTwo]
  | succ l =>
    cases r with
    | zero => simp [fallingTwo]
    | succ r =>
      unfold fallingTwo
      rw [show l.succ + r.succ - 1 = l + r + 1 by omega]
      simp only [Nat.succ_sub_one]
      ring

/-- Pairs within each endpoint population and the two orientations of the
retained cross cells use disjoint ordered pairs of distinct occurrences.
Unclassified occurrences in the full sample are allowed. -/
theorem grid_ordered_pair_lower (m total : ℕ) (left right : ℕ → ℕ)
    (hpop : (∑ i ∈ Finset.range m, left i) + (∑ j ∈ Finset.range m, right j) ≤ total) :
    fallingTwo (∑ i ∈ Finset.range m, left i) + fallingTwo (∑ j ∈ Finset.range m, right j) +
      2 * trianglePairSum m left right ≤ fallingTwo total := by
  let l := ∑ i ∈ Finset.range m, left i
  let r := ∑ j ∈ Finset.range m, right j
  change fallingTwo l + fallingTwo r + 2 * trianglePairSum m left right ≤ fallingTwo total
  calc
    _ ≤ fallingTwo l + fallingTwo r + 2 * (l * r) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (trianglePairSum_le_product m left right)) _
    _ = fallingTwo (l + r) := (fallingTwo_add l r).symm
    _ ≤ _ := Nat.mul_le_mul hpop (Nat.sub_le_sub_right hpop 1)

def triangleCells (m : ℕ) : ℕ := trianglePairSum m (fun _ => 1) (fun _ => 1)

theorem twice_triangleCells (m : ℕ) : 2 * triangleCells m = m * (m - 1) := by
  simpa [triangleCells, trianglePairSum, Nat.mul_comm] using Finset.sum_range_id_mul_two m

/-- Each same-side ordered-pair integral contributes `(ρ*λ)^2`. Each
cross cell has area `(ρ/m)^2`, and can be used in two orientations. -/
theorem grid_pair_mass {m : ℕ} (hm : 0 < m) (ρ intensity : ℝ) :
    2 * (ρ * intensity) ^ 2 + 2 * (triangleCells m : ℝ) * (ρ * intensity / (m : ℝ)) ^ 2 =
      (3 - 1 / (m : ℝ)) * (ρ * intensity) ^ 2 := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : (2 : ℝ) * (triangleCells m : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hnat := congrArg (fun k : ℕ => (k : ℝ)) (twice_triangleCells m)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one] using hnat
  have hcoef : 2 * (triangleCells m : ℝ) / (m : ℝ) ^ 2 = 1 - 1 / (m : ℝ) := by
    rw [h]
    field_simp [hn]
  calc
    _ = (2 + 2 * (triangleCells m : ℝ) / (m : ℝ) ^ 2) * (ρ * intensity) ^ 2 := by
      field_simp [hn]
    _ = _ := by rw [hcoef]; ring

/-- Refining the triangle and approaching the half-length on both ends
gives the coefficient 3/4 for the unconditional lower bound. -/
theorem grid_pair_mass_limit {ρ : ℕ → ℝ} (intensity : ℝ) (hρ : Tendsto ρ atTop (𝓝 (1 / 2))) :
    Tendsto (fun m : ℕ => (3 - 1 / (m : ℝ)) * (ρ m * intensity) ^ 2) atTop
      (𝓝 ((3 / 4 : ℝ) * intensity ^ 2)) := by
  have hz := tendsto_one_div_atTop_nhds_zero_nat
  have hu := (tendsto_const_nhds (x := (3 : ℝ))).sub hz
  convert hu.mul ((hρ.mul_const intensity).pow 2) using 1
  norm_num
  ring

end Dedekind
