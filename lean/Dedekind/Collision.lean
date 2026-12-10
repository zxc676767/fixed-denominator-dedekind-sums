import Mathlib

/-! The integer geometry behind the collision bounds. All sizes are recorded
without division, so the inequalities also apply when a cutoff is not integral. -/

namespace Dedekind.Collision

/-- The modular lattice, written with a signed integer quotient. -/
def OnSlope (N a u v : ℤ) : Prop := ∃ t : ℤ, v = a * u + N * t

/-- A nonvertical lattice direction in the hyperbolic cross. -/
def Short (H u v : ℤ) : Prop := 0 < u ∧ v ≠ 0 ∧ u * |v| ≤ H

theorem onSlope_iff_dvd (N a u v : ℤ) : OnSlope N a u v ↔ N ∣ v - a * u := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by linarith⟩

/-- The determinant of two directions is a multiple of the same modulus. -/
theorem determinant_dvd {N a u v w z : ℤ}
    (hu : OnSlope N a u v) (hw : OnSlope N a w z) : N ∣ u * z - w * v := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hw
  exact ⟨u * j - w * i, by rw [hi, hj]; ring⟩

theorem modulus_le_abs_of_dvd {Q x : ℤ} (hQ : 0 < Q) (hx : x ≠ 0) (h : Q ∣ x) :
    Q ≤ |x| := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ 0 := fun ht => hx (by rw [ht, mul_zero])
  have hp : 0 < |t| := abs_pos.mpr ht
  have h1 : (1 : ℤ) ≤ |t| := by omega
  rw [abs_mul, abs_of_pos hQ]
  simpa using mul_le_mul_of_nonneg_left h1 hQ.le

theorem short_coordinates {H u v : ℤ} (h : Short H u v) : u ≤ H ∧ |v| ≤ H := by
  obtain ⟨hu, hv, hcap⟩ := h
  have hp : 0 < |v| := abs_pos.mpr hv
  have hu1 : (1 : ℤ) ≤ u := by omega
  have hv1 : (1 : ℤ) ≤ |v| := by omega
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hv1 hu.le
    exact (by simpa using hmul : u ≤ u * |v|).trans hcap
  · have hmul := mul_le_mul_of_nonneg_right hu1 (abs_nonneg v)
    exact (by simpa using hmul : |v| ≤ u * |v|).trans hcap

theorem determinant_abs_le {H u v w z : ℤ} (hu : Short H u v) (hw : Short H w z) :
    |u * z - w * v| ≤ 2 * (H * H) := by
  obtain ⟨huH, hvH⟩ := short_coordinates hu
  obtain ⟨hwH, hzH⟩ := short_coordinates hw
  have hH : 0 ≤ H := hu.1.le.trans huH
  have hA : |u * z| ≤ H * H := by
    rw [abs_mul, abs_of_pos hu.1]
    exact mul_le_mul huH hzH (abs_nonneg z) hH
  have hB : |w * v| ≤ H * H := by
    rw [abs_mul, abs_of_pos hw.1]
    exact mul_le_mul hwH hvH (abs_nonneg v) hH
  obtain ⟨hA₁, hA₂⟩ := abs_le.mp hA
  obtain ⟨hB₁, hB₂⟩ := abs_le.mp hB
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- No two independent directions on this slope when twice the squared
cutoff is strictly smaller than the modulus. -/
theorem determinant_eq_zero_below_threshold {N a H u v w z : ℤ}
    (hN : 0 < N) (hH : 2 * (H * H) < N)
    (hu : OnSlope N a u v) (hw : OnSlope N a w z)
    (hsu : Short H u v) (hsw : Short H w z) : u * z - w * v = 0 := by
  by_contra hne
  exact (not_lt_of_ge (modulus_le_abs_of_dvd hN hne (determinant_dvd hu hw)))
    ((determinant_abs_le hsu hsw).trans_lt hH)

/-- Any common divisor of the horizontal coordinate and the modulus also
divides the vertical coordinate. -/
theorem vertical_dvd {g N a u v : ℤ} (hgN : g ∣ N) (hgu : g ∣ u)
    (h : OnSlope N a u v) : g ∣ v := by
  obtain ⟨Q, rfl⟩ := hgN
  obtain ⟨w, rfl⟩ := hgu
  obtain ⟨t, ht⟩ := h
  exact ⟨a * w + Q * t, by rw [ht]; ring⟩

/-- Divide all coordinates and the modulus by a common nonzero factor. -/
theorem cancel_scale {g Q a u v : ℤ} (hg : g ≠ 0)
    (h : OnSlope (g * Q) a (g * u) (g * v)) : OnSlope Q a u v := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  have hz : g * (v - (a * u + Q * t)) = 0 := by linear_combination ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg)

theorem scaled_determinant (g u v w z : ℤ) :
    (g * u) * (g * z) - (g * w) * (g * v) = g ^ 2 * (u * z - w * v) := by ring

theorem reduced_necessity {g Q a u v w z : ℤ} (hg : g ≠ 0)
    (hu : OnSlope (g * Q) a (g * u) (g * v))
    (hw : OnSlope (g * Q) a (g * w) (g * z))
    (hind : (g * u) * (g * z) - (g * w) * (g * v) ≠ 0) :
    Q ∣ u * z - w * v ∧ u * z - w * v ≠ 0 := by
  refine ⟨determinant_dvd (cancel_scale hg hu) (cancel_scale hg hw), ?_⟩
  intro hzero
  exact hind (by rw [scaled_determinant, hzero, mul_zero])

/-- A Bézout certificate for the three reduced horizontal coordinates
(the third coordinate is the modulus). -/
def CoprimeTriple (u w Q : ℤ) : Prop := ∃ i j k : ℤ, i * u + j * w + k * Q = 1

def commonGcd (u w N : ℤ) : ℤ := Int.gcd (Int.gcd u w) N

theorem commonGcd_dvd_coordinates (u w N : ℤ) :
    commonGcd u w N ∣ u ∧ commonGcd u w N ∣ w ∧ commonGcd u w N ∣ N := by
  have hd := Int.gcd_dvd_left (Int.gcd u w : ℤ) N
  exact ⟨hd.trans (Int.gcd_dvd_left u w), hd.trans (Int.gcd_dvd_right u w),
    Int.gcd_dvd_right (Int.gcd u w : ℤ) N⟩

theorem commonGcd_bezout (u w N : ℤ) :
    ∃ i j k : ℤ, i * u + j * w + k * N = commonGcd u w N := by
  let d : ℤ := Int.gcd u w
  have hd : d = u * Int.gcdA u w + w * Int.gcdB u w := Int.gcd_eq_gcd_ab u w
  refine ⟨Int.gcdA u w * Int.gcdA d N, Int.gcdB u w * Int.gcdA d N, Int.gcdB d N, ?_⟩
  change _ = (Int.gcd d N : ℤ)
  rw [Int.gcd_eq_gcd_ab d N]
  calc
    _ = (u * Int.gcdA u w + w * Int.gcdB u w) * Int.gcdA d N + N * Int.gcdB d N := by ring
    _ = _ := by rw [← hd]

theorem divide_bezout {g u w Q i j k : ℤ} (hg : g ≠ 0)
    (h : i * (g * u) + j * (g * w) + k * (g * Q) = g) : CoprimeTriple u w Q := by
  refine ⟨i, j, k, ?_⟩
  have hz : g * (i * u + j * w + k * Q - 1) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg)

theorem gcd_reduction_coprime {g u w Q : ℤ} (hg : g ≠ 0)
    (h : commonGcd (g * u) (g * w) (g * Q) = g) : CoprimeTriple u w Q := by
  obtain ⟨i, j, k, hc⟩ := commonGcd_bezout (g * u) (g * w) (g * Q)
  exact divide_bezout hg (hc.trans h)

/-- A fixed pair after gcd reduction determines at most one residue of the
slope modulo the reduced modulus. -/
theorem unique_slope_class {Q a b u v w z : ℤ} (hco : CoprimeTriple u w Q)
    (hau : OnSlope Q a u v) (haw : OnSlope Q a w z)
    (hbu : OnSlope Q b u v) (hbw : OnSlope Q b w z) : Q ∣ a - b := by
  obtain ⟨i, j, k, hc⟩ := hco
  obtain ⟨x, hx⟩ := hau
  obtain ⟨y, hy⟩ := hbu
  obtain ⟨s, hs⟩ := haw
  obtain ⟨t, ht⟩ := hbw
  have Hu : (a - b) * u = Q * (y - x) := by linear_combination hy - hx
  have Hw : (a - b) * w = Q * (t - s) := by linear_combination ht - hs
  refine ⟨i * (y - x) + j * (t - s) + k * (a - b), ?_⟩
  calc
    a - b = (a - b) * (i * u + j * w + k * Q) := by rw [hc]; ring
    _ = i * ((a - b) * u) + j * ((a - b) * w) + k * (a - b) * Q := by ring
    _ = _ := by rw [Hu, Hw]; ring

/-- A subset of a single residue class contains at most `g` representatives
in the natural range `0 ≤ a < g Q`, with no coprimality restriction on lifts. -/
theorem lift_count_le {g Q : ℕ} (hQ : 0 < Q) (A : Finset ℕ)
    (hbound : ∀ a ∈ A, a < g * Q)
    (hclass : ∀ a ∈ A, ∀ b ∈ A, a % Q = b % Q) : A.card ≤ g := by
  calc
    A.card ≤ (Finset.range g).card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => a / Q)
      · intro a ha
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ).2 (hbound a ha))
      · intro a ha b hb hdiv
        change a / Q = b / Q at hdiv
        calc
          a = a % Q + Q * (a / Q) := (Nat.mod_add_div a Q).symm
          _ = b % Q + Q * (b / Q) := by rw [hclass a ha b hb, hdiv]
          _ = b := Nat.mod_add_div b Q
    _ = g := Finset.card_range g

/-- Apply the residue-class lift bound to two actual congruences. -/
theorem slope_lift_count_le {g Q : ℕ} {u v w z : ℤ} (hQ : 0 < Q)
    (hco : CoprimeTriple u w Q) (A : Finset ℕ) (hbound : ∀ a ∈ A, a < g * Q)
    (hsl : ∀ a ∈ A, OnSlope Q a u v ∧ OnSlope Q a w z) : A.card ≤ g := by
  apply lift_count_le hQ A hbound
  intro a ha b hb
  obtain ⟨hau, haw⟩ := hsl a ha
  obtain ⟨hbu, hbw⟩ := hsl b hb
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
    (unique_slope_class hco hbu hbw hau haw))

private theorem abs_difference_cases (A B : ℤ) :
    |A - B| = max |A| |B| + min |A| |B| ∨
    |A - B| = max |A| |B| - min |A| |B| := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> omega

/-- Sort the two positive cross-products. The nonzero determinant produces
a positive multiplier `k` and the exact cutoff `k * Q * n ≤ 2 * H²`. -/
theorem cross_parameters {Q H u v w z : ℤ} (hQ : 0 < Q)
    (hsu : Short H u v) (hsw : Short H w z)
    (hdet : Q ∣ u * z - w * v) (hind : u * z - w * v ≠ 0) :
    ∃ m n k : ℤ,
      m = max (u * |z|) (w * |v|) ∧ n = min (u * |z|) (w * |v|) ∧
      0 < n ∧ n ≤ m ∧ 0 < k ∧ m * n ≤ H * H ∧
      (k * Q = m + n ∨ k * Q = m - n) ∧ k * Q ≤ 2 * m ∧
      k * Q * n ≤ 2 * (H * H) ∧ k * Q ≤ 2 * (H * H) := by
  let A := u * |z|
  let B := w * |v|
  have hA : 0 < A := mul_pos hsu.1 (abs_pos.mpr hsw.2.1)
  have hB : 0 < B := mul_pos hsw.1 (abs_pos.mpr hsu.2.1)
  have hn : 0 < min A B := lt_min hA hB
  have hnm : min A B ≤ max A B := (min_le_left _ _).trans (le_max_left _ _)
  have hH : 0 ≤ H := hsu.1.le.trans (short_coordinates hsu).1
  have hmn : max A B * min A B ≤ H * H := by
    have hs : max A B * min A B = A * B := by
      rcases le_total A B with h | h
      · rw [max_eq_right h, min_eq_left h, mul_comm]
      · rw [max_eq_left h, min_eq_right h]
    rw [hs]
    calc A * B = (u * |v|) * (w * |z|) := by dsimp [A, B]; ring
         _ ≤ H * H := mul_le_mul hsu.2.2 hsw.2.2 (mul_nonneg hsw.1.le (abs_nonneg z)) hH
  obtain ⟨k, hk⟩ := hdet
  have hk0 : k ≠ 0 := fun hk0 => hind (by rw [hk, hk0, mul_zero])
  have hdn : |u * z - w * v| = |k| * Q := by rw [hk, abs_mul, abs_of_pos hQ, mul_comm]
  have hcases : |k| * Q = max A B + min A B ∨ |k| * Q = max A B - min A B := by
    have hc := abs_difference_cases (u * z) (w * v)
    simpa only [hdn, abs_mul, abs_of_pos hsu.1, abs_of_pos hsw.1, A, B] using hc
  have hkm : |k| * Q ≤ 2 * max A B := by rcases hcases with h | h <;> linarith
  have hkmn : |k| * Q * min A B ≤ 2 * (H * H) := by
    calc
      |k| * Q * min A B ≤ (2 * max A B) * min A B :=
        mul_le_mul_of_nonneg_right hkm hn.le
      _ ≤ 2 * (H * H) := by linear_combination 2 * hmn
  have hn1 : (1 : ℤ) ≤ min A B := by omega
  have hpos : 0 ≤ |k| * Q := mul_nonneg (abs_nonneg k) hQ.le
  have hsmall : |k| * Q ≤ |k| * Q * min A B := by
    simpa using mul_le_mul_of_nonneg_left hn1 hpos
  exact ⟨max A B, min A B, |k|, rfl, rfl, hn, hnm, abs_pos.mpr hk0, hmn, hcases,
    hkm, hkmn, hsmall.trans hkmn⟩

/-- All ordered factorizations of the larger and smaller positive products
in one summand of the divisor bound. -/
def factorChoices (Q k n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((k * Q + n).divisorsAntidiagonal ∪ (k * Q - n).divisorsAntidiagonal) ×ˢ
    n.divisorsAntidiagonal

def collisionCover (Q K : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.Icc 1 K).biUnion fun k =>
    (Finset.Icc 1 (K / k)).biUnion fun n => factorChoices Q k n

private theorem factor_card (m : ℕ) : m.divisorsAntidiagonal.card = m.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

theorem factorChoices_card_le (Q k n : ℕ) :
    (factorChoices Q k n).card ≤
      ((k * Q + n).divisors.card + (k * Q - n).divisors.card) * n.divisors.card := by
  unfold factorChoices
  rw [Finset.card_product, ← factor_card n, ← factor_card (k * Q + n),
    ← factor_card (k * Q - n)]
  exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)

theorem collisionCover_card_le (Q K : ℕ) :
    (collisionCover Q K).card ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (K / k),
        ((k * Q + n).divisors.card + (k * Q - n).divisors.card) * n.divisors.card := by
  unfold collisionCover
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ => ?_)
  exact factorChoices_card_le Q k n

/-- Construct the element of the finite cover from a pair of factorizations
and the cleared version of the cutoff `k n ≤ 2 H²/Q`. -/
theorem mem_collisionCover {Q H k m n u z w v : ℕ} (hQ : 0 < Q)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) (hprod : k * Q * n ≤ 2 * (H * H))
    (hmn : k * Q = m + n ∨ k * Q = m - n) (hsorted : n ≤ m)
    (hl : u * z = m) (hr : w * v = n) :
    ((u, z), (w, v)) ∈ collisionCover Q (2 * (H * H) / Q) := by
  have hkn : k * n ≤ 2 * (H * H) / Q := (Nat.le_div_iff_mul_le hQ).2
    (by simpa [mul_assoc, mul_left_comm, mul_comm] using hprod)
  have hkb : k ≤ 2 * (H * H) / Q := (Nat.le_mul_of_pos_right k hn).trans hkn
  have hnb : n ≤ (2 * (H * H) / Q) / k := (Nat.le_div_iff_mul_le hk).2
    (by simpa [mul_comm] using hkn)
  apply Finset.mem_biUnion.mpr
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk, hkb⟩, Finset.mem_biUnion.mpr
    ⟨n, Finset.mem_Icc.mpr ⟨hn, hnb⟩, ?_⟩⟩
  apply Finset.mem_product.mpr
  refine ⟨?_, Nat.mem_divisorsAntidiagonal.mpr ⟨hr, hn.ne'⟩⟩
  apply Finset.mem_union.mpr
  rcases hmn with h | h
  · right
    have hm' : k * Q - n = m := by omega
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hl.trans hm'.symm, by omega⟩
  · left
    have hm' : k * Q + n = m := by omega
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hl.trans hm'.symm, by omega⟩

private theorem mem_cover_integer_products {Q H : ℕ} {k m n : ℤ} {l r : ℕ × ℕ}
    (hQ : 0 < Q) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (hcap : k * Q * n ≤ 2 * ((H : ℤ) * H))
    (hrel : k * Q = m + n ∨ k * Q = m - n) (hord : n ≤ m)
    (hl : (l.1 : ℤ) * l.2 = m) (hr : (r.1 : ℤ) * r.2 = n) :
    (l, r) ∈ collisionCover Q (2 * (H * H) / Q) := by
  lift m to ℕ using hm.le with m
  lift n to ℕ using hn.le with n
  lift k to ℕ using hk.le with k
  apply mem_collisionCover hQ (by exact_mod_cast hk) (by exact_mod_cast hm)
    (by exact_mod_cast hn) (by exact_mod_cast hcap) _ (by exact_mod_cast hord)
    (by exact_mod_cast hl) (by exact_mod_cast hr)
  rcases hrel with h | h
  · left
    exact_mod_cast h
  · right
    have hadd : (k : ℤ) * Q + n = m := by linarith
    have hnat : k * Q + n = m := by exact_mod_cast hadd
    omega

private theorem sorted_magnitudes_in_cover {Q H : ℕ} {u v w z : ℤ} (hQ : 0 < Q)
    (hu : Short H u v) (hw : Short H w z)
    (hd : (Q : ℤ) ∣ u * z - w * v) (hi : u * z - w * v ≠ 0) :
    ((u.natAbs, z.natAbs), (w.natAbs, v.natAbs)) ∈ collisionCover Q (2 * (H * H) / Q) ∨
    ((w.natAbs, v.natAbs), (u.natAbs, z.natAbs)) ∈ collisionCover Q (2 * (H * H) / Q) := by
  obtain ⟨m, n, k, hm, hn, npos, hord, kpos, _, rel, _, cap, _⟩ :=
    cross_parameters (by exact_mod_cast hQ) hu hw hd hi
  have mpos := npos.trans_le hord
  by_cases h : w * |v| ≤ u * |z|
  · left
    rw [max_eq_left h] at hm
    rw [min_eq_right h] at hn
    apply mem_cover_integer_products hQ kpos mpos npos cap rel hord
    · simpa [Int.natCast_natAbs, abs_of_pos hu.1] using hm.symm
    · simpa [Int.natCast_natAbs, abs_of_pos hw.1] using hn.symm
  · right
    have h' := (lt_of_not_ge h).le
    rw [max_eq_right h'] at hm
    rw [min_eq_left h'] at hn
    apply mem_cover_integer_products hQ kpos mpos npos cap rel hord
    · simpa [Int.natCast_natAbs, abs_of_pos hw.1] using hm.symm
    · simpa [Int.natCast_natAbs, abs_of_pos hu.1] using hn.symm

private def signedInt (positive : Bool) (n : ℕ) : ℤ := if positive then (n : ℤ) else -(n : ℤ)

private theorem recover_int (v : ℤ) : signedInt (decide (0 ≤ v)) v.natAbs = v := by
  by_cases h : 0 ≤ v
  · simp [signedInt, h, Int.natAbs_of_nonneg h]
  · have hn : v ≤ 0 := le_of_lt (lt_of_not_ge h)
    simp [signedInt, h, Int.ofNat_natAbs_of_nonpos hn]

/-- The ordering of the two products and the two independent vertical signs. -/
private def restore (flags : Bool × Bool × Bool) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (ℤ × ℤ) × (ℤ × ℤ) :=
  let q := if flags.1 then p else p.swap
  ((q.1.1, signedInt flags.2.1 q.2.2), (q.2.1, signedInt flags.2.2 q.1.2))

private def fullCover (Q H : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (Finset.univ : Finset (Bool × Bool × Bool)).biUnion fun flags =>
    (collisionCover Q (2 * (H * H) / Q)).image (restore flags)

private theorem mem_fullCover {Q H : ℕ} {u v w z : ℤ} (hQ : 0 < Q)
    (hu : Short H u v) (hw : Short H w z)
    (hd : (Q : ℤ) ∣ u * z - w * v) (hi : u * z - w * v ≠ 0) :
    ((u, v), (w, z)) ∈ fullCover Q H := by
  apply Finset.mem_biUnion.mpr
  rcases sorted_magnitudes_in_cover hQ hu hw hd hi with h | h
  · refine ⟨(true, decide (0 ≤ v), decide (0 ≤ z)), Finset.mem_univ _,
      Finset.mem_image.mpr ⟨_, h, ?_⟩⟩
    simp only [restore, if_true, recover_int, Int.natAbs_of_nonneg hu.1.le,
      Int.natAbs_of_nonneg hw.1.le]
  · refine ⟨(false, decide (0 ≤ v), decide (0 ≤ z)), Finset.mem_univ _,
      Finset.mem_image.mpr ⟨_, h, ?_⟩⟩
    simp only [restore, Bool.false_eq_true, if_false, Prod.swap, recover_int,
      Int.natAbs_of_nonneg hu.1.le, Int.natAbs_of_nonneg hw.1.le]

/-- The explicit divisor double sum, including the factor 8 for ordering
and signs. Each ordered pair appears at most once in the finite input set.
This is the finite combinatorial estimate before analytic divisor bounds. -/
theorem coordinate_collision_bound (Q H : ℕ) (hQ : 0 < Q)
    (F : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hF : ∀ r ∈ F, Short H r.1.1 r.1.2 ∧ Short H r.2.1 r.2.2 ∧
      (Q : ℤ) ∣ r.1.1 * r.2.2 - r.2.1 * r.1.2 ∧ r.1.1 * r.2.2 - r.2.1 * r.1.2 ≠ 0) :
    F.card ≤ 8 * ∑ k ∈ Finset.Icc 1 (2 * (H * H) / Q),
      ∑ n ∈ Finset.Icc 1 (2 * (H * H) / Q / k),
        ((k * Q + n).divisors.card + (k * Q - n).divisors.card) * n.divisors.card := by
  let K := 2 * (H * H) / Q
  have hsub : F ⊆ fullCover Q H := by
    intro r hr
    obtain ⟨hu, hw, hd, hi⟩ := hF r hr
    exact mem_fullCover hQ hu hw hd hi
  calc
    F.card ≤ (fullCover Q H).card := Finset.card_le_card hsub
    _ ≤ ∑ flags : Bool × Bool × Bool, ((collisionCover Q K).image (restore flags)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _flags : Bool × Bool × Bool, (collisionCover Q K).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = 8 * (collisionCover Q K).card := by simp
    _ ≤ _ := Nat.mul_le_mul_left 8 (collisionCover_card_le Q K)

end Dedekind.Collision
