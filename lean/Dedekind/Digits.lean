import Mathlib

/-!
# Euclidean digits, alternating sums and threshold counts

For a proper positive rational `a / N`, `digits a N` lists the successive
quotients in Euclid's algorithm, starting with `N / a`. The final exact division
is retained. All definitions are total, including at zero.
-/

namespace Dedekind

/-- Euclidean quotients of `(N, a)`. A zero divisor ends the algorithm. -/
def digits (a N : ℕ) : List ℕ :=
  if _ha : a = 0 then [] else N / a :: digits (N % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _ha)

@[simp] theorem digits_zero (N : ℕ) : digits 0 N = [] := by
  rw [digits]
  simp

theorem digits_step {a N : ℕ} (ha : a ≠ 0) :
    digits a N = N / a :: digits (N % a) a := by
  rw [digits]
  simp [ha]

def digitTotal : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + digitTotal bs

def digitMax : List ℕ → ℕ
  | [] => 0
  | b :: bs => max b (digitMax bs)

/-- Number of digits at least `t`, with multiplicity. -/
def digitCount : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, t => (if t ≤ b then 1 else 0) + digitCount bs t

/-- Signed alternating sum, with positive first summand. -/
def alternating : List ℕ → ℤ
  | [] => 0
  | b :: bs => (b : ℤ) - alternating bs

theorem digitMax_digits_le {a N : ℕ} (h : a ≤ N) : digitMax (digits a N) ≤ N := by
  induction a using Nat.strong_induction_on generalizing N with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha, digitMax]
    · have hr := Nat.mod_lt N (Nat.pos_of_ne_zero ha)
      rw [digits_step ha]
      exact max_le (Nat.div_le_self _ _) ((ih _ hr hr.le).trans h)

/-- For proper positive inputs every digit is positive and the final digit is at least two. -/
theorem digits_canonical {a N : ℕ} (ha : 0 < a) (hN : a < N) :
    (∀ b ∈ digits a N, 0 < b) ∧
    ∃ firstDigits last, digits a N = firstDigits ++ [last] ∧ 2 ≤ last := by
  induction a using Nat.strong_induction_on generalizing N with
  | h a ih =>
    have hb : 0 < N / a := Nat.div_pos hN.le ha
    have hr := Nat.mod_lt N ha
    rw [digits_step ha.ne']
    by_cases hz : N % a = 0
    · simp only [hz, digits_zero]
      have hmul := Nat.mod_add_div N a
      rw [hz, Nat.zero_add] at hmul
      have hlast : 2 ≤ N / a := by
        by_contra! hsmall
        have hle : N / a ≤ 1 := by omega
        have hle' := Nat.mul_le_mul_left a hle
        rw [Nat.mul_one, hmul] at hle'
        omega
      exact ⟨by simpa using hb, [], N / a, rfl, hlast⟩
    · obtain ⟨hpos, firstDigits, last, he, hlast⟩ := ih _ hr (Nat.pos_of_ne_zero hz) hr
      constructor
      · intro b hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hb
        · exact hpos _ hmem
      · exact ⟨N / a :: firstDigits, last, by simp [he], hlast⟩

private theorem sum_digit_indicator (b bound : ℕ) (h : b ≤ bound) :
    (∑ t ∈ Finset.range bound, if t + 1 ≤ b then (1 : ℕ) else 0) = b := by
  have he : (Finset.range bound).filter (fun t => t + 1 ≤ b) = Finset.range b := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ _t ∈ (Finset.range bound).filter (fun t => t + 1 ≤ b), (1 : ℕ) := by
      rw [Finset.sum_filter]
    _ = b := by simp [he]

theorem digitTotal_layers (bs : List ℕ) {bound : ℕ} (h : digitMax bs ≤ bound) :
    (∑ t ∈ Finset.range bound, digitCount bs (t + 1)) = digitTotal bs := by
  induction bs with
  | nil => simp [digitCount, digitTotal]
  | cons b bs ih =>
    have hb := (le_max_left b (digitMax bs)).trans h
    have hbs := (le_max_right b (digitMax bs)).trans h
    simp only [digitCount, digitTotal, Finset.sum_add_distrib]
    rw [sum_digit_indicator _ _ hb, ih hbs]

theorem digitCount_pos_iff (bs : List ℕ) {t : ℕ} (ht : 0 < t) :
    0 < digitCount bs t ↔ t ≤ digitMax bs := by
  induction bs with
  | nil => simp [digitCount, digitMax, Nat.not_le_of_gt ht]
  | cons b bs ih =>
    simp only [digitCount, digitMax, le_max_iff]
    by_cases h : t ≤ b
    · simp [h]
    · simp [h, ih]

/-- Layer-cake identity for the sum after discarding one largest digit, including ties. -/
theorem trimmed_layers (bs : List ℕ) {bound : ℕ} (h : digitMax bs ≤ bound) :
    digitTotal bs - digitMax bs =
      ∑ t ∈ Finset.range bound, (digitCount bs (t + 1) - 1) := by
  have hsplit : (∑ t ∈ Finset.range bound, digitCount bs (t + 1)) =
      (∑ t ∈ Finset.range bound, if t + 1 ≤ digitMax bs then (1 : ℕ) else 0) +
      ∑ t ∈ Finset.range bound, (digitCount bs (t + 1) - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have ht := digitCount_pos_iff bs (t := t + 1) (by omega)
    split <;> omega
  rw [digitTotal_layers bs h, sum_digit_indicator _ _ h] at hsplit
  omega

theorem digits_trimmed_layers {a N : ℕ} (h : a ≤ N) :
    digitTotal (digits a N) - digitMax (digits a N) =
      ∑ t ∈ Finset.range N, (digitCount (digits a N) (t + 1) - 1) :=
  trimmed_layers _ (digitMax_digits_le h)

theorem abs_alternating_le (bs : List ℕ) : |alternating bs| ≤ (digitTotal bs : ℤ) := by
  induction bs with
  | nil => simp [alternating, digitTotal]
  | cons b bs ih =>
    rw [abs_le] at ih ⊢
    simp only [alternating, digitTotal, Nat.cast_add]
    omega

theorem twice_digitMax_le (bs : List ℕ) :
    2 * (digitMax bs : ℤ) ≤ (digitTotal bs : ℤ) + |alternating bs| := by
  induction bs with
  | nil => simp [digitMax, digitTotal, alternating]
  | cons b bs ih =>
    simp only [digitMax, digitTotal, Nat.cast_add, alternating]
    have hlo := le_abs_self ((b : ℤ) - alternating bs)
    have hhi := neg_le_abs ((b : ℤ) - alternating bs)
    by_cases h : b ≤ digitMax bs
    · rw [max_eq_right h]
      have hmove : |alternating bs| ≤ (b : ℤ) + |(b : ℤ) - alternating bs| := by
        rw [abs_le]
        omega
      omega
    · rw [max_eq_left (by omega : digitMax bs ≤ b)]
      have hs := (abs_le.mp (abs_alternating_le bs)).2
      omega

/-- The finite signed estimate in (2) applies to every statistic within a given
distance of the alternating sum. The arithmetic input supplies that distance. -/
theorem abs_near_alternating (bs : List ℕ) {s c : ℝ}
    (hc : |s - (alternating bs : ℝ)| ≤ c) :
    -c ≤ (digitTotal bs : ℝ) - |s| ∧
      (digitTotal bs : ℝ) - |s| ≤ 2 * ((digitTotal bs : ℝ) - (digitMax bs : ℝ)) + c := by
  have hu : |(alternating bs : ℝ)| ≤ (digitTotal bs : ℝ) := by
    exact_mod_cast abs_alternating_le bs
  have hl : 2 * (digitMax bs : ℝ) ≤ (digitTotal bs : ℝ) + |(alternating bs : ℝ)| := by
    exact_mod_cast twice_digitMax_le bs
  have hdist := abs_abs_sub_abs_le_abs_sub s (alternating bs : ℝ)
  obtain ⟨h1, h2⟩ := abs_le.mp (hdist.trans hc)
  constructor <;> linarith

/-- A digit and its preceding convergent `numerator / denominator`. The residual
is the absolute value of the lattice coordinate `a * denominator - N * numerator`. -/
structure DigitMark where
  quotient : ℕ
  denominator : ℕ
  numerator : ℕ
  residual : ℕ
  deriving DecidableEq, Repr

private def marksAux (small large u prev p prevP : ℕ) : List DigitMark :=
  if _hs : small = 0 then [] else
    let b := large / small
    ⟨b, u, p, small⟩ :: marksAux (large % small) small (b*u + prev) u (b*p + prevP) p
termination_by small
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hs)

private theorem marks_step {small large u prev p prevP : ℕ} (hs : small ≠ 0) :
    marksAux small large u prev p prevP =
    ⟨large / small, u, p, small⟩ :: marksAux (large % small) small
      ((large / small)*u + prev) u ((large / small)*p + prevP) p := by
  rw [marksAux]
  simp [hs]

/-- Start convergents at `0 / 1`, with the formal predecessor `1 / 0`. -/
def digitMarks (a N : ℕ) : List DigitMark := marksAux a N 1 0 0 1

private theorem marksAux_map (small large u prev p prevP : ℕ) :
    (marksAux small large u prev p prevP).map DigitMark.quotient = digits small large := by
  by_cases hs : small = 0
  · subst small
    rw [marksAux]
    simp
  · rw [marks_step hs, digits_step hs, List.map_cons]
    exact congrArg (List.cons (large / small)) (marksAux_map _ _ _ _ _ _)
termination_by small
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hs)

theorem digitMarks_quotients (a N : ℕ) : (digitMarks a N).map DigitMark.quotient = digits a N :=
  marksAux_map _ _ _ _ _ _

/-- The two inequalities are the integer form of `b ≤ N/(u |v|) < b+2`. -/
def DigitMark.Valid (m : DigitMark) (a N : ℕ) : Prop :=
  0 < m.denominator ∧ 0 < m.residual ∧
  |(a : ℤ) * m.denominator - (N : ℤ) * m.numerator| = (m.residual : ℤ) ∧
  m.quotient * m.denominator * m.residual ≤ N ∧
  N < (m.quotient + 2) * m.denominator * m.residual

private theorem marksAux_valid (a N small large u prev p prevP : ℕ) (sign : ℤ)
    (hsgn : |sign| = 1) (hs : small ≤ large) (hu : 0 < u) (hp : prev ≤ u)
    (hN : N = u * large + prev * small)
    (hv : (a : ℤ)*u - (N : ℤ)*p = sign * small)
    (hvPrev : (a : ℤ)*prev - (N : ℤ)*prevP = -sign * large) :
    ∀ m ∈ marksAux small large u prev p prevP, m.Valid a N := by
  by_cases hz : small = 0
  · subst small
    rw [marksAux]
    simp
  · let b := large / small
    let r := large % small
    have hsmall := Nat.pos_of_ne_zero hz
    have hb : 1 ≤ b := Nat.div_pos hs hsmall
    have hr : r < small := Nat.mod_lt _ hsmall
    have he : r + small*b = large := Nat.mod_add_div _ _
    have hu' : u ≤ b*u + prev := by
      have hle := Nat.mul_le_mul_right u hb
      simp only [Nat.one_mul] at hle
      omega
    have hN' : N = (b*u + prev)*small + u*r := by
      calc
        N = u*(r + small*b) + prev*small := by rw [he, hN]
        _ = _ := by ring
    intro m hm
    rw [marks_step hz] at hm
    rcases List.mem_cons.mp hm with h | h
    · subst m
      change 0 < u ∧ 0 < small ∧ |(a : ℤ)*u - (N : ℤ)*p| = (small : ℤ) ∧
        b*u*small ≤ N ∧ N < (b+2)*u*small
      refine ⟨hu, hsmall, ?_, ?_, ?_⟩
      · rw [hv, abs_mul, hsgn]
        simp
      · nlinarith [hN']
      · have h1 := Nat.mul_lt_mul_of_pos_left hr hu
        have h2 := Nat.mul_le_mul_right small hp
        nlinarith [hN']
    · have heZ : (r : ℤ) + (small : ℤ)*b = large := by exact_mod_cast he
      have hv' : (a : ℤ)*((b*u+prev : ℕ) : ℤ) - (N : ℤ)*((b*p+prevP : ℕ) : ℤ)
          = -sign * r := by
        push_cast
        calc
          _ = (b : ℤ) * ((a : ℤ)*u - (N : ℤ)*p) +
              ((a : ℤ)*prev - (N : ℤ)*prevP) := by ring
          _ = _ := by rw [hv, hvPrev, ← heZ]; ring
      exact marksAux_valid a N r small (b*u+prev) u (b*p+prevP) p (-sign)
        (by simpa using hsgn) hr.le (hu.trans_le hu') hu' hN' hv' (by simpa using hv) m h
termination_by small
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hz)

theorem digitMarks_valid {a N : ℕ} (h : a ≤ N) {m : DigitMark}
    (hm : m ∈ digitMarks a N) : m.Valid a N :=
  marksAux_valid a N a N 1 0 0 1 1 (by norm_num) h (by decide) (by decide)
    (by simp) (by simp) (by simp) m hm

private theorem marksAux_order (small large u prev p prevP : ℕ) (hs : small ≤ large) :
    (∀ m ∈ marksAux small large u prev p prevP, m.residual ≤ small ∧ u ≤ m.denominator) ∧
    (marksAux small large u prev p prevP).Pairwise
      (fun m n => n.residual < m.residual ∧ m.denominator ≤ n.denominator) := by
  by_cases hz : small = 0
  · subst small
    rw [marksAux]
    simp
  · let b := large / small
    let r := large % small
    have hr : r < small := Nat.mod_lt _ (Nat.pos_of_ne_zero hz)
    have hb : 1 ≤ b := Nat.div_pos hs (Nat.pos_of_ne_zero hz)
    have hu' : u ≤ b*u + prev := by
      have hle := Nat.mul_le_mul_right u hb
      simp only [Nat.one_mul] at hle
      omega
    obtain ⟨hrest, hpairs⟩ := marksAux_order r small (b*u+prev) u (b*p+prevP) p hr.le
    rw [marks_step hz]
    constructor
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨hmr, hmu⟩ := hrest m hm
        exact ⟨hmr.trans hr.le, hu'.trans hmu⟩
    · refine List.pairwise_cons.mpr ⟨?_, hpairs⟩
      intro m hm
      obtain ⟨hmr, hmu⟩ := hrest m hm
      exact ⟨hmr.trans_lt hr, hu'.trans hmu⟩
termination_by small
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hz)

/-- Distinct digit positions yield linearly independent signed lattice vectors.
The absolute residual decreases strictly while the denominator is nondecreasing. -/
theorem digitMarks_independent {a N : ℕ} (h : a ≤ N) :
    (digitMarks a N).Pairwise (fun m n =>
      (m.denominator : ℤ) * ((a : ℤ)*n.denominator - (N : ℤ)*n.numerator) ≠
      (n.denominator : ℤ) * ((a : ℤ)*m.denominator - (N : ℤ)*m.numerator)) := by
  have hpairs := (marksAux_order a N 1 0 0 1 h).2
  refine List.Pairwise.imp_of_mem ?_ hpairs
  intro m n hm hn ho he
  have vm := digitMarks_valid h hm
  have vn := digitMarks_valid h hn
  have hlt : m.denominator * n.residual < n.denominator * m.residual :=
    (Nat.mul_lt_mul_of_pos_left ho.1 vm.1).trans_le (Nat.mul_le_mul_right _ ho.2)
  have hab := congrArg (fun z : ℤ => |z|) he
  have hm0 : 0 ≤ (m.denominator : ℤ) := by positivity
  have hn0 : 0 ≤ (n.denominator : ℤ) := by positivity
  simp only [abs_mul, abs_of_nonneg hm0, abs_of_nonneg hn0, vm.2.2.1, vn.2.2.1] at hab
  exact (ne_of_lt (by exact_mod_cast hlt :
    (m.denominator : ℤ) * n.residual < (n.denominator : ℤ) * m.residual)) hab

end Dedekind
