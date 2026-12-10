import Dedekind.Basic

/-! Deterministic central-window bounds and finite-population second-moment transfer. -/

open scoped BigOperators Topology
open Filter

namespace Dedekind

/-- Suppose the ordered positions `i 0, …, i (k+1)` mark digits whose steps
meet a denominator window. The first step reaches `Q`, the last starts by
`U`, and each of the `k` intervening large digits multiplies its incoming
denominator by at least `T`. The recurrence for continued-fraction
denominators gives `hrec` by dropping the preceding nonnegative term. -/
theorem middle_large_digit_growth {q b i : ℕ → ℕ} {k Q U T : ℕ}
    (hq : Monotone q) (hi : ∀ j ≤ k, i j < i (j + 1))
    (hrec : ∀ j, b j * q j ≤ q (j + 1))
    (hlarge : ∀ j, 1 ≤ j → j ≤ k → T ≤ b (i j))
    (hleft : Q ≤ q (i 0 + 1)) (hright : q (i (k + 1)) ≤ U) :
    Q * T ^ k ≤ U := by
  have hjump (j : ℕ) (hj : j ≤ k) : q (i j + 1) ≤ q (i (j + 1)) :=
    hq (Nat.succ_le_of_lt (hi j hj))
  have hchain (n : ℕ) : n ≤ k → Q * T ^ n ≤ q (i (n + 1)) := by
    induction n with
    | zero =>
      intro _
      simpa using hleft.trans (hjump 0 (Nat.zero_le k))
    | succ n ih =>
      intro hn
      calc
        Q * T ^ (n + 1) = T * (Q * T ^ n) := by ring
        _ ≤ T * q (i (n + 1)) := Nat.mul_le_mul_left T (ih (by omega))
        _ ≤ b (i (n + 1)) * q (i (n + 1)) :=
          Nat.mul_le_mul_right _ (hlarge (n + 1) (by omega) hn)
        _ ≤ q (i (n + 1) + 1) := hrec _
        _ ≤ q (i ((n + 1) + 1)) := hjump _ hn
  exact (hchain k le_rfl).trans hright

/-- A window with `U < Q*T^(cap+1)` admits at most `cap+2` marks, including
the two possible boundary crossings. The positions above are indexed from 0. -/
theorem middle_large_digit_count_le {q b i : ℕ → ℕ} {k Q U T cap : ℕ}
    (hq : Monotone q) (hi : ∀ j ≤ k, i j < i (j + 1))
    (hrec : ∀ j, b j * q j ≤ q (j + 1))
    (hlarge : ∀ j, 1 ≤ j → j ≤ k → T ≤ b (i j))
    (hleft : Q ≤ q (i 0 + 1)) (hright : q (i (k + 1)) ≤ U)
    (hT : 0 < T) (hcap : U < Q * T ^ (cap + 1)) :
    k + 2 ≤ cap + 2 := by
  have h := middle_large_digit_growth hq hi hrec hlarge hleft hright
  by_contra! htoo
  have hexp : cap + 1 ≤ k := by omega
  have hpow := Nat.pow_le_pow_right hT hexp
  exact (not_le_of_gt hcap) ((Nat.mul_le_mul_left Q hpow).trans h)

/-- Falling second factorial of a nonnegative integral count. -/
def fallingTwo (n : ℕ) : ℕ := n * (n - 1)

/-- Finite-population moment transfer. Divide by `s.card^2` to see that
the squared error in the factorial second moment is bounded by the full
fourth moment times the fraction of samples on which the count changed. -/
theorem factorial_second_error_sq_le {Ω : Type*} (s : Finset Ω) (full kept : Ω → ℕ)
    (hsub : ∀ x ∈ s, kept x ≤ full x) :
    (∑ x ∈ s, (fallingTwo (full x) - fallingTwo (kept x))) ^ 2 ≤
      (s.filter (fun x => kept x < full x)).card * ∑ x ∈ s, full x ^ 4 := by
  classical
  let bad := s.filter (fun x => kept x < full x)
  let loss (x : Ω) := fallingTwo (full x) - fallingTwo (kept x)
  have inc : bad ⊆ s := Finset.filter_subset _ _
  have hsum : (∑ x ∈ s, loss x) = ∑ x ∈ bad, loss x := by
    symm
    apply Finset.sum_subset inc
    intro x hx hout
    have hn : ¬kept x < full x := fun h => hout (Finset.mem_filter.mpr ⟨hx, h⟩)
    have he := Nat.le_antisymm (hsub x hx) (Nat.le_of_not_gt hn)
    simp [loss, he]
  have hpoint (x : Ω) : loss x ^ 2 ≤ full x ^ 4 := by
    have hle : loss x ≤ full x ^ 2 := calc
      _ ≤ fallingTwo (full x) := Nat.sub_le _ _
      _ ≤ full x ^ 2 := by
        unfold fallingTwo
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc
      _ ≤ (full x ^ 2) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = _ := by ring
  change (∑ x ∈ s, loss x) ^ 2 ≤ bad.card * ∑ x ∈ s, full x ^ 4
  rw [hsum]
  calc
    _ ≤ bad.card * ∑ x ∈ bad, loss x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ bad.card * ∑ x ∈ bad, full x ^ 4 :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => hpoint x)
    _ ≤ bad.card * ∑ x ∈ s, full x ^ 4 :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset inc)

/-- The real-valued limit step after a uniform fourth-moment bound and a
vanishing omitted-event probability have been supplied. -/
theorem factorial_second_limit_of_omission {full kept prob : ℕ → ℝ} {K L : ℝ}
    (hkept : Tendsto kept atTop (𝓝 L)) (hp : Tendsto prob atTop (𝓝 0))
    (herr : ∀ n, |full n - kept n| ^ 2 ≤ K * prob n) :
    Tendsto full atTop (𝓝 L) := by
  have hsqrt : Tendsto (fun n => Real.sqrt (K * prob n)) atTop (𝓝 0) := by
    simpa using (hp.const_mul K).sqrt
  have hdiff : Tendsto (fun n => full n - kept n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero (fun n => abs_nonneg _) (fun n => Real.le_sqrt_of_sq_le (herr n)) hsqrt
  simpa using hdiff.add hkept

end Dedekind
