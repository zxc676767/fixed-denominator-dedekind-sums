import Dedekind.Basic
import Dedekind.Digits

/-! Finite transfer and the asymptotic implication for the manuscript's first moment.
The three analytic estimates are explicit theorem arguments. -/

open scoped BigOperators
open Finset Filter

namespace Dedekind

theorem units_nonempty {N : ℕ} (hN : 2 ≤ N) : (units N).Nonempty := by
  exact ⟨1, by simp [units, show 1 < N by omega]⟩

theorem average_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ a ∈ units N, f a ≤ g a) :
    average N f ≤ average N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem average_const {N : ℕ} (hN : 2 ≤ N) (c : ℝ) : average N (fun _ => c) = c := by
  have hn : ((units N).card : ℝ) ≠ 0 := by exact_mod_cast (units_nonempty hN).card_pos.ne'
  simp [average, nsmul_eq_mul, hn]

theorem average_add (N : ℕ) (f g : ℕ → ℝ) :
    average N (fun a => f a + g a) = average N f + average N g := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_sub (N : ℕ) (f g : ℕ → ℝ) :
    average N (fun a => f a - g a) = average N f - average N g := by
  simp [average, Finset.sum_sub_distrib, sub_div]

theorem average_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    average N (fun a => c * f a) = c * average N f := by
  simp only [average, ← Finset.mul_sum]
  ring

noncomputable def totalAt (a N : ℕ) : ℝ := (digitTotal (digits a N) : ℝ)
noncomputable def trimAt (a N : ℕ) : ℝ := totalAt a N - (digitMax (digits a N) : ℝ)
noncomputable def meanAbs (N : ℕ) : ℝ := average N (fun a => |normalizedSum a N|)
noncomputable def logN (N : ℕ) : ℝ := Real.log (N : ℝ)
noncomputable def scale (N : ℕ) : ℝ := logN N * Real.log (logN N)
noncomputable def principal (N : ℕ) : ℝ := (6 / Real.pi^2) * logN N ^ 2
noncomputable def beta : ℝ := 12 / Real.pi^2

/-- The typical sample has large ordinary digit sum and small Dedekind sum. -/
noncomputable def goodWeight (N : ℕ) (s : ℝ) : ℝ :=
  average N (fun a => if (beta-s)*scale N ≤ totalAt a N ∧
    |normalizedSum a N| ≤ s*scale N then 1 else 0)

/-- Barkan–Hickerson–Knuth, in the bounded-error form used in the manuscript. -/
def AlternationBound : Prop :=
  ∀ N a, 2 ≤ N → a ∈ units N →
    |normalizedSum a N - (alternating (digits a N) : ℝ)| ≤ 5

private theorem point_bounds (h : AlternationBound) {N a : ℕ} (hN : 2 ≤ N)
    (ha : a ∈ units N) :
    -5 ≤ totalAt a N - |normalizedSum a N| ∧
    totalAt a N - |normalizedSum a N| ≤ 2 * trimAt a N + 5 := by
  simpa [totalAt, trimAt] using abs_near_alternating (digits a N) (h N a hN ha)

theorem trimmed_mean_upper (h : AlternationBound) {N : ℕ} (hN : 2 ≤ N) :
    average N (fun a => totalAt a N) - meanAbs N ≤
      2 * average N (fun a => trimAt a N) + 5 := by
  have hh := average_mono (N := N)
    (f := fun a => totalAt a N - |normalizedSum a N|)
    (g := fun a => 2 * trimAt a N + 5)
    (fun a ha => (point_bounds h hN ha).2)
  simpa only [average_add, average_sub, average_mul, average_const hN, meanAbs] using hh

theorem good_sample_lower (h : AlternationBound) {N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    ((beta-2*s)*scale N) * goodWeight N s ≤
      average N (fun a => totalAt a N) - meanAbs N + 5 := by
  let ind : ℕ → ℝ := fun a => if (beta-s)*scale N ≤ totalAt a N ∧
    |normalizedSum a N| ≤ s*scale N then 1 else 0
  have hrow : ∀ a ∈ units N, ((beta-2*s)*scale N) * ind a ≤
        totalAt a N - |normalizedSum a N| + 5 := by
    intro a ha
    dsimp [ind]
    split_ifs with he
    · rcases he with ⟨h₁,h₂⟩
      nlinarith
    · have hh := (point_bounds h hN ha).1
      linarith
  simpa only [average_add, average_sub, average_mul, average_const hN, meanAbs,
    goodWeight, ind] using average_mono hrow

theorem logN_tendsto : Tendsto logN atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem negligible_linear (K : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N in atTop, K * logN N + 5 ≤ s * scale N := by
  filter_upwards [logN_tendsto.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp logN_tendsto).eventually_ge_atTop ((|K|+5)/s)] with N hn hl
  have h1 : |K| + 5 ≤ s * Real.log (logN N) := by
    simpa [Function.comp_def, mul_comm] using (div_le_iff₀ hs).mp hl
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ logN N by linarith)
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self K) (show 0 ≤ logN N by linarith)
  unfold scale
  nlinarith

/-- The precise meaning of the paper's lower `(12/π²-o(1))` and its uniform upper bound. -/
def FirstMomentClaim : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    (beta-ε)*scale N ≤ principal N - meanAbs N ∧
    principal N - meanAbs N ≤ C*scale N

/-- (1) from the stated literature inputs and the trimmed-sum estimate (12).
This declaration does not assert that its hypotheses have been formalized. -/
theorem firstMoment_of_estimates (hbhk : AlternationBound)
    (panov : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N in atTop,
      |average N (fun a => totalAt a N) - principal N| ≤ A * logN N)
    (trimmed : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop,
      average N (fun a => trimAt a N) ≤ K * scale N)
    (typical : ∀ s : ℝ, 0 < s → Tendsto (fun N => goodWeight N s) atTop (nhds 1)) :
    FirstMomentClaim := by
  obtain ⟨A, hA, hp⟩ := panov
  obtain ⟨K, hK, ht⟩ := trimmed
  refine ⟨2*K+1, by linarith, ?_⟩
  intro ε he
  have hb : 0 < beta := by unfold beta; positivity
  let s : ℝ := min (ε/8) (beta/8)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hse : s ≤ ε/8 := min_le_left _ _
  have hsb : s ≤ beta/8 := min_le_right _ _
  have hclose : 1 - s/beta < 1 := by have := div_pos hs hb; linarith
  have hprob := (typical s hs).eventually (lt_mem_nhds hclose)
  filter_upwards [eventually_ge_atTop 2, hp, ht, hprob,
    negligible_linear A hs, negligible_linear A one_pos,
    logN_tendsto.eventually_ge_atTop 1] with N hN hP hT hG hsmall hlarge hlog
  have hscale : 0 ≤ scale N := mul_nonneg (by linarith) (Real.log_nonneg hlog)
  have hB := (abs_le.mp hP)
  have hU := trimmed_mean_upper hbhk hN
  have hD := good_sample_lower hbhk hN s
  have hδ : 0 ≤ beta - 2*s := by linarith
  have hg : beta - 3*s ≤ (beta-2*s) * goodWeight N s := by
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hG) hδ
    have hsq : 0 ≤ 2*s^2/beta := by positivity
    have hid : (beta-2*s)*(1-s/beta) = beta-3*s+2*s^2/beta := by
      field_simp [hb.ne']; ring
    change 1 - s / beta < goodWeight N s at hG
    linarith
  have hg' := mul_le_mul_of_nonneg_right hg hscale
  have hef := mul_le_mul_of_nonneg_right (show 4*s ≤ ε by linarith) hscale
  constructor <;> nlinarith [hB.1,hB.2]

end Dedekind
