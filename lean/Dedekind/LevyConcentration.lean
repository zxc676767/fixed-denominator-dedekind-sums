import Dedekind.LevyVariance
import Dedekind.LevyWord

/-! # Lévy concentration for the Lebesgue lengths of actual continued-fraction words -/

open Finset Filter
open scoped Topology
namespace Dedekind.Levy

open Gauss Continuant
noncomputable section

/-- A square-moment inequality on the genuine Gauss branch tree. Any finite
alphabet may be retained, with the same bound as the full transition. -/
theorem path_second (N m : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) (s : ℝ) :
    ∑ w ∈ digitWords N m, wordMass x w*(s+pathReward x w-m*center-correction m x)^2 ≤
      s^2 + varianceBound*m := by
  induction m generalizing x s with
  | zero =>
    have hne : (1:ℝ)+x ≠ 0 := by linarith [hx.1]
    simp [digitWords, wordMass, wordEndpoints, pathReward, correction, hne]
  | succ m ih =>
    rw [sum_digitWords_cons]
    calc
      _ = ∑ n ∈ range N, weight n x *
          ∑ w ∈ digitWords N m, wordMass (branch n x) w *
            ((s+increment m n x)+pathReward (branch n x) w-m*center-correction m (branch n x))^2 := by
        apply sum_congr rfl
        intro n _
        rw [mul_sum]
        apply sum_congr rfl
        intro w hw
        have hp : ∀ b ∈ w, 0 < b := fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1
        rw [wordMass_cons n w hp hx, mul_assoc]
        congr 2
        simp [pathReward, increment, branch, den]
        ring
      _ ≤ ∑ n ∈ range N, weight n x*((s+increment m n x)^2+varianceBound*m) :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
          (ih (branch_mem n hx.1) (s+increment m n x)) (weight_nonneg n hx.1)
      _ ≤ s^2 + varianceBound + varianceBound*m :=
        shifted_square N m hx s _ (mul_nonneg varianceBound_nonneg (Nat.cast_nonneg _))
      _ = _ := by push_cast; ring

/-- Uniform bound on the second moment of `log K - m χ` for any finite family
of positive length-`m` words, using their exact Lebesgue cylinder lengths. -/
theorem continuant_second (m : ℕ) (S : Finset (List ℕ))
    (hlen : ∀ w ∈ S, w.length = m) (hpos : ∀ w ∈ S, ∀ b ∈ w, 0 < b) :
    ∑ w ∈ S, wordMass 0 w*(Real.log (K w)-m*center)^2 ≤
      correctorBound^2 + varianceBound*m := by
  classical
  let N := S.sup (fun w => w.toFinset.sup id)
  have sub : S ⊆ digitWords N m := by
    intro w hw
    apply (mem_digitWords N m w).mpr
    refine ⟨hlen w hw,fun b hb => ⟨hpos w hw b hb,?_⟩⟩
    exact (Finset.le_sup (f:=id) (List.mem_toFinset.mpr hb)).trans
      (Finset.le_sup (f:=fun w : List ℕ => w.toFinset.sup id) hw)
  have h0 : (0:ℝ) ∈ Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hsquare := path_second N m h0 (correction m 0)
  calc
    _ = ∑ w ∈ S, wordMass 0 w *
        (correction m 0+pathReward 0 w-m*center-correction m 0)^2 := by
      apply sum_congr rfl
      intro w hw
      rw [pathReward_zero w (hpos w hw)]
      ring
    _ ≤ ∑ w ∈ digitWords N m, wordMass 0 w *
        (correction m 0+pathReward 0 w-m*center-correction m 0)^2 := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro w hw _
      exact mul_nonneg (positive_wordMass h0 w
        (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)) (sq_nonneg _)
    _ ≤ (correction m 0)^2 + varianceBound*m := hsquare
    _ ≤ _ := by
      have hf := correction_abs m h0
      apply add_le_add_right _ _
      calc
        _ = |correction m 0|^2 := (sq_abs _).symm
        _ ≤ _ := by gcongr

theorem finite_deviation_bound (m : ℕ) (S : Finset (List ℕ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hl : ∀ w ∈ S, w.length = m) (hp : ∀ w ∈ S, ∀ b ∈ w, 0 < b)
    (he : ∀ w ∈ S, ε*m ≤ |Real.log (K w)-m*center|) :
    (∑ w ∈ S, wordMass 0 w)*(ε*m)^2 ≤ correctorBound^2+varianceBound*m := by
  calc
    _ = ∑ w ∈ S, wordMass 0 w*(ε*m)^2 := by rw [sum_mul]
    _ ≤ ∑ w ∈ S, wordMass 0 w*(Real.log (K w)-m*center)^2 := by
      apply sum_le_sum
      intro w hw
      apply mul_le_mul_of_nonneg_left _ (positive_wordMass (by simp [Gauss.unitInterval]) w (hp w hw))
      calc
        _ ≤ |Real.log (K w)-m*center|^2 := by gcongr; exact he w hw
        _ = _ := sq_abs _
    _ ≤ _ := continuant_second m S hl hp

/-- Weak law of large numbers for the true continuant in arbitrary finite
sets of real cylinders, centered at the stationary logarithmic reward. -/
theorem continuant_concentration_center {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ S : Finset (List ℕ),
      (∀ w ∈ S, w.length = m) → (∀ w ∈ S, ∀ b ∈ w, 0 < b) →
      (∀ w ∈ S, ε*m ≤ |Real.log (K w)-m*center|) →
      ∑ w ∈ S, wordMass 0 w ≤ η := by
  have hlarge : ∀ᶠ m : ℕ in atTop, (correctorBound^2+varianceBound)/(ε^2*η) ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlarge,eventually_ge_atTop 1] with m hm hm1
  intro S hl hp he
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0:ℝ) < m := by linarith
  have hconst := (div_le_iff₀ (by positivity : 0 < ε^2*η)).mp hm
  have hbound : correctorBound^2+varianceBound*m ≤ η*(ε*m)^2 := by
    calc
      _ ≤ (correctorBound^2+varianceBound)*m := by
        nlinarith [mul_nonneg (sq_nonneg correctorBound) (sub_nonneg.mpr hm')]
      _ ≤ ((m:ℝ)*(ε^2*η))*m := mul_le_mul_of_nonneg_right hconst hmpos.le
      _ = _ := by ring
  apply le_of_mul_le_mul_right (a := (ε*(m:ℝ))^2) _ (by positivity)
  exact (finite_deviation_bound m S hε.le hl hp he).trans hbound

/-- All positive words with a relative deviation of at least `ε` from the
proposed exponential denominator growth rate `c`. -/
abbrev DeviatingWord (m : ℕ) (c ε : ℝ) :=
  {w : List ℕ // w.length = m ∧ (∀ b ∈ w, 0 < b) ∧ ε*m ≤ |Real.log (K w)-m*c|}

def deviationMass (m : ℕ) (c ε : ℝ) : ℝ :=
  ∑' w : DeviatingWord m c ε, wordMass 0 w.val

/-- A uniform estimate on finite families also controls the entire countable
family of real prefix cylinders. -/
private theorem deviationMass_le {m : ℕ} {c ε η : ℝ}
    (h : ∀ S : Finset (List ℕ), (∀ w ∈ S, w.length = m) →
      (∀ w ∈ S, ∀ b ∈ w, 0 < b) → (∀ w ∈ S, ε*m ≤ |Real.log (K w)-m*c|) →
      ∑ w ∈ S, wordMass 0 w ≤ η) : deviationMass m c ε ≤ η := by
  let e : DeviatingWord m c ε ↪ List ℕ := Function.Embedding.subtype _
  have hsum (S : Finset (DeviatingWord m c ε)) : ∑ w ∈ S, wordMass 0 w.val ≤ η := by
    have hg (w : List ℕ) (hw : w ∈ S.map e) :
        w.length = m ∧ (∀ b ∈ w, 0 < b) ∧ ε*m ≤ |Real.log (K w)-m*c| := by
      obtain ⟨v,_,rfl⟩ := mem_map.mp hw
      exact v.property
    calc
      _ = ∑ w ∈ S.map e, wordMass 0 w := (sum_map S e _).symm
      _ ≤ _ := h _ (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2.1)
        (fun w hw => (hg w hw).2.2)
  have hpos (w : DeviatingWord m c ε) : 0 ≤ wordMass 0 w.val :=
    positive_wordMass (by simp [Gauss.unitInterval]) _ w.property.2.1
  exact (summable_of_sum_le hpos hsum).tsum_le_of_sum_le hsum

/-- Explicit Chebyshev estimate for the entire countable family. -/
theorem deviationMass_rate {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    deviationMass m center ε ≤ (correctorBound^2+varianceBound*m)/(ε*m)^2 := by
  apply deviationMass_le
  intro S hl hp he
  apply (le_div_iff₀ (by positivity : 0 < (ε*(m:ℝ))^2)).mpr
  exact finite_deviation_bound m S hε.le hl hp he

theorem deviationMass_tendsto_center {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => deviationMass m center ε) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [continuant_concentration_center hε (half_pos hη)] with m hm
  have hp : 0 ≤ deviationMass m center ε := tsum_nonneg
    (fun w => positive_wordMass (by simp [Gauss.unitInterval]) _ w.property.2.1)
  simpa [Real.dist_eq, abs_of_nonneg hp] using (deviationMass_le hm).trans_lt (half_lt_self hη)

end
end Dedekind.Levy
