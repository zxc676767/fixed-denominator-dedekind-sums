import Dedekind.LevyWord

/-! # The weighted Gauss kernel on finite dictionaries of actual words -/

open Filter Finset
open scoped Topology
namespace Dedekind.StoppedPGF
open Gauss
noncomputable section

def mark (N : ℕ) (z : ℝ) (w : List ℕ) : ℝ := z ^ digitCount w (N+1)
def finitePGF (B N : ℕ) (z : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  ∑ w ∈ digitWords B m, mark N z w*wordMass r w

theorem mark_range (N : ℕ) {z : ℝ} (hz : z ∈ Gauss.unitInterval) (w : List ℕ) :
    mark N z w ∈ Gauss.unitInterval :=
  ⟨pow_nonneg hz.1 _,pow_le_one₀ hz.1 hz.2⟩

theorem mark_cons (N n : ℕ) (z : ℝ) (w : List ℕ) :
    mark N z ((n+1)::w) = (if n < N then 1 else z)*mark N z w := by
  by_cases h : n < N
  · simp [mark,digitCount,h,show ¬N+1≤n+1 by omega]
  · simp [mark,digitCount,h,show N+1≤n+1 by omega,pow_add]

theorem mark_antitone_prefix {v w : List ℕ} (hv : v <+: w) (N : ℕ) {z : ℝ}
    (hz : z ∈ Gauss.unitInterval) : mark N z w ≤ mark N z v := by
  obtain ⟨u,rfl⟩ := hv
  have ha (t : List ℕ) : digitCount (t++u) (N+1) = digitCount t (N+1)+digitCount u (N+1) := by
    induction t with
    | nil => simp [digitCount]
    | cons b t ih => cases h : decide (N+1≤b) <;> simp_all [digitCount,Nat.add_assoc]
  unfold mark
  rw [ha,pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hz.1 _) (pow_le_one₀ hz.1 hz.2)

theorem finitePGF_cons (B N m : ℕ) (z : ℝ) {r : ℝ} (hr : r ∈ Gauss.unitInterval) :
    finitePGF B N z (m+1) r =
      ∑ n ∈ range B, (if n<N then 1 else z)*weight n r*finitePGF B N z m (branch n r) := by
  unfold finitePGF
  rw [Levy.sum_digitWords_cons]
  apply sum_congr rfl
  intro n _
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [wordMass_cons n w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1) hr, mark_cons]
  ring

private theorem partial_error (B : ℕ) {r : ℝ} (hr : r ∈ Gauss.unitInterval) (f : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ f n) (hw : ∀ n, f n ≤ weight n r) :
    0 ≤ (∑' n, f n) - ∑ n ∈ range B, f n ∧
      (∑' n, f n) - ∑ n ∈ range B, f n ≤ 2/((B:ℝ)+1) := by
  have hf := Summable.of_nonneg_of_le hp hw (weights_hasSum hr.1).summable
  refine ⟨sub_nonneg.mpr (hf.sum_le_tsum _ fun n _ => hp n),?_⟩
  have hs := ((weights_hasSum hr.1).summable.sub hf).sum_le_tsum (range B)
    (fun n _ => sub_nonneg.mpr (hw n))
  rw [sum_sub_distrib, (weights_hasSum hr.1).summable.tsum_sub hf, (weights_hasSum hr.1).tsum_eq,
    sum_weights B hr.1] at hs
  have hden : (B:ℝ)+1 ≤ den B r := by unfold den; linarith [hr.1]
  have htail : tail B r ≤ 2/((B:ℝ)+1) := by
    unfold tail
    exact div_le_div₀ (by norm_num) (by linarith [hr.2]) (by positivity) hden
  linarith

/-- No digit above the auxiliary alphabet bound contributes more than its
probability. The estimate is uniform in the initial denominator ratio. -/
theorem finitePGF_error (B N m : ℕ) {z r : ℝ} (hz : z ∈ Gauss.unitInterval)
    (hr : r ∈ Gauss.unitInterval) :
    0 ≤ digitPGF N z m r-finitePGF B N z m r ∧
      digitPGF N z m r-finitePGF B N z m r ≤ (m:ℝ)*(2/((B:ℝ)+1)) := by
  induction m generalizing r with
  | zero =>
    have hne : 1+r ≠ 0 := by linarith [hr.1]
    simp [finitePGF,digitWords,mark,digitCount,wordMass,wordEndpoints,digitPGF,hne]
  | succ m ih =>
    let e := 2/((B:ℝ)+1)
    let a (n : ℕ) := (if n<N then (1:ℝ) else z)*weight n r
    let f (n : ℕ) := a n*digitPGF N z m (branch n r)
    have ha (n : ℕ) : 0≤a n ∧ a n≤weight n r := by
      by_cases ht : n<N
      · simpa [a,ht] using weight_nonneg n hr.1
      · simpa [a,ht] using And.intro (mul_nonneg hz.1 (weight_nonneg n hr.1))
          (mul_le_of_le_one_left (weight_nonneg n hr.1) hz.2)
    have hf (n : ℕ) : 0≤f n ∧ f n≤weight n r := by
      have hP := digitPGF_range N hz m (branch_mem n hr.1)
      exact ⟨mul_nonneg (ha n).1 hP.1,(mul_le_of_le_one_right (ha n).1 hP.2).trans (ha n).2⟩
    have htotal : digitPGF N z (m+1) r = ∑' n, f n := by
      unfold digitPGF
      rw [Function.iterate_succ_apply']
      exact markedStep_weighted N z (digitPGF_range N hz m) hr
    have hmissing := partial_error B hr f (fun n => (hf n).1) (fun n => (hf n).2)
    let d (n : ℕ) := digitPGF N z m (branch n r)-finitePGF B N z m (branch n r)
    have hd (n : ℕ) : 0 ≤ d n ∧ d n ≤ m*e := ih (branch_mem n hr.1)
    have hsum : ∑ n ∈ range B, a n ≤ 1 :=
      (sum_le_sum (fun n _ => (ha n).2)).trans ((weights_hasSum hr.1).summable.sum_le_tsum _
        (fun n _ => weight_nonneg n hr.1) |>.trans_eq (weights_hasSum hr.1).tsum_eq)
    have hdiff : digitPGF N z (m+1) r-finitePGF B N z (m+1) r =
        ((∑' n, f n) - ∑ n ∈ range B, f n) + ∑ n ∈ range B, a n*d n := by
      rw [htotal,finitePGF_cons _ _ _ _ hr]
      have he : ∑ n ∈ range B, a n*d n =
          (∑ n ∈ range B, f n) - ∑ n ∈ range B, a n*finitePGF B N z m (branch n r) := by
        rw [←sum_sub_distrib]
        apply sum_congr rfl
        intro n _
        simp [d,f,mul_sub]
      rw [he]
      change (∑' n, f n) - (∑ n ∈ range B, a n*finitePGF B N z m (branch n r)) = _
      ring
    have hsumd : 0≤∑ n ∈ range B, a n*d n := sum_nonneg (fun n _ => mul_nonneg (ha n).1 (hd n).1)
    have hsume : ∑ n ∈ range B, a n*d n ≤ m*e := calc
      _ ≤ ∑ n ∈ range B, a n*(m*e) := sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hd n).2 (ha n).1
      _ ≤ _ := by
        rw [←sum_mul]
        exact mul_le_of_le_one_left (by dsimp [e]; positivity) hsum
    rw [hdiff]
    refine ⟨add_nonneg hmissing.1 hsumd,?_⟩
    change _ ≤ ((m+1:ℕ):ℝ)*e
    push_cast
    have hmiss : (∑' n, f n) - (∑ n ∈ range B, f n) ≤ e := hmissing.2
    linarith

end
end Dedekind.StoppedPGF
