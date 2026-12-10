import Dedekind.PrefixWeights

/-! # Logarithmic branch increments and the continuant of the same word -/

open Finset
namespace Dedekind.Levy

open Gauss Continuant
noncomputable section

/-- Add the logarithm of each successive denominator ratio, starting at state `x`. -/
def pathReward (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | b::w => Real.log ((b:ℝ)+x) + pathReward (1/((b:ℝ)+x)) w

theorem pathReward_matrix (w : List ℕ) (hw : ∀ b ∈ w, 0 < b)
    {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    pathReward x w = Real.log ((K w:ℝ)+x*word w 1 0) := by
  induction w generalizing x with
  | nil => simp [pathReward, K, word]
  | cons b w ih =>
    have hb := hw b (by simp)
    have hw' : ∀ k ∈ w, 0 < k := fun k hk => hw k (by simp [hk])
    let d := (b:ℝ)+x
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hd : 1 ≤ d := by dsimp [d]; linarith [hx.1]
    have hd0 : 0 < d := by linarith
    have hy : 1/d ∈ Gauss.unitInterval := ⟨by positivity,(div_le_one hd0).mpr hd⟩
    have hk : (0:ℝ) < K w := Nat.cast_pos.mpr (K_pos_of_digits w hw')
    have hyK : 0 < (K w:ℝ)+(1/d)*word w 1 0 :=
      add_pos_of_pos_of_nonneg hk (mul_nonneg hy.1 (Nat.cast_nonneg _))
    have hA : K (b::w) = b*K w+word w 1 0 := by
      simp [K, word, step, Matrix.mul_apply, Fin.sum_univ_two]
    have hC : word (b::w) 1 0 = K w := by
      simp [K, word, step, Matrix.mul_apply, Fin.sum_univ_two]
    change Real.log d + pathReward (1/d) w = _
    rw [ih hw' hy, ←Real.log_mul hd0.ne' hyK.ne', hA, hC]
    congr 1
    push_cast
    field_simp
    simp [d]
    ring

theorem pathReward_zero (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    pathReward 0 w = Real.log (K w) := by
  simpa using pathReward_matrix w hw (x:=0) (by simp [Gauss.unitInterval])

theorem positive_wordMass {x : ℝ} (hx : x ∈ Gauss.unitInterval) (w : List ℕ)
    (hw : ∀ b ∈ w, 0 < b) : 0 ≤ wordMass x w := by
  obtain ⟨hl, h, hu⟩ := wordEndpoints_bounds w hw
  unfold wordMass
  exact div_nonneg (mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr h.le))
    (mul_nonneg (by nlinarith [mul_nonneg hx.1 hl])
      (by nlinarith [mul_nonneg hx.1 (hl.trans h.le)]))

theorem sum_digitWords_cons (N m : ℕ) (F : List ℕ → ℝ) :
    ∑ w ∈ digitWords N (m+1), F w =
      ∑ n ∈ range N, ∑ w ∈ digitWords N m, F ((n+1)::w) := by
  classical
  have hd : ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => (digitWords N m).image (List.cons (n+1))) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    obtain ⟨v',_,he⟩ := mem_image.mp hw'
    exact hij (by have := (List.cons.inj he).1; omega)
  rw [digitWords, sum_biUnion hd]
  apply sum_congr rfl
  intro n _
  exact sum_image (fun _ _ _ _ h => (List.cons.inj h).2)

end
end Dedekind.Levy
