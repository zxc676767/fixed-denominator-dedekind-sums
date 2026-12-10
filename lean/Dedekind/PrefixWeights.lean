import Dedekind.ReducedGridWords
import Dedekind.ReducedGridRayGeometry
import Dedekind.GaussCylinder
import Dedekind.GaussDigitLaw

/-! # Gauss transition probabilities and lengths of actual Euclidean prefix intervals -/

open Finset Filter
open scoped Topology BigOperators Classical

namespace Dedekind

open Continuant

noncomputable section

/-- Conditional cylinder probability with past denominator ratio r. -/
def wordMass (r : ℝ) (w : List ℕ) : ℝ :=
  (1+r)*((wordEndpoints w).2-(wordEndpoints w).1)/
    ((1+r*(wordEndpoints w).1)*(1+r*(wordEndpoints w).2))

@[simp] theorem wordMass_zero (w : List ℕ) :
    wordMass 0 w = (wordEndpoints w).2-(wordEndpoints w).1 := by simp [wordMass]

private theorem mass_step_algebra {b r l u : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (hu : 0 ≤ u) :
    (1+r)*(1/(b+l)-1/(b+u))/((1+r*(1/(b+u)))*(1+r*(1/(b+l)))) =
      (1+r)/((b+r)*(b+r+1))*
      ((1+1/(b+r))*(u-l)/((1+1/(b+r)*l)*(1+1/(b+r)*u))) := by
  field_simp
  ring

theorem wordMass_cons (n : ℕ) (w : List ℕ) (hw : ∀ b ∈ w, 0 < b)
    {r : ℝ} (hr : r ∈ Gauss.unitInterval) :
    wordMass r ((n+1)::w) = Gauss.weight n r*wordMass (Gauss.branch n r) w := by
  have h := wordEndpoints_bounds w hw
  rw [Gauss.weight_closed n hr.1]
  unfold wordMass Gauss.branch Gauss.den
  simp only [wordEndpoints, Nat.cast_add, Nat.cast_one]
  exact mass_step_algebra (by positivity) hr.1 h.1 (h.1.trans h.2.1.le)

private theorem matrix_step_algebra {b r A B C D : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    (1+r)/((b*A+C+r*A)*(b*A+C+(b*B+D)+r*(A+B))) =
      (1+r)/((b+r)*(b+r+1))*
      ((1+1/(b+r))/((A+1/(b+r)*C)*(A+B+1/(b+r)*(C+D)))) := by
  field_simp
  ring

private theorem wordMass_matrix (w : List ℕ) (hw : ∀ b ∈ w, 0 < b)
    {r : ℝ} (hr : r ∈ Gauss.unitInterval) :
    wordMass r w = (1+r)/(((word w 0 0:ℝ)+r*word w 1 0)*
      ((word w 0 0:ℝ)+word w 0 1+r*((word w 1 0:ℝ)+word w 1 1))) := by
  induction w generalizing r with
  | nil =>
    have hn : 1+r ≠ 0 := by linarith [hr.1]
    simp [wordMass, wordEndpoints, word, hn]
  | cons b w ih =>
    have hb := hw b (by simp)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have hw' : ∀ k ∈ w, 0 < k := fun k hk => hw k (by simp [hk])
    rw [wordMass_cons n w hw' hr,ih hw' (Gauss.branch_mem n hr.1),Gauss.weight_closed n hr.1]
    have hk : (0:ℝ) < word w 0 0 := Nat.cast_pos.mpr (K_pos_of_digits w hw')
    have hm (i j : Fin 2) : word ((n+1)::w) i j =
        step (n+1) i 0 * word w 0 j + step (n+1) i 1 * word w 1 j := by
      simp [word,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [hm, show step (n+1) 0 0 = n+1 from rfl, show step (n+1) 0 1 = 1 from rfl,
      show step (n+1) 1 0 = 1 from rfl, show step (n+1) 1 1 = 0 from rfl,
      one_mul, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Gauss.branch, Gauss.den]
    exact (matrix_step_algebra (b := (n:ℝ)+1) (by positivity) hr.1 hk (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm

/-- Length with the true continuant and previous denominator, including the empty word. -/
theorem wordEndpoints_length (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    (wordEndpoints w).2-(wordEndpoints w).1 =
      1/((K w:ℝ)*((K w:ℝ)+word w 0 1)) := by
  simpa [K,wordMass_zero] using wordMass_matrix w hw (show (0:ℝ) ∈ Gauss.unitInterval by simp [Gauss.unitInterval])

/-- All words of length m with digits from 1 through N. -/
def digitWords (N : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => (range N).biUnion fun n => (digitWords N m).image (List.cons (n+1))

theorem mem_digitWords (N m : ℕ) (w : List ℕ) : w ∈ digitWords N m ↔
    w.length = m ∧ ∀ b ∈ w, 0 < b ∧ b ≤ N := by
  induction m generalizing w with
  | zero => cases w <;> simp [digitWords]
  | succ m ih =>
    cases w with
    | nil => simp [digitWords]
    | cons b w =>
      simp only [digitWords,mem_biUnion,mem_range,mem_image,List.cons.injEq,ih,
        List.length_cons,Nat.add_left_inj,List.mem_cons,forall_eq_or_imp]
      constructor
      · rintro ⟨n,hn,v,⟨hv,hpos⟩,rfl,rfl⟩
        exact ⟨hv,⟨by omega,by omega⟩,hpos⟩
      · rintro ⟨hlen,⟨hb,hN⟩,hpos⟩
        exact ⟨b-1,by omega,w,⟨hlen,hpos⟩,by omega,rfl⟩

theorem sum_wordMass (N m : ℕ) {r : ℝ} (hr : r ∈ Gauss.unitInterval) :
    ∑ w ∈ digitWords N m, wordMass r w = Gauss.digitPGF N 0 m r := by
  induction m generalizing r with
  | zero =>
    have hn : 1+r ≠ 0 := by linarith [hr.1]
    simp [digitWords,wordMass,wordEndpoints,Gauss.digitPGF,hn]
  | succ m ih =>
    have hd : ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun n => (digitWords N m).image (List.cons (n+1))) := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      obtain ⟨v',_,he⟩ := mem_image.mp hw'
      exact hij (by have := (List.cons.inj he).1; omega)
    rw [digitWords,sum_biUnion hd]
    have he : Gauss.digitPGF N 0 (m+1) r = Gauss.shortStep N (Gauss.digitPGF N 0 m) r := by
      simp [Gauss.digitPGF,Function.iterate_succ_apply',Gauss.markedStep]
    rw [he,Gauss.shortStep]
    apply sum_congr rfl
    intro n _
    rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2), ← ih (Gauss.branch_mem n hr.1), mul_sum]
    apply sum_congr rfl
    intro w hw
    exact wordMass_cons n w (fun b hb => ((mem_digitWords N m w).mp hw).2 b hb |>.1) hr

end
end Dedekind
