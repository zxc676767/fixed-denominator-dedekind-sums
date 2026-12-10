import Dedekind.LevyParityLaw

/-! # True finite word dictionaries for alternating Gauss threshold profiles -/

open Finset Set Filter
open scoped Topology
namespace Dedekind.ParityPGF
open Gauss
noncomputable section

def finite (B m : ℕ) (c d : Profile) (r : ℝ) : ℝ :=
  ∑ w∈digitWords B m,test w (factor c) (factor d)*wordMass r w

theorem finite_cons (B m : ℕ) (c d : Profile) {r : ℝ} (hr : r∈Gauss.unitInterval) :
    finite B (m+1) c d r = ∑ n∈range B,factor c (n+1)*weight n r*finite B m d c (branch n r) := by
  unfold finite
  rw [Levy.sum_digitWords_cons]
  apply sum_congr rfl
  intro n _
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [wordMass_cons n w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1) hr,test]
  ring

private theorem partial_error (B : ℕ) {r : ℝ} (hr : r∈Gauss.unitInterval) (f : ℕ → ℝ) {A : ℝ}
    (hs : HasSum f A) (hp : ∀ n, 0≤f n) (hw : ∀ n, f n≤weight n r) :
    0≤A-∑ n∈range B,f n ∧ A-∑ n∈range B,f n≤2/((B:ℝ)+1) := by
  refine ⟨sub_nonneg.mpr ((hs.summable.sum_le_tsum _ fun n _ => hp n).trans_eq hs.tsum_eq),?_⟩
  have hh := ((weights_hasSum hr.1).sub hs).summable.sum_le_tsum (range B)
    (fun n _ => sub_nonneg.mpr (hw n))
  rw [sum_sub_distrib,((weights_hasSum hr.1).sub hs).tsum_eq,sum_weights B hr.1] at hh
  have hden : (B:ℝ)+1≤den B r := by unfold den; linarith [hr.1]
  have ht : tail B r≤2/((B:ℝ)+1) :=
    div_le_div₀ (by norm_num) (by linarith [hr.2]) (by positivity) hden
  linarith

theorem finite_error (B m : ℕ) {I : ℕ} {c d : Profile} (hc : Good I c) (hd : Good I d) {r : ℝ}
    (hr : r∈Gauss.unitInterval) : 0≤kernel m c d r-finite B m c d r ∧
    kernel m c d r-finite B m c d r≤(m:ℝ)*(2/((B:ℝ)+1)) := by
  induction m generalizing c d r with
  | zero =>
    have hne : 1+r≠0 := by linarith [hr.1]
    simp [finite,digitWords,test,wordMass,wordEndpoints,kernel,hne]
  | succ m ih =>
    let e := 2/((B:ℝ)+1)
    let a (n : ℕ) := factor c (n+1)*weight n r
    let f (n : ℕ) := a n*kernel m d c (branch n r)
    have ha (n : ℕ) : 0≤a n ∧ a n≤weight n r :=
      ⟨mul_nonneg (factor_range hc _).1 (weight_nonneg n hr.1),
       mul_le_of_le_one_left (weight_nonneg n hr.1) (factor_range hc _).2⟩
    have hf (n : ℕ) : 0≤f n ∧ f n≤weight n r :=
      ⟨mul_nonneg (ha n).1 (kernel_range hd hc m (branch_mem n hr.1)).1,
       (mul_le_of_le_one_right (ha n).1 (kernel_range hd hc m (branch_mem n hr.1)).2).trans (ha n).2⟩
    have hs : HasSum f (kernel (m+1) c d r) := step_weighted hc (kernel_range hd hc m) hr
    have hmissing := partial_error B hr f hs (fun n => (hf n).1) (fun n => (hf n).2)
    let E (n : ℕ) := kernel m d c (branch n r)-finite B m d c (branch n r)
    have ih' (n : ℕ) : 0 ≤ E n ∧ E n ≤ m*e := ih hd hc (branch_mem n hr.1)
    have hsum : ∑ n∈range B,a n≤1 :=
      (sum_le_sum (fun n _ => (ha n).2)).trans ((weights_hasSum hr.1).summable.sum_le_tsum _
        (fun n _ => weight_nonneg n hr.1) |>.trans_eq (weights_hasSum hr.1).tsum_eq)
    have he : (∑ n∈range B,a n*E n) = (∑ n∈range B,f n)-(∑ n∈range B,a n*finite B m d c (branch n r)) := by
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun n _ => by simp [f,E,mul_sub]
    have hl : 0≤∑ n∈range B,a n*E n := sum_nonneg (fun n _ => mul_nonneg (ha n).1 (ih' n).1)
    have hu : ∑ n∈range B,a n*E n ≤ m*e := calc
      _ ≤ ∑ n∈range B,a n*(m*e) := sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (ih' n).2 (ha n).1
      _ ≤ _ := by rw [←sum_mul]; exact mul_le_of_le_one_left (by dsimp [e]; positivity) hsum
    rw [finite_cons B m c d hr]
    change 0≤kernel (m+1) c d r-(∑ n∈range B,a n*finite B m d c (branch n r)) ∧
      kernel (m+1) c d r-(∑ n∈range B,a n*finite B m d c (branch n r))≤((m+1:ℕ):ℝ)*e
    have hem : kernel (m+1) c d r-(∑ n∈range B,f n)≤e := hmissing.2
    push_cast
    constructor <;> linarith only [he,hl,hu,hmissing.1,hem]

end
end Dedekind.ParityPGF
