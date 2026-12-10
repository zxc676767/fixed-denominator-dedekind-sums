import Dedekind.ConductorGroup

/-! # Escape from every subgroup coset for a three-shear walk over a prime field

If a proper subgroup contains the upper shear group, elimination shows that
it lies in the upper triangular subgroup. Otherwise its intersection with
the upper shear group is trivial. The resulting one-point fiber bounds apply
to three independent, possibly non-uniform inputs.
-/

open scoped Classical

namespace Dedekind.FlatteningEscape

open Nonsplit Conductor

variable {p : ℕ} [Fact p.Prime]

def word (p : ℕ) (x z y : ZMod p) : SL p := upperElement p x * lowerElement p z * upperElement p y

private theorem upper_zero (p : ℕ) : upperElement p 0 = 1 := by simpa using (upper_pow_nat p 0).symm

private theorem lower_zero (p : ℕ) : lowerElement p 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerElement]

private theorem inv_upper (x : ZMod p) : (upperElement p x)⁻¹ = upperElement p (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upper_mul, add_neg_cancel, upper_zero]

private theorem inv_lower (x : ZMod p) : (lowerElement p x)⁻¹ = lowerElement p (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lower_add, add_neg_cancel, lower_zero]

private theorem lower_pow_param (t : ZMod p) (k : ℕ) : (lowerElement p t)^k = lowerElement p (t*k) := by
  induction k with
  | zero => simp [lower_zero]
  | succ k ih => rw [pow_succ, ih, lower_add, Nat.cast_succ, mul_add, mul_one]

private theorem upper_all_from_one (S : Subgroup (SL p)) {x : ZMod p} (hx : x ≠ 0)
    (hm : upperElement p x ∈ S) (t : ZMod p) : upperElement p t ∈ S := by
  have h := S.pow_mem hm (t / x).val
  rwa [upper_pow_param, ZMod.natCast_zmod_val, mul_comm x _, div_mul_cancel₀ _ hx] at h

private theorem lower_all_from_one (S : Subgroup (SL p)) {x : ZMod p} (hx : x ≠ 0)
    (hm : lowerElement p x ∈ S) (t : ZMod p) : lowerElement p t ∈ S := by
  have h := S.pow_mem hm (t / x).val
  rwa [lower_pow_param, ZMod.natCast_zmod_val, mul_comm x _, div_mul_cancel₀ _ hx] at h

private theorem gauss_form (z : SL p) (hc : z.val 1 0 ≠ 0) : z =
    upperElement p ((z.val 0 0-1)/z.val 1 0) * lowerElement p (z.val 1 0) *
      upperElement p ((z.val 1 1-1)/z.val 1 0) := by
  apply Subtype.ext
  rw [gauss_matrix _ _ _ _ hc (by simpa only [Matrix.det_fin_two] using z.prop)]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem generated_by_shears (S : Subgroup (SL p))
    (hu : ∀ t, upperElement p t ∈ S) (hl : ∀ t, lowerElement p t ∈ S) : S = ⊤ := by
  apply top_unique
  intro g _
  have gauss (z : SL p) (hc : z.val 1 0 ≠ 0) : z ∈ S := by
    rw [gauss_form z hc]; exact S.mul_mem (S.mul_mem (hu _) (hl _)) (hu _)
  by_cases h : g.val 1 0 = 0
  · have hd := g.prop
    rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hd
    have ha : g.val 0 0 ≠ 0 := by intro hh; rw [hh, zero_mul] at hd; exact zero_ne_one hd
    have hb : (lowerElement p 1 * g).val 1 0 ≠ 0 := by
      simpa [lowerElement, Matrix.mul_apply, Fin.sum_univ_two, h] using ha
    have hmem := S.mul_mem (S.inv_mem (hl 1)) (gauss _ hb)
    simpa only [inv_mul_cancel_left] using hmem
  · exact gauss _ h

/-- Every proper subgroup containing the upper shear group is upper triangular. -/
theorem upper_containing_triangular (S : Subgroup (SL p)) (hproper : S ≠ ⊤)
    (hu : ∀ t, upperElement p t ∈ S) (g : SL p) (hg : g ∈ S) : g.val 1 0 = 0 := by
  by_contra h
  let a := upperElement p ((g.val 0 0-1)/g.val 1 0)
  let b := upperElement p ((g.val 1 1-1)/g.val 1 0)
  have he : a⁻¹ * g * b⁻¹ = lowerElement p (g.val 1 0) := by
    have hh : g = a * lowerElement p (g.val 1 0) * b := gauss_form g h
    calc
      _ = a⁻¹ * (a * lowerElement p (g.val 1 0) * b) * b⁻¹ := congrArg (fun v => a⁻¹*v*b⁻¹) hh
      _ = _ := by group
  have hL : lowerElement p (g.val 1 0) ∈ S := he ▸ S.mul_mem (S.mul_mem (S.inv_mem (hu _)) hg) (S.inv_mem (hu _))
  exact hproper (generated_by_shears S hu (lower_all_from_one S h hL))

omit [Fact p.Prime] in
private theorem relative_mem (S : Subgroup (SL p)) {g u v : SL p} (hu : g⁻¹*u ∈ S) (hv : g⁻¹*v ∈ S) :
    u⁻¹*v ∈ S := by simpa [mul_assoc] using S.mul_mem (S.inv_mem hu) hv

private theorem relative_y (x z y y' : ZMod p) : (word p x z y)⁻¹ * word p x z y' = upperElement p (y'-y) := by
  calc
    _ = (upperElement p y)⁻¹ * upperElement p y' := by unfold word; group
    _ = _ := by rw [inv_upper, upper_mul]; congr 1; ring

private theorem relative_x_entry (x x' z y : ZMod p) :
    ((word p x z y)⁻¹ * word p x' z y).val 1 0 = -(z^2)*(x'-x) := by
  have he : (word p x z y)⁻¹ * word p x' z y = (upperElement p y)⁻¹ * (lowerElement p z)⁻¹ *
      ((upperElement p x)⁻¹ * upperElement p x') * lowerElement p z * upperElement p y := by unfold word; group
  rw [he, inv_upper, inv_lower, inv_upper, upper_mul]
  simp [upperElement, upper, lowerElement, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem unique_y (S : Subgroup (SL p)) (hu : ¬∀ t, upperElement p t ∈ S) (g : SL p)
    (x z y y' : ZMod p) (hy : g⁻¹ * word p x z y ∈ S) (hy' : g⁻¹ * word p x z y' ∈ S) : y = y' := by
  by_contra h
  have hv := relative_mem S hy hy'
  rw [relative_y] at hv
  exact hu (upper_all_from_one S (sub_ne_zero.mpr (Ne.symm h)) hv)

private theorem unique_x (S : Subgroup (SL p)) (hproper : S ≠ ⊤) (hu : ∀ t, upperElement p t ∈ S)
    (g : SL p) (x x' z y : ZMod p) (hz : z ≠ 0)
    (hx : g⁻¹ * word p x z y ∈ S) (hx' : g⁻¹ * word p x' z y ∈ S) : x = x' := by
  have hh := upper_containing_triangular S hproper hu _ (relative_mem S hx hx')
  rw [relative_x_entry] at hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hz)))).symm

private theorem sparse_sum {I : Type*} [Fintype I] (μ : I → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hmax : ∀ i, μ i ≤ m) (P : I → Prop) (hunique : ∀ x y, P x → P y → x = y) :
    (∑ x, if P x then μ x else 0) ≤ m := by
  by_cases h : ∃ x, P x
  · obtain ⟨a, ha⟩ := h
    have he (x) : P x ↔ x = a := ⟨fun hx => hunique _ _ hx ha, fun h => h ▸ ha⟩
    simpa [he] using hmax a
  · push_neg at h
    simpa [h] using hm

/-- Probability that three independent input measures hit the given left coset. -/
noncomputable def cosetMass (S : Subgroup (SL p)) (g : SL p) (X Z Y : ZMod p → ℝ) : ℝ :=
  ∑ x, X x * ∑ z, Z z * ∑ y, if g⁻¹ * word p x z y ∈ S then Y y else 0

private theorem reorder_mass (S : Subgroup (SL p)) (g : SL p) (X Z Y : ZMod p → ℝ) :
    cosetMass S g X Z Y = ∑ z, Z z * ∑ y, Y y * ∑ x, if g⁻¹ * word p x z y ∈ S then X x else 0 := by
  simp only [cosetMass, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  split <;> ring

/-- For any prime, any proper subgroup, and any translate, the probability
of a hit is at most twice the largest input atom. No subgroup classification
or uniformity of the parameters is assumed. -/
theorem cosetMass_le_twice (S : Subgroup (SL p)) (hproper : S ≠ ⊤) (g : SL p)
    (X Z Y : ZMod p → ℝ) (hx : ∀ t, 0 ≤ X t) (hz : ∀ t, 0 ≤ Z t) (hy : ∀ t, 0 ≤ Y t)
    (sx : ∑ t, X t = 1) (sz : ∑ t, Z t = 1) (sy : ∑ t, Y t = 1)
    (m : ℝ) (mx : ∀ t, X t ≤ m) (mz : ∀ t, Z t ≤ m) (my : ∀ t, Y t ≤ m) :
    cosetMass S g X Z Y ≤ 2*m := by
  have hm := (hx 0).trans (mx 0)
  by_cases hu : ∀ t, upperElement p t ∈ S
  · rw [reorder_mass]
    have bound (z y : ZMod p) : (∑ x, if g⁻¹ * word p x z y ∈ S then X x else 0) ≤
        m + if z = 0 then 1 else 0 := by
      by_cases hzero : z = 0
      · rw [if_pos hzero]
        calc
          _ ≤ ∑ x, X x := Finset.sum_le_sum fun x _ => by split <;> simp [hx]
          _ ≤ _ := by rw [sx]; linarith
      · rw [if_neg hzero, add_zero]
        exact sparse_sum X m hm mx _ (fun x x' => unique_x S hproper hu g x x' z y hzero)
    calc
      _ ≤ ∑ z, Z z * ∑ y, Y y * (m + if z = 0 then 1 else 0) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (bound z y) (hy y)) (hz z)
      _ = m + Z 0 := by simp [← Finset.sum_mul, sy, sz, mul_add, Finset.sum_add_distrib]
      _ ≤ _ := by linarith [mz 0]
  · have bound (x z : ZMod p) : (∑ y, if g⁻¹ * word p x z y ∈ S then Y y else 0) ≤ m :=
      sparse_sum Y m hm my _ (unique_y S hu g x z)
    calc
      _ ≤ ∑ x, X x * ∑ z, Z z * m := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (bound x z) (hz z)) (hx x)
      _ = m := by simp [← Finset.sum_mul, sz, sx]
      _ ≤ _ := by linarith

/-- Two short shears separated by an arbitrary matrix outside the Borel. -/
def fixedWord (M : SL p) (x y : ZMod p) : SL p := upperElement p x * M * upperElement p y

private theorem fixed_relative_x (M : SL p) (x x' y : ZMod p) :
    ((fixedWord M x y)⁻¹ * fixedWord M x' y).val 1 0 = -(M.val 1 0)^2*(x'-x) := by
  have he : (fixedWord M x y)⁻¹ * fixedWord M x' y = (upperElement p y)⁻¹ * M⁻¹ *
      ((upperElement p x)⁻¹ * upperElement p x') * M * upperElement p y := by unfold fixedWord; group
  rw [he, inv_upper, inv_upper, upper_mul]
  simp [upperElement, upper, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem fixed_relative_y (M : SL p) (x y y' : ZMod p) :
    (fixedWord M x y)⁻¹ * fixedWord M x y' = upperElement p (y'-y) := by
  calc
    _ = (upperElement p y)⁻¹ * upperElement p y' := by unfold fixedWord; group
    _ = _ := by rw [inv_upper, upper_mul]; congr 1; ring

/-- For any fixed middle matrix with nonzero lower left entry, the sharp
one-atom bound holds for every coset. The distributions of both short
translations may be arbitrary. -/
theorem fixed_middle_coset_le (S : Subgroup (SL p)) (hproper : S ≠ ⊤) (g M : SL p)
    (hM : M.val 1 0 ≠ 0) (X Y : ZMod p → ℝ) (hx : ∀ t, 0 ≤ X t) (hy : ∀ t, 0 ≤ Y t)
    (sx : ∑ t, X t = 1) (sy : ∑ t, Y t = 1) (m : ℝ) (mx : ∀ t, X t ≤ m) (my : ∀ t, Y t ≤ m) :
    (∑ x, X x * ∑ y, if g⁻¹ * fixedWord M x y ∈ S then Y y else 0) ≤ m := by
  have hm := (hx 0).trans (mx 0)
  by_cases hu : ∀ t, upperElement p t ∈ S
  · have hb (y) : (∑ x, if g⁻¹ * fixedWord M x y ∈ S then X x else 0) ≤ m := by
      apply sparse_sum X m hm mx
      intro x x' h1 h2
      have hh := upper_containing_triangular S hproper hu _ (relative_mem S h1 h2)
      rw [fixed_relative_x] at hh
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hM)))).symm
    calc
      _ = ∑ y, Y y * ∑ x, if g⁻¹ * fixedWord M x y ∈ S then X x else 0 := by
        simp only [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        simp_rw [mul_comm (X _) (Y _)]
      _ ≤ ∑ y, Y y * m := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hb y) (hy y))
      _ = m := by rw [← Finset.sum_mul, sy, one_mul]
  · have hb (x) : (∑ y, if g⁻¹ * fixedWord M x y ∈ S then Y y else 0) ≤ m := by
      apply sparse_sum Y m hm my
      intro y y' h1 h2
      by_contra hne
      have hh := relative_mem S h1 h2
      rw [fixed_relative_y] at hh
      exact hu (upper_all_from_one S (sub_ne_zero.mpr (Ne.symm hne)) hh)
    calc
      _ ≤ ∑ x, X x * m := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x) (hx x))
      _ = m := by rw [← Finset.sum_mul, sx, one_mul]

end Dedekind.FlatteningEscape
