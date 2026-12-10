import Dedekind.DenseGroupElimination

/-! # Sizes of the actual special linear residue group and its reduction kernels -/

open Finset
open scoped BigOperators Classical

namespace Dedekind.SLCardinality
open Nonsplit

def firstColumn {M : ℕ} (g : SL M) : ZMod M × ZMod M := (g 0 0, g 1 0)

private theorem det_entries {M : ℕ} (g : SL M) :
    g 0 0*g 1 1 - g 0 1*g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

private theorem right_shear_entries {M : ℕ} (g : SL M) (t : ZMod M) :
    firstColumn (g*upperElement M t) = firstColumn g ∧
    (g*upperElement M t) 0 1 = g 0 1 + g 0 0*t ∧
    (g*upperElement M t) 1 1 = g 1 1 + g 1 0*t := by
  change ((g.val*upper t) 0 0,(g.val*upper t) 1 0) = (g.val 0 0,g.val 1 0) ∧
    (g.val*upper t) 0 1 = g.val 0 1 + g.val 0 0*t ∧
    (g.val*upper t) 1 1 = g.val 1 1 + g.val 1 0*t
  simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private def parameter {M : ℕ} (g h : SL M) : ZMod M :=
  g 1 1*h 0 1 - g 0 1*h 1 1

private theorem recover {M : ℕ} (g h : SL M) (hc : firstColumn h = firstColumn g) :
    g*upperElement M (parameter g h) = h := by
  have ha : h 0 0=g 0 0 := congrArg Prod.fst hc
  have hd : h 1 0=g 1 0 := congrArg Prod.snd hc
  have hg := det_entries g
  have hh := det_entries h
  rw [ha, hd] at hh
  obtain ⟨hcol, hb, hlast⟩ := right_shear_entries g (parameter g h)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact (congrArg Prod.fst hcol).trans ha.symm
  · change (g*upperElement M (parameter g h)) 0 1 = h 0 1
    rw [hb]
    dsimp [parameter]
    linear_combination h 0 1*hg - g 0 1*hh
  · exact (congrArg Prod.snd hcol).trans hd.symm
  · change (g*upperElement M (parameter g h)) 1 1 = h 1 1
    rw [hlast]
    dsimp [parameter]
    linear_combination h 1 1*hg - g 1 1*hh

/-- Every nonempty first-column fiber is the right coset of the upper shear subgroup. -/
def firstColumnFiberEquiv {M : ℕ} (g : SL M) :
    {h : SL M // firstColumn h = firstColumn g} ≃ ZMod M where
  toFun h := parameter g h.val
  invFun t := ⟨g*upperElement M t, (right_shear_entries g t).1⟩
  left_inv h := Subtype.ext (recover g h.val h.property)
  right_inv t := by
    obtain ⟨_, hb, hd⟩ := right_shear_entries g t
    change parameter g (g*upperElement M t) = t
    rw [parameter, hb, hd]
    linear_combination t*det_entries g

theorem firstColumn_fiber_card {M : ℕ} [NeZero M] (g : SL M) :
    Nat.card {h : SL M // firstColumn h = firstColumn g} = M := by
  rw [Nat.card_congr (firstColumnFiberEquiv g), Nat.card_eq_fintype_card, ZMod.card]

private def unitCell {M : ℕ} (z : (ZMod M)ˣ × ZMod M × ZMod M) : SL M :=
  ⟨!![(z.1 : ZMod M), z.2.1; z.2.2, ((z.1⁻¹ : (ZMod M)ˣ) : ZMod M)*(1+z.2.1*z.2.2)], by
    simp [Matrix.det_fin_two, ← mul_assoc]⟩

private theorem unitCell_injective (M : ℕ) : Function.Injective (@unitCell M) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have h₁ : (a : ZMod M)=a' := congrArg (fun g : SL M => g 0 0) h
  have h₂ : b=b' := congrArg (fun g : SL M => g 0 1) h
  have h₃ : c=c' := congrArg (fun g : SL M => g 1 0) h
  exact Prod.ext (Units.ext h₁) (Prod.ext h₂ h₃)

/-- The unit-pivot matrices already give M²φ(M) distinct elements. -/
theorem sl_card_lower (M : ℕ) (hM : 0 < M) :
    M^2*M.totient ≤ Nat.card (SL M) := by
  letI : NeZero M := ⟨hM.ne'⟩
  have h := Nat.card_le_card_of_injective unitCell (unitCell_injective M)
  simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ZMod.card,
    pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

/-- M² choices for a column and at most M completions of each column. -/
theorem sl_card_upper (M : ℕ) (hM : 0 < M) : Nat.card (SL M) ≤ M^3 := by
  letI : NeZero M := ⟨hM.ne'⟩
  have hf (v : ZMod M × ZMod M) :
      ((univ : Finset (SL M)).filter (fun g => firstColumn g=v)).card ≤ M := by
    by_cases he : ∃ g : SL M, firstColumn g=v
    · obtain ⟨g, rfl⟩ := he
      simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using (firstColumn_fiber_card g).le
    · have hempty : (univ : Finset (SL M)).filter (fun g => firstColumn g=v) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro g _ hg
        exact he ⟨g, hg⟩
      simp [hempty]
  calc
    _ = ∑ v : ZMod M × ZMod M, ((univ : Finset (SL M)).filter (fun g => firstColumn g=v)).card := by
      rw [Nat.card_eq_fintype_card]
      simpa only [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise
        (s := (univ : Finset (SL M))) (t := univ) (f := firstColumn) (by simp)
    _ ≤ ∑ _v : ZMod M × ZMod M, M := Finset.sum_le_sum fun v _ => hf v
    _ = _ := by simp [ZMod.card]; ring

/-- Kernel lower bound for the actual reduction at every divisor, without
requiring that the image be the entire target group. -/
theorem reduction_kernel_lower {M k : ℕ} (hM : 0 < M) (hk : k ∣ M) :
    M^2*M.totient ≤ k^3*Nat.card (DenseGroup.reduction hk).ker := by
  letI : NeZero M := ⟨hM.ne'⟩
  have hk' : 0 < k := Nat.pos_of_dvd_of_pos hk hM
  letI : NeZero k := ⟨hk'.ne'⟩
  let f := DenseGroup.reduction hk
  have hr : Nat.card f.range ≤ Nat.card (SL k) :=
    Nat.card_le_card_of_injective (fun g : f.range => (g : SL k)) Subtype.val_injective
  calc
    _ ≤ Nat.card (SL M) := sl_card_lower M hM
    _ = Nat.card f.ker * Nat.card f.range := by rw [← Subgroup.index_ker, f.ker.card_mul_index]
    _ ≤ Nat.card f.ker*k^3 := Nat.mul_le_mul_left _ (hr.trans (sl_card_upper k hk'))
    _ = _ := Nat.mul_comm _ _

end Dedekind.SLCardinality
