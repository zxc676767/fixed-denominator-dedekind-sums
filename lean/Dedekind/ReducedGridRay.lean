import Dedekind.ReducedGridLimit

/-! # Multiplication of reduced numerators modulo a composite integer -/

open Finset
open scoped BigOperators

namespace Dedekind

/-- The standard integer representatives and the group of units label the same sample. -/
def reducedUnitEquiv (q : ℕ) [NeZero q] : ↥(units q) ≃ (ZMod q)ˣ where
  toFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.property).2
  invFun z := ⟨(z : ZMod q).val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime z⟩⟩
  left_inv a := by
    apply Subtype.ext
    change (a.val : ZMod q).val = a.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.2).1)]
  right_inv z := Units.ext (ZMod.natCast_zmod_val _)

/-- Every fiber of the reduction of units modulo a divisor has the same size. -/
theorem unitsMap_fiber_card_mul {q m : ℕ} [NeZero q] [NeZero m]
    (h : m ∣ q) (b : (ZMod m)ˣ) :
    ((univ : Finset (ZMod q)ˣ).filter (fun a => ZMod.unitsMap h a = b)).card *
      m.totient = q.totient := by
  classical
  let f := ZMod.unitsMap h
  have hf := ZMod.unitsMap_surjective h
  have he (c : (ZMod m)ˣ) :
      (univ.filter (fun a : (ZMod q)ˣ => f a = c)).card =
      (univ.filter (fun a : (ZMod q)ˣ => f a = b)).card :=
    MonoidHom.card_fiber_eq_of_mem_range f (hf c) (hf b)
  calc
    _ = ∑ c : (ZMod m)ˣ, (univ.filter (fun a : (ZMod q)ˣ => f a = c)).card := by
      simp [he, ZMod.card_units_eq_totient, Nat.mul_comm, f]
    _ = Fintype.card (ZMod q)ˣ := by
      symm
      simpa only [Finset.card_univ] using
        (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod q)ˣ))
          (t := univ) (f := f) (by simp))
    _ = _ := ZMod.card_units_eq_totient _

private theorem project_equiv {q m : ℕ} [NeZero q] (h : m ∣ q) (a : ↥(units q)) :
    ((ZMod.unitsMap h (reducedUnitEquiv q a) : (ZMod m)ˣ) : ZMod m) = (a.val : ZMod m) := by
  rw [ZMod.unitsMap_val]
  exact ZMod.cast_natCast h _

/-- The integer grid realizes the very same fiber counts under reduction. -/
theorem reducedFiber_card_mul {q m : ℕ} [NeZero q] [NeZero m] (h : m ∣ q)
    (b : (ZMod m)ˣ) :
    ((units q).filter (fun a : ℕ => (a : ZMod m) = b)).card * m.totient = q.totient := by
  classical
  suffices he : ((units q).filter (fun a : ℕ => (a : ZMod m) = b)).card =
      ((univ : Finset (ZMod q)ˣ).filter (fun a => ZMod.unitsMap h a = b)).card by
    rw [he]
    exact unitsMap_fiber_card_mul h b
  apply Finset.card_bij (fun a ha => reducedUnitEquiv q ⟨a, (Finset.mem_filter.mp ha).1⟩)
  · intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _, Units.ext ?_⟩
    rw [project_equiv]
    exact (mem_filter.mp ha).2
  · intro a ha b' hb hEq
    exact congrArg Subtype.val ((reducedUnitEquiv q).injective hEq)
  · intro z hz
    let a := (reducedUnitEquiv q).symm z
    have hf : (a.val : ZMod m) = b := by
      rw [← project_equiv h a]
      simpa [a] using congrArg Units.val (mem_filter.mp hz).2
    exact ⟨a, mem_filter.mpr ⟨a.2, hf⟩, (reducedUnitEquiv q).apply_symm_apply z⟩

/-- Reduced numerators solving a prescribed (possibly nonprimitive) ray congruence. -/
def raySolutions (q u w : ℕ) : Finset ℕ :=
  (units q).filter fun a => a*u ≡ w [MOD q]

private theorem primitiveRay_card_mul {q m v z : ℕ} [NeZero q] [NeZero m] (h : m ∣ q)
    (hv : v.Coprime m) (hz : z.Coprime m) :
    ((units q).filter (fun a => a*v ≡ z [MOD m])).card * m.totient = q.totient := by
  let V := ZMod.unitOfCoprime v hv
  let Z := ZMod.unitOfCoprime z hz
  let b := Z * V⁻¹
  suffices he : (units q).filter (fun a => a*v ≡ z [MOD m]) =
      (units q).filter (fun a : ℕ => (a : ZMod m) = b) by
    rw [he]
    exact reducedFiber_card_mul h b
  ext a
  simp only [mem_filter, and_congr_right_iff]
  intro _
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  change (a : ZMod m) * (V : ZMod m) = (Z : ZMod m) ↔
    (a : ZMod m) = (Z : ZMod m) * ((V⁻¹ : (ZMod m)ˣ) : ZMod m)
  constructor
  · intro e
    rw [← e, mul_assoc, Units.mul_inv, mul_one]
  · intro e
    rw [e, mul_assoc, Units.inv_mul, mul_one]

/-- The exact multiplicity of an admissible residue is the ratio of totients. -/
theorem raySolutions_card_mul {q u w : ℕ} (hq : 0 < q)
    (hg : w.gcd q = u.gcd q) :
    (raySolutions q u w).card * (q/(u.gcd q)).totient = q.totient := by
  let d := u.gcd q
  let m := q/d
  let v := u/d
  let z := w/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right u hq
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hd
  letI : NeZero q := ⟨hq.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have hqm : d*m = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right u q)
  have huv : d*v = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u q)
  have hdw : d ∣ w := by
    change u.gcd q ∣ w
    rw [← hg]
    exact Nat.gcd_dvd_left w q
  have hwz : d*z = w := Nat.mul_div_cancel' hdw
  have hv : v.Coprime m := Nat.coprime_div_gcd_div_gcd hd
  have hz : z.Coprime m := by
    change (w/(u.gcd q)).Coprime (q/(u.gcd q))
    rw [← hg]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right w hq)
  have hex : raySolutions q u w =
      (units q).filter (fun a => a*v ≡ z [MOD m]) := by
    ext a
    simp only [raySolutions, mem_filter, and_congr_right_iff]
    intro _
    calc
      (a*u ≡ w [MOD q]) ↔ (d*(a*v) ≡ d*z [MOD d*m]) := by
        rw [Nat.mul_left_comm d a v, hqm, huv, hwz]
      _ ↔ _ := Nat.ModEq.mul_left_cancel_iff' hd.ne'
  rw [hex]
  exact primitiveRay_card_mul (hqm ▸ dvd_mul_left m d) hv hz

theorem raySolutions_card {q u w : ℕ} (hq : 0 < q) (hg : w.gcd q = u.gcd q) :
    (raySolutions q u w).card = q.totient / (q/(u.gcd q)).totient := by
  have hd : 0 < u.gcd q := Nat.gcd_pos_of_pos_right _ hq
  have hm := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right u q)) hd
  have ht := Nat.totient_pos.mpr hm
  rw [← raySolutions_card_mul hq hg, Nat.mul_div_cancel _ ht]

theorem raySolutions_eq_empty {q u w : ℕ} (hg : w.gcd q ≠ u.gcd q) :
    raySolutions q u w = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hau, hcong⟩ := mem_filter.mp ha
  have hc : a.Coprime q := (mem_filter.mp hau).2
  exact hg (hcong.gcd_eq.symm.trans (hc.gcd_mul_left_cancel u))

private theorem residue_preimage_card_mul {q m v : ℕ} [NeZero q] [NeZero m]
    (h : m ∣ q) (hv : v.Coprime m) (s : Finset ℕ) (hs : s ⊆ units m) :
    ((units q).filter (fun a => a*v % m ∈ s)).card * m.totient = s.card * q.totient := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter (units q) s (fun a => a*v % m),
    Finset.sum_mul]
  calc
    _ = ∑ _z ∈ s, q.totient := by
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨hzr, hzc⟩ := Finset.mem_filter.mp (hs hz)
      have he (a : ℕ) : a*v % m = z ↔ a*v ≡ z [MOD m] := by
        change a*v % m = z ↔ a*v % m = z % m
        rw [Nat.mod_eq_of_lt (mem_range.mp hzr)]
      simpa only [he] using primitiveRay_card_mul h hv hzc
    _ = _ := by simp

private theorem scaled_residue (a d m v : ℕ) (hd : 0 < d) :
    (((a*(d*v))%(d*m) : ℕ) : ℝ)/((d*m : ℕ) : ℝ) = ((a*v%m : ℕ) : ℝ)/m := by
  rw [Nat.mul_left_comm a d v, Nat.mul_mod_mul_left, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')

/-- The image of the actual reduced numerator under multiplication, tested in (l,r]. -/
noncomputable def rayInterval (q u : ℕ) (l r : ℝ) : Finset ℕ :=
  (units q).filter fun a => l < ((a*u%q : ℕ) : ℝ)/q ∧ ((a*u%q : ℕ) : ℝ)/q ≤ r

/-- Multiplication by u sends the uniform reduced grid exactly to the scaled
uniform reduced grid of denominator q/gcd(u,q), including the case of denominator one. -/
theorem rayInterval_mass {q : ℕ} (hq : 0 < q) (u : ℕ) (l r : ℝ) :
    ((rayInterval q u l r).card : ℝ)/(units q).card =
      ((gridInterval (q/(u.gcd q)) l r).card : ℝ)/(units (q/(u.gcd q))).card := by
  let d := u.gcd q
  let m := q/d
  let v := u/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right u hq
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right u q)) hd
  letI : NeZero q := ⟨hq.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have hqm : d*m = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right u q)
  have huv : d*v = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u q)
  have hmq : m ∣ q := hqm ▸ dvd_mul_left m d
  have hv : v.Coprime m := Nat.coprime_div_gcd_div_gcd hd
  have hex : rayInterval q u l r =
      (units q).filter (fun a => a*v % m ∈ gridInterval m l r) := by
    ext a
    simp only [rayInterval, gridInterval, mem_filter, and_congr_right_iff]
    intro ha
    have hunit : a*v % m ∈ units m := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
      change Nat.gcd (a*v%m) m = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact ((Finset.mem_filter.mp ha).2.of_dvd_right hmq).mul_left hv
    have he := scaled_residue a d m v hd
    rw [hqm, huv] at he
    simp only [he, hunit, true_and]
  have hcard := residue_preimage_card_mul hmq hv (gridInterval m l r) (by
    intro a ha; exact (mem_filter.mp ha).1)
  rw [hex]
  simp only [units_card_eq_totient]
  change _/((q.totient : ℕ) : ℝ) = _/((m.totient : ℕ) : ℝ)
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne')
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne')).mpr
  exact_mod_cast hcard

/-- Uniform interval discrepancy for a complete ray, with its reduced denominator. -/
theorem rayInterval_discrepancy {q u : ℕ} (hq : 0 < q) (hm : 2 ≤ q/(u.gcd q))
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |((rayInterval q u l r).card : ℝ)/(units q).card - (r-l)| ≤
      2*(2 : ℝ)^(q/(u.gcd q)).primeFactors.card / (q/(u.gcd q)).totient := by
  have hmp : 0 < q/(u.gcd q) := by omega
  have ht : (0 : ℝ) < (q/(u.gcd q)).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hmp)
  rw [rayInterval_mass hq, units_card_eq_totient, div_sub' ht.ne', abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (gridInterval_discrepancy hm hl hlr hr) ht.le

end Dedekind
