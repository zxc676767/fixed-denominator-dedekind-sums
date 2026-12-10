import Mathlib

/-! # Extracting a nonconcentrated quotient fiber from a dense residue set -/

namespace Dedekind.DenseRing

variable {M : ℕ} [NeZero M]

def residueFiber (C : Finset (ZMod M)) (h : ℕ) (a : ZMod M) : Finset (ZMod M) :=
  C.filter (fun c => c.val % h = a.val % h)

/-- The integer quotient coordinate, centered at the chosen anchor. -/
def quotientCoord (h k : ℕ) (a c : ZMod M) : ZMod k :=
  ((c.val / h : ℕ) : ZMod k) - ((a.val / h : ℕ) : ZMod k)

def quotientFiber (C : Finset (ZMod M)) (h : ℕ) (a : ZMod M) (k : ℕ) (t : ZMod k) : Finset (ZMod M) :=
  (residueFiber C h a).filter (fun c => quotientCoord h k a c = t)

theorem card_residueFiber_le (C : Finset (ZMod M)) (h : ℕ) (a : ZMod M) (hh : h ∣ M) :
    (residueFiber C h a).card ≤ M / h := by
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos hh (NeZero.pos M)
  rw [← Finset.card_range (M/h)]
  apply Finset.card_le_card_of_injOn (fun x : ZMod M => x.val/h)
  · intro x _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [Nat.div_mul_cancel hh]
    exact x.val_lt
  · intro x hx y hy hq
    change x.val/h = y.val/h at hq
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    apply ZMod.val_injective M
    calc
      x.val = x.val%h + h*(x.val/h) := (Nat.mod_add_div _ _).symm
      _ = y.val%h + h*(y.val/h) := by rw [hx', hy', hq]
      _ = y.val := Nat.mod_add_div _ _

omit [NeZero M] in
private theorem subfiber_subset (C : Finset (ZMod M)) (h : ℕ) (a : ZMod M) (k : ℕ)
    (t : ZMod k) (z : ZMod M) (hz : z ∈ quotientFiber C h a k t) :
    quotientFiber C h a k t ⊆ residueFiber C (h*k) z := by
  intro w hw
  obtain ⟨hw₁, hw₂⟩ := Finset.mem_filter.mp hw
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.mp hz
  obtain ⟨hwC, hwr⟩ := Finset.mem_filter.mp hw₁
  have hzr := (Finset.mem_filter.mp hz₁).2
  have hq : ((w.val/h : ℕ) : ZMod k) = ((z.val/h : ℕ) : ZMod k) := by
    have he : quotientCoord h k a w = quotientCoord h k a z := hw₂.trans hz₂.symm
    simpa only [quotientCoord, sub_left_inj] using he
  have hd := (ZMod.natCast_eq_natCast_iff _ _ _).mp hq
  have hr : w.val%h = z.val%h := hwr.trans hzr.symm
  have hm : w.val ≡ z.val [MOD h*k] := by
    calc
      w.val = w.val%h + h*(w.val/h) := (Nat.mod_add_div _ _).symm
      _ ≡ z.val%h + h*(z.val/h) [MOD h*k] := by
        rw [hr]
        exact (Nat.ModEq.refl _).add (hd.mul_left' h)
      _ = z.val := Nat.mod_add_div _ _
  exact Finset.mem_filter.mpr ⟨hwC, hm⟩

/-- Maximizing `h³` times the fourth power of the fiber cardinality yields
simultaneous bounds on every quotient. The integral index bound is exactly
`h ≤ density(C)⁻⁴`, so the input is just a nonempty finite subset. -/
theorem exists_dense_fiber (C : Finset (ZMod M)) (hC : C.Nonempty) :
    ∃ h : ℕ, ∃ a ∈ C, h ∣ M ∧ h*C.card^4 ≤ M^4 ∧ 0 < (residueFiber C h a).card ∧
      ∀ k : ℕ, k ∣ M/h → ∀ t : ZMod k,
        k^3 * (quotientFiber C h a k t).card^4 ≤ (residueFiber C h a).card^4 := by
  let S := M.divisors.product C
  let score (i : ℕ × ZMod M) := i.1^3 * (residueFiber C i.1 i.2).card^4
  obtain ⟨a₀, ha₀⟩ := hC
  have h₁ : 1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne M⟩
  obtain ⟨⟨h,a⟩, hi, hmax⟩ := Finset.exists_max_image S score ⟨(1,a₀), Finset.mem_product.mpr ⟨h₁, ha₀⟩⟩
  obtain ⟨hd, ha⟩ := Finset.mem_product.mp hi
  have hh : h ∣ M := (Nat.mem_divisors.mp hd).1
  have hp : 0 < h := Nat.pos_of_dvd_of_pos hh (NeZero.pos M)
  have hfirst : C.card^4 ≤ h^3*(residueFiber C h a).card^4 := by
    simpa [score, residueFiber, Nat.mod_one] using hmax (1,a₀) (Finset.mem_product.mpr ⟨h₁, ha₀⟩)
  have cap : h*(residueFiber C h a).card ≤ M := by
    calc
      _ ≤ h*(M/h) := Nat.mul_le_mul_left _ (card_residueFiber_le C h a hh)
      _ = M := Nat.mul_div_cancel' hh
  have index : h*C.card^4 ≤ M^4 := by
    calc
      _ ≤ h*(h^3*(residueFiber C h a).card^4) := Nat.mul_le_mul_left _ hfirst
      _ = (h*(residueFiber C h a).card)^4 := by ring
      _ ≤ M^4 := Nat.pow_le_pow_left cap 4
  refine ⟨h, a, ha, hh, index, Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩, ?_⟩
  intro k hk t
  by_cases hn : (quotientFiber C h a k t).Nonempty
  · obtain ⟨z, hz⟩ := hn
    have hzC : z ∈ C := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have hhk : h*k ∈ M.divisors := Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hh).mp hk, NeZero.ne M⟩
    have hmax' : (h*k)^3*(residueFiber C (h*k) z).card^4 ≤ h^3*(residueFiber C h a).card^4 :=
      hmax (h*k,z) (Finset.mem_product.mpr ⟨hhk, hzC⟩)
    apply Nat.le_of_mul_le_mul_left (c := h^3) _ (pow_pos hp 3)
    calc
      _ = (h*k)^3 * (quotientFiber C h a k t).card^4 := by ring
      _ ≤ (h*k)^3 * (residueFiber C (h*k) z).card^4 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Finset.card_le_card (subfiber_subset C h a k t z hz)) 4)
      _ ≤ _ := hmax'
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end Dedekind.DenseRing
