import Dedekind.FixedDenominatorLaws

/-! # Reflection, zeros, and the exact central probability of the finite sample -/

open Finset
open scoped Classical BigOperators

namespace Dedekind

private theorem unit_bounds {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ units q) :
    0 < a ∧ a < q ∧ a.Coprime q := by
  obtain ⟨hlt,hc⟩ := mem_filter.mp ha
  refine ⟨?_, mem_range.mp hlt, hc⟩
  by_contra! hh
  obtain rfl : a = 0 := by omega
  simp at hc
  omega

private theorem reflect_mem {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ units q) :
    q-a ∈ units q := by
  obtain ⟨ha0,halt,hc⟩ := unit_bounds hq ha
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),
    (Nat.coprime_self_sub_left halt.le).mpr hc⟩

/-- Reflection of the actual residue sum at its fixed denominator. -/
theorem sawSum_reflect {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ units q) :
    sawSum (q-a) q = -sawSum a q := by
  obtain ⟨_,halt,hc⟩ := unit_bounds hq ha
  have hq0 : 0 < q := by omega
  letI : NeZero q := ⟨hq0.ne'⟩
  unfold sawSum
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj0,hjq⟩ := mem_Ico.mp hj
  letI : NeZero ((a*j : ℕ) : ZMod q) := ⟨by
    intro h
    have hd := hc.symm.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff _ _).mp h)
    exact (not_le_of_gt hjq) (Nat.le_of_dvd hj0 hd)⟩
  have hz : (((q-a)*j : ℕ) : ZMod q) = -((a*j : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, Nat.cast_sub halt.le, ZMod.natCast_self, Nat.cast_mul]
    ring
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast, ZMod.val_natCast] at hval
  rw [hval, Nat.cast_sub (Nat.mod_lt _ hq0).le]
  field_simp [show (q : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hq0.ne']
  ring

/-- A zero forces the numerator to be a square root of minus one. -/
theorem square_eq_neg_one_of_sawSum_zero {q a : ℕ} (hq : 2 ≤ q) (ha : a ∈ units q)
    (hz : sawSum a q = 0) : (a : ZMod q)^2 = -1 := by
  obtain ⟨ha0,halt,hc⟩ := unit_bounds hq ha
  obtain ⟨u,v,_,_,hbez,he⟩ := normalized_barkan_exact ha0 halt hc
  let k : ℤ := if (digits a q).length % 2 = 1 then 3 else 1
  have hk : (k : ℝ) = (if (digits a q).length % 2 = 1 then 3 else 1) := by
    split <;> simp_all [k]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [normalizedSum, hz, mul_zero, ← hk] at he
  have hs : (a : ℤ)+u = (k-alternating (digits a q))*(q : ℤ) := by
    have hh : ((a : ℝ)+(u : ℝ))/(q : ℝ) = (k : ℝ) - (alternating (digits a q) : ℝ) := by
      linarith
    exact_mod_cast (div_eq_iff hq0).mp hh
  have hs' := congrArg (fun t : ℤ => (t : ZMod q)) hs
  have hb' := congrArg (fun t : ℤ => (t : ZMod q)) hbez
  push_cast at hs' hb'
  simp only [ZMod.natCast_self, mul_zero, zero_mul, add_zero] at hs' hb'
  linear_combination (a : ZMod q)*hs' - hb'

namespace FixedDenominator

/-- At every finite denominator the whole correction to the central CDF is
exactly half the probability of a tie. -/
theorem central_sample_exact {q : ℕ} (hq : 2 ≤ q) :
    PricingMedian.sampleMass (units q) (fun a => scaledSum q a ≤ 0) =
      (1 + PricingMedian.sampleMass (units q) (fun a => sawSum a q = 0))/2 := by
  let A := (units q).filter (fun a => sawSum a q ≤ 0)
  let B := (units q).filter (fun a => 0 ≤ sawSum a q)
  let Z := (units q).filter (fun a => sawSum a q = 0)
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun a _ => q-a)
    · intro a ha
      obtain ⟨hu,hle⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨reflect_mem hq hu, by simpa [sawSum_reflect hq hu] using hle⟩
    · intro a ha b hb he
      have ha' := (unit_bounds hq (mem_filter.mp ha).1).2.1
      have hb' := (unit_bounds hq (mem_filter.mp hb).1).2.1
      omega
    · intro b hb
      obtain ⟨hu,hge⟩ := mem_filter.mp hb
      refine ⟨q-b, mem_filter.mpr ⟨reflect_mem hq hu, ?_⟩, ?_⟩
      · simpa [sawSum_reflect hq hu] using hge
      · have := (unit_bounds hq hu).2.1
        omega
  have hun : A ∪ B = units q := by ext a; simp [A, B, ← and_or_left, le_total]
  have hint : A ∩ B = Z := by
    ext a
    simp only [A, B, Z, mem_inter, mem_filter]
    exact ⟨fun ⟨⟨ha,h₁⟩,_,h₂⟩ => ⟨ha,le_antisymm h₁ h₂⟩,
      fun ⟨ha,h⟩ => ⟨⟨ha,h.le⟩,ha,h.ge⟩⟩
  have hcard := card_union_add_card_inter A B
  rw [hun, hint, ← hAB] at hcard
  have hreal : ((units q).card : ℝ) + (Z.card : ℝ) = A.card + A.card := by exact_mod_cast hcard
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hpred : (fun a => scaledSum q a ≤ 0) = (fun a => sawSum a q ≤ 0) := by
    ext a
    simp only [scaledSum, div_le_iff₀ hlog, zero_mul]
    have hp : 0 < 2*Real.pi := by positivity
    constructor
    · intro h
      by_contra! hh
      exact (not_lt_of_ge h) (mul_pos hp hh)
    · exact mul_nonpos_of_nonneg_of_nonpos hp.le
  rw [hpred]
  change (A.card : ℝ)/(units q).card = (1 + (Z.card : ℝ)/(units q).card)/2
  have hu : (units q).Nonempty := ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.coprime_one_left _⟩⟩
  have hpos : ((units q).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hu).ne'
  field_simp [hpos]
  linarith

end FixedDenominator
end Dedekind
