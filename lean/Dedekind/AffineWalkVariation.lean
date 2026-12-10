import Dedekind.AffineWalkCounts

/-! # Independent short shifts of bounded affine weights

The error is measured by the periodic discrete total variations of the two
grid weights. The unnormalized counting measure is used for the inverse graph.
-/

open scoped Classical

namespace Dedekind.AffineWalkVariation

open AffineWalkCounts (sigmaSum mask)
open Finset

noncomputable section

variable {M : ℕ} [NeZero M]

def variation (f : ZMod M → ℝ) : ℝ := ∑ x : ZMod M, |f (x+1) - f x|

theorem variation_nonneg (f : ZMod M → ℝ) : 0 ≤ variation f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem variation_sub_const (f : ZMod M → ℝ) (c : ℝ) :
    variation (fun x => f x - c) = variation f := by
  simp [variation]

theorem shift_forward (f : ZMod M → ℝ) (j : ℕ) :
    (∑ x : ZMod M, |f (x + (j : ZMod M)) - f x|) ≤ (j : ℝ) * variation f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hr : (∑ x : ZMod M, |f ((x + (j : ZMod M))+1) - f (x+(j : ZMod M))|) = variation f :=
      Equiv.sum_comp (Equiv.addRight (j : ZMod M)) (fun x => |f (x+1)-f x|)
    calc
      _ ≤ ∑ x : ZMod M, (|f ((x + (j : ZMod M))+1) - f (x+(j : ZMod M))| +
          |f (x+(j : ZMod M)) - f x|) := by
        apply sum_le_sum
        intro x _
        rw [Nat.cast_succ, ← add_assoc]
        exact abs_sub_le _ _ _
      _ = variation f + ∑ x : ZMod M, |f (x+(j : ZMod M)) - f x| := by
        rw [sum_add_distrib, hr]
      _ ≤ variation f + (j : ℝ) * variation f := add_le_add_left ih _
      _ = _ := by push_cast; ring

theorem shift_backward (f : ZMod M → ℝ) (i : ℕ) :
    (∑ x : ZMod M, |f (x - (i : ZMod M)) - f x|) ≤ (i : ℝ) * variation f := by
  let w := fun x : ZMod M => |f (x-(i : ZMod M)) - f x|
  calc
    ∑ x : ZMod M, w x = ∑ x : ZMod M, w (x+(i : ZMod M)) :=
      (Equiv.sum_comp (Equiv.addRight (i : ZMod M)) w).symm
    _ = ∑ x : ZMod M, |f (x+(i : ZMod M)) - f x| := by
      apply sum_congr rfl
      intro x _
      simp only [w, add_sub_cancel_right]
      rw [abs_sub_comm]
    _ ≤ _ := shift_forward f i

private theorem sum_units_le (l : (ZMod M)ˣ → ZMod M) (hl : Function.Injective l)
    (w : ZMod M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ u : (ZMod M)ˣ, w (l u)) ≤ ∑ x : ZMod M, w x := by
  calc
    _ = ∑ x ∈ (univ : Finset (ZMod M)ˣ).image l, w x :=
      (sum_image (fun _ _ _ _ h => hl h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hw x)

private theorem product_difference (a b c d : ℝ) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by ring_nf
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
        (mul_le_of_le_one_left (abs_nonneg _) hc)

/-- Weighted negative-inverse graph count with independent translations. -/
def shifted (f g : ZMod M → ℝ) (i j : ZMod M) : ℝ :=
  ∑ u : (ZMod M)ˣ, f ((u : ZMod M) - i) * g (j - ((u⁻¹ : (ZMod M)ˣ) : ZMod M))

theorem pointwise_deshift (f g : ZMod M → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (i j : ℕ) :
    |shifted f g (i : ZMod M) (j : ZMod M) - shifted f g 0 0| ≤
      (i : ℝ)*variation f + (j : ℝ)*variation g := by
  let r := fun u : (ZMod M)ˣ => -(u⁻¹).val
  have hr : Function.Injective r := neg_injective.comp (Units.val_injective.comp inv_injective)
  have hradd (u : (ZMod M)ˣ) : (j : ZMod M) - (u⁻¹).val = r u+j := by dsimp [r]; abel
  simp only [shifted, sub_zero, zero_sub, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u : (ZMod M)ˣ, (|f (u.val-(i : ZMod M))-f u.val| +
          |g (r u+(j : ZMod M))-g (r u)|) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro u _
      rw [hradd]
      exact product_difference _ _ _ _ (hg _) (hf _)
    _ ≤ (∑ x : ZMod M, |f (x-(i : ZMod M))-f x|) +
          ∑ x : ZMod M, |g (x+(j : ZMod M))-g x| := by
      rw [sum_add_distrib]
      exact add_le_add
        (sum_units_le Units.val Units.val_injective (fun x => |f (x-(i : ZMod M))-f x|)
          (fun _ => abs_nonneg _))
        (sum_units_le r hr (fun x => |g (x+(j : ZMod M))-g x|) (fun _ => abs_nonneg _))
    _ ≤ _ := add_le_add (shift_backward f i) (shift_forward g j)

private theorem sum_representatives (H : ℕ) [NeZero H] :
    (∑ i : ZMod H, (i.val : ℝ)) = (H : ℝ)*((H-1 : ℕ) : ℝ)/2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  have h : (∑ i : ZMod H, i.val)*2 = H*(H-1) := by
    cases H with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      change (∑ i : Fin (n+1), i.val)*2 = (n+1)*(n+1-1)
      simpa only [Fin.sum_univ_eq_sum_range (fun i : ℕ => i)] using sum_range_id_mul_two (n+1)
  exact_mod_cast h

/-- Sharp mean-shift cost for the actual two-parameter empirical law. -/
theorem sigma_deshift (H : ℕ) [NeZero H] (f g : ZMod M → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |sigmaSum H f g - ∑ u : (ZMod M)ˣ, f u.val * g (-(u⁻¹).val)| ≤
      ((H-1 : ℕ) : ℝ) * (variation f + variation g) / 2 := by
  let C := shifted f g 0 0
  let E := fun t : ZMod H × ZMod H => shifted f g (t.1.val : ZMod M) (t.2.val : ZMod M)
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hsum : sigmaSum H f g - C = (∑ t : ZMod H × ZMod H, (E t-C))/(H : ℝ)^2 := by
    rw [AffineWalkCounts.sigma_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
    change (∑ t : ZMod H × ZMod H, E t)/(H : ℝ)^2 - C = _
    field_simp [hH]
  have hcost : |∑ t : ZMod H × ZMod H, (E t-C)| ≤
      ∑ t : ZMod H × ZMod H, (variation f*(t.1.val : ℝ) + variation g*(t.2.val : ℝ)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun t _ => by
      simpa only [mul_comm (variation f), mul_comm (variation g)] using
        pointwise_deshift f g hf hg t.1.val t.2.val
  have he : (∑ t : ZMod H × ZMod H, (variation f*(t.1.val : ℝ) + variation g*(t.2.val : ℝ))) =
      (H : ℝ)^2 * (((H-1:ℕ):ℝ)*(variation f + variation g)/2) := by
    rw [sum_add_distrib]
    simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      ← Finset.mul_sum, sum_representatives]
    ring
  have hC : C = ∑ u : (ZMod M)ˣ, f u.val*g (-(u⁻¹).val) := by simp [C, shifted]
  rw [← hC, hsum, abs_div, abs_of_nonneg (sq_nonneg (H : ℝ))]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hH)).mpr
  rw [mul_comm]
  exact hcost.trans_eq he

/-- The variation of an indicator is twice the number of entrances into the
set around the cycle. -/
theorem variation_mask (A : Finset (ZMod M)) :
    variation (mask (R:=ℝ) A) = 2 * ((A \ InverseMixing.translate A 1).card : ℝ) := by
  let T := InverseMixing.translate A 1
  have hpoint (x : ZMod M) : |mask (R:=ℝ) A (x+1)-mask A x| =
      mask (A \ T) (x+1) + mask (T \ A) (x+1) := by
    by_cases hx : x ∈ A <;> by_cases hy : x+1 ∈ A <;>
      simp [mask, T, InverseMixing.mem_translate, hx, hy]
  have hsum (B : Finset (ZMod M)) : (∑ x : ZMod M, mask (R:=ℝ) B (x+1)) = (B.card : ℝ) := by
    calc
      _ = ∑ x : ZMod M, mask (R:=ℝ) B x :=
        Equiv.sum_comp (Equiv.addRight (1:ZMod M)) (mask (R:=ℝ) B)
      _ = _ := by simp [mask]
  have hc : (T \ A).card = (A \ T).card := card_sdiff_comm (InverseMixing.card_translate A 1)
  unfold variation
  simp_rw [hpoint]
  rw [sum_add_distrib, hsum, hsum, hc, two_mul]

/-- Sampling the real half-open interval `[l,r)` at the least residues `x/M`. -/
def gridMask (M : ℕ) (l r : ℝ) (x : ZMod M) : ℝ :=
  if l ≤ (x.val : ℝ)/M ∧ (x.val : ℝ)/M < r then 1 else 0

/-- For all real endpoints, a sampled interval has at most one entrance
around the residue cycle. Empty and full intervals are included. -/
theorem gridMask_variation (M : ℕ) [NeZero M] (l r : ℝ) :
    variation (gridMask M l r) ≤ 2 := by
  let A := (univ : Finset (ZMod M)).filter (fun x => l ≤ (x.val : ℝ)/M ∧ (x.val : ℝ)/M < r)
  have he : gridMask M l r = mask (R:=ℝ) A := by
    funext x
    simp [A, gridMask, mask]
  have hmin {x y : ZMod M} (hx : x ∈ A \ InverseMixing.translate A 1) (hy : y ∈ A) :
      x.val ≤ y.val := by
    by_contra! hyx
    obtain ⟨hxA, hxT⟩ := mem_sdiff.mp hx
    have hp : 1 ≤ x.val := by omega
    have hcast : ((x.val-1 : ℕ) : ZMod M) = x-1 := by
      rw [Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_zmod_val]
    have hpred : (x-1).val = x.val-1 := by
      rw [← hcast, ZMod.val_cast_of_lt ((Nat.sub_le _ _).trans_lt x.val_lt)]
    apply hxT
    apply InverseMixing.mem_translate.mpr
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [hpred]
    have hM : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
    have hleft : (y.val : ℝ) ≤ ((x.val-1 : ℕ) : ℝ) := by
      exact_mod_cast (show y.val ≤ x.val-1 by omega)
    have hright : ((x.val-1 : ℕ) : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast Nat.sub_le x.val 1
    exact ⟨(mem_filter.mp hy).2.1.trans (div_le_div_of_nonneg_right hleft hM),
      (div_le_div_of_nonneg_right hright hM).trans_lt (mem_filter.mp hxA).2.2⟩
  have hc : (A \ InverseMixing.translate A 1).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact ZMod.val_injective M (le_antisymm (hmin hx (mem_sdiff.mp hy).1) (hmin hy (mem_sdiff.mp hx).1))
  rw [he, variation_mask]
  have hc' : ((A \ InverseMixing.translate A 1).card : ℝ) ≤ 1 := by exact_mod_cast hc
  linarith

theorem variation_weighted_sum {ι : Type*} (S : Finset ι) (w : ι → ℝ) (F : ι → ZMod M → ℝ) :
    variation (fun x => ∑ a ∈ S, w a * F a x) ≤ ∑ a ∈ S, |w a| * variation (F a) := by
  unfold variation
  calc
    _ ≤ ∑ x : ZMod M, ∑ a ∈ S, |w a| * |F a (x+1)-F a x| := by
      apply sum_le_sum
      intro x _
      rw [← sum_sub_distrib]
      simpa only [← mul_sub, abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun a => w a * F a (x+1) - w a * F a x) S)
    _ = _ := by rw [sum_comm]; simp only [Finset.mul_sum]

/-- Arbitrary real coefficients and overlapping half-open intervals are allowed.
Each summand can be centered separately, and a common constant may also be removed. -/
theorem weighted_interval_variation {ι : Type*} (M : ℕ) [NeZero M] (S : Finset ι)
    (w l r center : ι → ℝ) (c : ℝ) :
    variation (fun x => (∑ a ∈ S, w a * (gridMask M (l a) (r a) x - center a))-c) ≤
      2 * ∑ a ∈ S, |w a| := by
  rw [variation_sub_const]
  apply (variation_weighted_sum S w (fun a x => gridMask M (l a) (r a) x - center a)).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro a _
  rw [variation_sub_const, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (gridMask_variation M (l a) (r a)) (abs_nonneg _)

end
end Dedekind.AffineWalkVariation
