import Dedekind.DenseRingFiber
import Dedekind.DenseRingCover

/-!
# An ideal covered by sixteen anchored products of differences

The main theorem starts with two arbitrary nonempty residue sets. Its integer
index bound is the product of the inverse fourth powers of their densities.
-/

namespace Dedekind.DenseRing

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
private theorem order_product_dvd_div (h e : ℕ) (hh : h ∣ M) :
    addOrderOf ((h*e : ℕ) : ZMod M) ∣ M/h := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, Nat.div_mul_cancel hh,
    Nat.cast_mul, ZMod.natCast_self, zero_mul]

omit [NeZero M] in
private theorem reduce_quotient {m k : ℕ} (hk : k ∣ m) (h : ℕ) (a x : ZMod M) :
    reduceMod hk (quotientCoord h m a x) = quotientCoord h k a x := by
  simp only [quotientCoord, map_sub, map_natCast]

theorem anchor_difference (C : Finset (ZMod M)) (h : ℕ) (a x : ZMod M) (hx : x ∈ residueFiber C h a) :
    x-a = (h : ZMod M) * quotientCoord h M a x := by
  have hr := (Finset.mem_filter.mp hx).2
  have val (z : ZMod M) : ((z.val%h : ℕ) : ZMod M) + (h : ZMod M)*((z.val/h : ℕ) : ZMod M) = z := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  conv_lhs => rw [← val x, ← val a]
  rw [hr]
  unfold quotientCoord
  ring

omit [NeZero M] in
/-- The index-`g` ideal consists of multiples of `h*e`, where `g=gcd(M,h*e)`. -/
private theorem gcd_multiple (j : ℕ) (x : ZMod M) :
    ∃ y : ZMod M, (j : ZMod M)*y = (M.gcd j : ZMod M)*x := by
  have hb := congrArg (fun w : ℤ => (w : ZMod M)) (Nat.gcd_eq_gcd_ab M j)
  push_cast at hb
  rw [ZMod.natCast_self, zero_mul, zero_add] at hb
  exact ⟨((M.gcdB j : ℤ) : ZMod M)*x, by rw [hb, mul_assoc]⟩

/-- Sixteen anchored difference products from the original two sets represent
every multiple of a divisor `g` of the modulus. The anchors also belong to
those sets, and `g ≤ (density(C) density(D))⁻⁴`. -/
theorem dense_product_ideal_cover (C D : Finset (ZMod M)) (hC : C.Nonempty) (hD : D.Nonempty) :
    ∃ g : ℕ, g ∣ M ∧ g*C.card^4*D.card^4 ≤ M^8 ∧ ∃ a ∈ C, ∃ b ∈ D,
      ∀ x : ZMod M, ∃ l : List (ZMod M × ZMod M), l.length = 16 ∧
        (∀ w ∈ l, w.1 ∈ C ∧ w.2 ∈ D) ∧
        (l.map (fun w => (w.1-a)*(w.2-b))).sum = (g : ZMod M)*x := by
  obtain ⟨h, a, ha, hh, hind, hA, hflatA⟩ := exists_dense_fiber C hC
  obtain ⟨e, b, hb, he, eind, hB, hflatB⟩ := exists_dense_fiber D hD
  let d := ((h*e : ℕ) : ZMod M)
  let N := addOrderOf d
  letI : NeZero N := ⟨(addOrderOf_pos d).ne'⟩
  let A := residueFiber C h a
  let B := residueFiber D e b
  let X := quotientCoord h N a
  let Y := quotientCoord e N b
  have haN : N ∣ M/h := order_product_dvd_div h e hh
  have hbN : N ∣ M/e := by
    simpa only [N, d, Nat.mul_comm e h] using order_product_dvd_div e h he
  have hA' : A.Nonempty := Finset.card_pos.mp hA
  have hB' : B.Nonempty := Finset.card_pos.mp hB
  have hp : 0 < h*e := Nat.mul_pos (Nat.pos_of_dvd_of_pos hh (NeZero.pos M))
    (Nat.pos_of_dvd_of_pos he (NeZero.pos M))
  have index : M.gcd (h*e)*C.card^4*D.card^4 ≤ M^8 := by
    calc
      _ ≤ (h*e)*C.card^4*D.card^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.gcd_le_right M hp))
      _ = (h*C.card^4)*(e*D.card^4) := by ring
      _ ≤ M^4 * M^4 := Nat.mul_le_mul hind eind
      _ = _ := by ring
  refine ⟨M.gcd (h*e), Nat.gcd_dvd_left _ _, index, a, ha, b, hb, ?_⟩
  intro x
  obtain ⟨z, hz⟩ := gcd_multiple (h*e) x
  let val (w : ZMod M × ZMod M) := X w.1 * Y w.2
  have freq (r : ZMod N) : (addOrderOf r : ℝ)^4 *
      ‖transform ZMod.stdAddChar (fun t => (empirical (A.product B) val t : ℂ)) r‖^16 ≤ 1 := by
    apply productMass_frequency_bound A B hA' hB' X Y r
    · intro t
      simpa only [X, reduce_quotient, A, quotientFiber] using
        hflatA (addOrderOf r) ((conductor_dvd r).trans haN) t
    · intro t
      simpa only [Y, reduce_quotient, B, quotientFiber] using
        hflatB (addOrderOf r) ((conductor_dvd r).trans hbN) t
  obtain ⟨l, hlen, hmem, hsum⟩ := sixteen_samples_cover (A.product B)
    (hA'.product hB') val (fun r _ => freq r) (reduceMod (conductor_dvd d) z)
  have hterm (w : ZMod M × ZMod M) (hw : w ∈ l) :
      (w.1-a)*(w.2-b) = conductorLift d (val w) := by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (hmem w hw)
    have hmap : val w = reduceMod (conductor_dvd d) (quotientCoord h M a w.1 * quotientCoord e M b w.2) := by
      rw [map_mul, reduce_quotient, reduce_quotient]
    rw [hmap, conductorLift_reduce, anchor_difference C h a w.1 hu, anchor_difference D e b w.2 hv]
    simp only [d, Nat.cast_mul]
    ring
  refine ⟨l, hlen, ?_, ?_⟩
  · intro w hw
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (hmem w hw)
    exact ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1⟩
  · calc
      _ = (l.map (fun w => conductorLift d (val w))).sum := congrArg List.sum (List.map_congr_left hterm)
      _ = conductorLift d ((l.map val).sum) := by simp [map_list_sum, List.map_map, Function.comp_def]
      _ = (M.gcd (h*e) : ZMod M)*x := by rw [hsum, conductorLift_reduce]; exact hz

omit [NeZero M] in
/-- Expanding each anchored summand gives four signed products from the
original sets. -/
theorem expand_anchored_product (a b u v : ZMod M) :
    (u-a)*(v-b) = u*v - u*b - a*v + a*b := by ring

def products (C D : Finset (ZMod M)) : Finset (ZMod M) :=
  (C.product D).image (fun w => w.1*w.2)

omit [NeZero M] in
private theorem product_mem {C D : Finset (ZMod M)} {u v : ZMod M} (hu : u ∈ C) (hv : v ∈ D) :
    u*v ∈ products C D := Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, rfl⟩

omit [NeZero M] in
private theorem list_anchor_expand (l : List (ZMod M × ZMod M)) (a b : ZMod M) :
    (l.map (fun w => w.1*w.2)).sum + (l.map (fun _ => a*b)).sum -
      ((l.map (fun w => w.1*b)).sum + (l.map (fun w => a*w.2)).sum) =
      (l.map (fun w => (w.1-a)*(w.2-b))).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

/-- In terms of `C*D` itself, every element of the same ideal is a sum of
exactly 32 products minus a sum of exactly 32 products. -/
theorem signed_product_ideal_cover (C D : Finset (ZMod M)) (hC : C.Nonempty) (hD : D.Nonempty) :
    ∃ g : ℕ, g ∣ M ∧ g*C.card^4*D.card^4 ≤ M^8 ∧ ∀ x : ZMod M,
      ∃ p n : List (ZMod M), p.length = 32 ∧ n.length = 32 ∧
        (∀ z ∈ p, z ∈ products C D) ∧ (∀ z ∈ n, z ∈ products C D) ∧ p.sum - n.sum = (g : ZMod M)*x := by
  obtain ⟨g, hg, hindex, a, ha, b, hb, hcover⟩ := dense_product_ideal_cover C D hC hD
  refine ⟨g, hg, hindex, ?_⟩
  intro x
  obtain ⟨l, hl, hm, hs⟩ := hcover x
  refine ⟨l.map (fun w => w.1*w.2) ++ l.map (fun _ => a*b),
    l.map (fun w => w.1*b) ++ l.map (fun w => a*w.2), by simp [hl], by simp [hl], ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact product_mem (hm w hw).1 (hm w hw).2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact product_mem ha hb
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact product_mem (hm w hw).1 hb
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact product_mem ha (hm w hw).2
  · simpa only [List.sum_append, list_anchor_expand] using hs

end Dedekind.DenseRing
