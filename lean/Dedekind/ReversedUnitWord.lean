import Dedekind.ReducedGridRayGeometry

/-! # Reading the tail of a reduced rational from its negative modular inverse

Canonical Euclidean words end in a digit at least two. Transposition gives
the reversed word, and a trailing one is absorbed into its predecessor.
-/

namespace Dedekind.ReversedUnitWord

open Continuant

/-- Reverse the word, merging the last pair `[b,1]` to `[b+1]` if the
original word starts with one and has a second digit. -/
def canonicalReverse : List ℕ → List ℕ
  | a :: b :: t => if a = 1 then t.reverse ++ [b+1] else (a::b::t).reverse
  | w => w.reverse

private theorem cons_column (b : ℕ) (w : List ℕ) :
    K (b::w) = b*K w + word w 1 0 ∧ word (b::w) 1 0 = K w := by
  simp only [K, word, Matrix.mul_apply, Fin.sum_univ_two]
  change b * _ + 1 * _ = _ ∧ 1 * _ + 0 * _ = _
  simp

private theorem append_one_column (w : List ℕ) (b : ℕ) (i : Fin 2) :
    word (w++[b,1]) i 0 = word (w++[b+1]) i 0 := by
  simp [word_append, word, step, Matrix.mul_apply, Fin.sum_univ_two]

theorem canonicalReverse_column (w : List ℕ) (i : Fin 2) :
    word (canonicalReverse w) i 0 = word w 0 i := by
  calc
    _ = word w.reverse i 0 := by
      cases w with
      | nil => rfl
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b t =>
          by_cases h : a = 1
          · subst a
            simpa [canonicalReverse, List.reverse_cons, List.append_assoc] using
              (append_one_column t.reverse b i).symm
          · simp [canonicalReverse, h]
    _ = _ := by rw [word_reverse]; rfl

private theorem last_decodes (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) (t : ℕ) (ht : 2 ≤ t) :
    0 < word (w++[t]) 1 0 ∧ word (w++[t]) 1 0 < K (w++[t]) ∧
      digits (word (w++[t]) 1 0) (K (w++[t])) = w++[t] := by
  induction w with
  | nil =>
    have hk : K [t] = t := by simp [K, word, step]
    have ha : word [t] 1 0 = 1 := by simp [word, step]
    change 0 < word [t] 1 0 ∧ word [t] 1 0 < K [t] ∧ digits (word [t] 1 0) (K [t]) = [t]
    rw [ha, hk]
    exact ⟨by decide, by omega, by rw [digits_step (by decide : 1 ≠ 0), Nat.mod_one,
      digits_zero, Nat.div_one]⟩
  | cons b w ih =>
    obtain ⟨ha, haq, he⟩ := ih (fun x hx => hw x (by simp [hx]))
    let a := word (w++[t]) 1 0
    let q := K (w++[t])
    have hq : 0 < q := ha.trans haq
    have hb := hw b (by simp)
    have hdiv : (b*q + a)/q = b := by
      rw [Nat.add_comm, Nat.mul_comm b q, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt haq,
        Nat.zero_add]
    have hmod : (b*q + a)%q = a := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haq]
    simp only [List.cons_append, (cons_column b (w++[t])).1, (cons_column b (w++[t])).2]
    change 0 < q ∧ q < b*q+a ∧ digits q (b*q+a) = b::(w++[t])
    refine ⟨hq, ?_, ?_⟩
    · have h1 := Nat.le_mul_of_pos_left q hb
      change 0 < a at ha
      omega
    · rw [digits_step hq.ne', hdiv, hmod]
      exact congrArg (List.cons b) he

private theorem canonicalReverse_form (w : List ℕ) (hw : ∀ x ∈ w, 0 < x)
    (hbig : ∃ x ∈ w, 2 ≤ x) :
    ∃ s b, canonicalReverse w = s++[b] ∧ (∀ x ∈ s, 0 < x) ∧ 2 ≤ b := by
  cases w with
  | nil => simp at hbig
  | cons a ws =>
    cases ws with
    | nil =>
      obtain ⟨x, hx, hx2⟩ := hbig
      have he : x = a := by simpa using hx
      exact ⟨[], a, rfl, by simp, he ▸ hx2⟩
    | cons b t =>
      by_cases ha : a = 1
      · refine ⟨t.reverse, b+1, by simp [canonicalReverse, ha], ?_, ?_⟩
        · intro x hx
          exact hw x (by simp [List.mem_reverse.mp hx])
        · have := hw b (by simp)
          omega
      · refine ⟨(b::t).reverse, a, by simp [canonicalReverse, ha, List.reverse_cons], ?_, ?_⟩
        · intro x hx
          exact hw x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx))
        · have := hw a (by simp)
          omega

/-- The Euclidean expansion of the penultimate denominator divided by the
original denominator is the canonical reversal. -/
theorem decode_reverse (w : List ℕ) (hw : ∀ x ∈ w, 0 < x) (hbig : ∃ x ∈ w, 2 ≤ x) :
    digits (word w 0 1) (K w) = canonicalReverse w := by
  obtain ⟨s, b, he, hs, hb⟩ := canonicalReverse_form w hw hbig
  have h := (last_decodes s hs b hb).2.2
  rw [← he] at h
  simpa only [K, canonicalReverse_column] using h

theorem take_canonicalReverse (w : List ℕ) {m : ℕ} (hm : m+2 ≤ w.length) :
    (canonicalReverse w).take m = w.reverse.take m := by
  cases w with
  | nil => simp at hm
  | cons a ws =>
    cases ws with
    | nil => simp at hm
    | cons b t =>
      by_cases ha : a=1
      · have hm' : m ≤ t.reverse.length := by simp at hm ⊢; omega
        simp [canonicalReverse, ha, List.reverse_cons, List.append_assoc, List.take_append_of_le_length hm']
      · simp [canonicalReverse, ha]

/-- The least residue of the negative inverse, before folding. -/
def partner {q : ℕ} (u : (ZMod q)ˣ) : ℕ := (-(u⁻¹).val).val

/-- The penultimate convergent denominator of the original rational. -/
def previous (a q : ℕ) : ℕ := word (digits a q) 0 1

private theorem unit_val_pos {q : ℕ} (hq : 2 ≤ q) (u : (ZMod q)ˣ) : 0 < u.val.val := by
  have hc := ZMod.val_coe_unit_coprime u
  by_contra! h
  have he : u.val.val = 0 := by omega
  simp [he] at hc
  omega

theorem previous_bounds {a q : ℕ} (ha : 0 < a) (haq : a < q) (hc : a.Coprime q) :
    0 < previous a q ∧ 2*previous a q ≤ q := by
  obtain ⟨hpos, s, b, he, hb⟩ := digits_canonical ha haq
  have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (he ▸ List.mem_append_left _ hx)
  have hd : previous a q = K s := by
    simp [previous, he, K, word_append, word, step, Matrix.mul_apply, Fin.sum_univ_two]
  have hq : q = K s * b + word s 0 1 := by
    calc
      q = K (s++[b]) := he ▸ (digits_denominator hc).symm
      _ = _ := by simp [K, word_append, word, step, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hd]
  refine ⟨K_pos_of_digits s hs, ?_⟩
  rw [hq, Nat.mul_comm 2]
  exact (Nat.mul_le_mul_left (K s) hb).trans (Nat.le_add_right ..)

private theorem word_det {q : ℕ} (w : List ℕ) :
    (((Nat.castRingHom (ZMod q)).mapMatrix (word w)).det : ZMod q) = (-1)^w.length := by
  let e : Mat →+* Matrix (Fin 2) (Fin 2) (ZMod q) := (Nat.castRingHom (ZMod q)).mapMatrix
  have hs (b : ℕ) : (e (step b)).det = -1 := by
    simp [e, step, Matrix.det_fin_two, RingHom.mapMatrix_apply]
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    change (e (step b * word w)).det = _
    rw [map_mul, Matrix.det_mul, hs, ih, List.length_cons, pow_succ']

theorem previous_mul {a q : ℕ} (hc : a.Coprime q) :
    (a : ZMod q) * (previous a q : ZMod q) = -(-1 : ZMod q)^(digits a q).length := by
  let w := digits a q
  have hq : K w = q := digits_denominator hc
  have ha : word w 1 0 = a := by simpa [w, hc.gcd_eq_one] using (digits_column a q).2
  have hh := word_det (q:=q) w
  rw [Matrix.det_fin_two] at hh
  change (K w : ZMod q)*(word w 1 1 : ZMod q) -
    (previous a q : ZMod q)*(word w 1 0 : ZMod q) = _ at hh
  rw [hq, ha, ZMod.natCast_self, zero_mul, zero_sub] at hh
  change _ = -(-1 : ZMod q)^w.length
  linear_combination -hh

/-- Even word length gives the negative inverse directly. Odd word length
gives its reflection about the midpoint. -/
theorem previous_eq_if {q : ℕ} [NeZero q] (hq : 2 ≤ q) (u : (ZMod q)ˣ) :
    previous u.val.val q =
      if Even (digits u.val.val q).length then partner u else q - partner u := by
  have hb := previous_bounds (unit_val_pos hq u) u.val.val_lt (ZMod.val_coe_unit_coprime u)
  have hd : previous u.val.val q < q := by omega
  have he := previous_mul (ZMod.val_coe_unit_coprime u)
  rw [ZMod.natCast_zmod_val] at he
  have hz : (u⁻¹ : (ZMod q)ˣ).val ≠ 0 := fun h =>
    (unit_val_pos hq u⁻¹).ne' ((ZMod.val_eq_zero _).mpr h)
  letI : NeZero (u⁻¹ : (ZMod q)ˣ).val := ⟨hz⟩
  have hy : partner u = q - (u⁻¹ : (ZMod q)ˣ).val.val := ZMod.val_neg_of_ne_zero _
  have hmul : (previous u.val.val q : ZMod q) =
      (u⁻¹).val * (u.val * (previous u.val.val q : ZMod q)) := by simp [← mul_assoc]
  rw [he, neg_one_pow_eq_ite] at hmul
  split_ifs at hmul ⊢ with h
  · have hcast : (previous u.val.val q : ZMod q) = -(u⁻¹).val := by simpa using hmul
    simpa only [ZMod.val_cast_of_lt hd, partner] using congrArg ZMod.val hcast
  · have hcast : (previous u.val.val q : ZMod q) = (u⁻¹).val := by simpa using hmul
    have hn : previous u.val.val q = (u⁻¹).val.val := by
      simpa only [ZMod.val_cast_of_lt hd] using congrArg ZMod.val hcast
    have := (u⁻¹).val.val_lt
    omega

/-- Folding the negative inverse into the lower half of the interval recovers
the denominator of the penultimate convergent, independently of parity. -/
theorem previous_eq_fold {q : ℕ} [NeZero q] (hq : 2 ≤ q) (u : (ZMod q)ˣ) :
    previous u.val.val q = min (partner u) (q-partner u) := by
  have hb := (previous_bounds (unit_val_pos hq u) u.val.val_lt (ZMod.val_coe_unit_coprime u)).2
  have hy : partner u < q := ZMod.val_lt _
  have hi := previous_eq_if hq u
  split_ifs at hi <;> omega

/-- The complete canonical word at the folded negative inverse is the
canonicalized reversal of this very numerator's Euclidean expansion. -/
theorem digits_folded_partner {q : ℕ} [NeZero q] (hq : 2 ≤ q) (u : (ZMod q)ˣ) :
    digits (min (partner u) (q-partner u)) q = canonicalReverse (digits u.val.val q) := by
  have hc := ZMod.val_coe_unit_coprime u
  obtain ⟨hpos, s, b, he, hb⟩ := digits_canonical (unit_val_pos hq u) u.val.val_lt
  have hbig : ∃ x ∈ digits u.val.val q, 2 ≤ x := ⟨b, he ▸ (by simp), hb⟩
  have hh := decode_reverse (digits u.val.val q) hpos hbig
  rw [digits_denominator hc] at hh
  rw [← previous_eq_fold hq u]
  exact hh

/-- Digital events depending on the last `m` digits transfer exactly to a
prefix of the folded partner whenever the far-end normalization cannot reach them. -/
theorem take_folded_partner {q m : ℕ} [NeZero q] (hq : 2 ≤ q) (u : (ZMod q)ˣ)
    (hm : m+2 ≤ (digits u.val.val q).length) :
    (digits (min (partner u) (q-partner u)) q).take m =
      (digits u.val.val q).reverse.take m := by
  rw [digits_folded_partner hq u, take_canonicalReverse _ hm]

theorem partner_not_midpoint {q : ℕ} (hq : 2 < q) (u : (ZMod q)ˣ) :
    2*partner u ≠ q := by
  have hcop : (partner u).Coprime q := ZMod.val_coe_unit_coprime (-(u⁻¹))
  intro he
  have hd : partner u ∣ q := ⟨2, by omega⟩
  have hg := Nat.gcd_eq_left hd
  rw [hcop.gcd_eq_one] at hg
  omega

/-- For moduli greater than two the half containing the unfurled partner
determines whether parity labels must be reversed. -/
theorem even_iff_lower_half {q : ℕ} [NeZero q] (hq : 2 < q) (u : (ZMod q)ˣ) :
    Even (digits u.val.val q).length ↔ 2*partner u < q := by
  have hy : partner u < q := ZMod.val_lt _
  have hn := partner_not_midpoint hq u
  have hb := (previous_bounds (unit_val_pos hq.le u) u.val.val_lt (ZMod.val_coe_unit_coprime u)).2
  have hi := previous_eq_if hq.le u
  split_ifs at hi with he
  · exact iff_of_true he (by omega)
  · exact iff_of_false he (by omega)

theorem odd_iff_upper_half {q : ℕ} [NeZero q] (hq : 2 < q) (u : (ZMod q)ˣ) :
    Odd (digits u.val.val q).length ↔ q < 2*partner u := by
  rw [← Nat.not_even_iff_odd, even_iff_lower_half hq u]
  have := partner_not_midpoint hq u
  omega

/-- A digit at index `k` counted from the right has original alternating sign
minus its rightward sign on the lower half and the same sign on the upper half.
Both indices begin at zero. -/
theorem right_index_sign {q k : ℕ} [NeZero q] (hq : 2 < q) (u : (ZMod q)ˣ)
    (hk : k < (digits u.val.val q).length) :
    (-1 : ℤ)^((digits u.val.val q).length-1-k) =
      (if 2*partner u < q then -1 else 1) * (-1 : ℤ)^k := by
  let n := (digits u.val.val q).length
  let a := (-1 : ℤ)^(n-1-k)
  let b := (-1 : ℤ)^k
  have hk' : k < n := hk
  have hs : a*b*(-1) = (-1 : ℤ)^n := calc
    _ = (-1 : ℤ)^((n-1-k)+k+1) := by simp [a, b, pow_succ, pow_add]
    _ = _ := by rw [show (n-1-k)+k+1 = n by omega]
  have hb : b*b = 1 := by dsimp [b]; rw [← mul_pow]; simp
  have hx : a = -(-1 : ℤ)^n * b := by
    rw [← hs]
    calc
      a = a*(b*b) := by rw [hb, mul_one]
      _ = _ := by ring
  have hp : -(-1 : ℤ)^n = if 2*partner u < q then -1 else 1 := by
    have parity : Even n ↔ 2*partner u < q := even_iff_lower_half hq u
    by_cases h : Even n
    · simp [h, parity.mp h]
    · simp [neg_one_pow_eq_ite, h, mt parity.mpr h]
  change a = _ * b
  rw [hx, hp]

/-- In the actual grid coordinate, the folding map is exactly `x ↦ min x (1-x)`. -/
theorem folded_coordinate {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ((min (partner u) (q-partner u) : ℕ) : ℝ)/q =
      min ((partner u : ℝ)/q) (1-(partner u : ℝ)/q) := by
  have hy : partner u < q := ZMod.val_lt _
  rw [Nat.cast_min, Nat.cast_sub hy.le, ← min_div_div_right (Nat.cast_nonneg q), sub_div,
    div_self (Nat.cast_ne_zero.mpr (NeZero.ne q))]

end Dedekind.ReversedUnitWord
