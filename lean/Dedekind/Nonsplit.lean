import Dedekind.SectionDefect

/-!
# Nonsplitting at the prime-square level

If a matrix `T` reduces to the elementary upper shear `U(1)`, write
`A = T - I`. All entries of `A²` lie in the square-zero reduction
kernel. Hence `A⁴ = 0` and `p A² = 0`. In the binomial expansion of
`T^p`, these identities kill all terms beyond the linear one for
primes at least five. The upper right entry of `T^p` is exactly `p`
modulo `p²`, while the original shear has p-th power one modulo `p`.
-/

open scoped Classical Pointwise

namespace Dedekind.Nonsplit

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod n)

def scalarReduction (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

def reduction (p : ℕ) : SL (p ^ 2) →* SL p :=
  Matrix.SpecialLinearGroup.map (scalarReduction p)

def upper {R : Type*} [CommRing R] (x : R) : Mat R := !![1, x; 0, 1]

def upperElement (n : ℕ) (x : ZMod n) : SL n :=
  ⟨upper x, by simp [upper, Matrix.det_fin_two]⟩

private theorem upper_zero {R : Type*} [CommRing R] : upper (0 : R) = 1 := by
  rw [Matrix.one_fin_two]
  rfl

private theorem upper_add {R : Type*} [CommRing R] (x y : R) :
    upper x * upper y = upper (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem upper_pow {R : Type*} [CommRing R] (n : ℕ) : (upper (1 : R)) ^ n = upper (n : R) := by
  induction n with
  | zero => simp [upper_zero]
  | succ n ih => rw [pow_succ, ih, upper_add, Nat.cast_succ]

theorem upperElement_pow_self (p : ℕ) : (upperElement p 1) ^ p = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change (upper (1 : ZMod p)) ^ p = 1
  rw [upper_pow, ZMod.natCast_self, upper_zero]

private theorem kernel_multiple {p : ℕ} [NeZero p] {x : ZMod (p ^ 2)}
    (hx : scalarReduction p x = 0) : ∃ y : ZMod (p ^ 2), x = (p : ZMod (p ^ 2)) * y := by
  have hcast := map_natCast (scalarReduction p) x.val
  rw [ZMod.natCast_zmod_val] at hcast
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp (hcast.symm.trans hx)
  exact ⟨k, by
    calc
      x = (x.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x).symm
      _ = p * k := by rw [hk, Nat.cast_mul]⟩

private theorem kernel_mul_zero {p : ℕ} [NeZero p] {x y : ZMod (p ^ 2)}
    (hx : scalarReduction p x = 0) (hy : scalarReduction p y = 0) : x * y = 0 := by
  obtain ⟨u, rfl⟩ := kernel_multiple hx
  obtain ⟨v, rfl⟩ := kernel_multiple hy
  have hp : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  calc
    _ = (p : ZMod (p ^ 2)) ^ 2 * (u * v) := by ring
    _ = 0 := by rw [hp, zero_mul]

/-- Every determinant-one matrix modulo `p` has a determinant-one lift.
If an entrywise lift has determinant `d`, then `(d - 1)² = 0`, so the
single row multiplier `2 - d` corrects its determinant. -/
theorem reduction_surjective (p : ℕ) [NeZero p] : Function.Surjective (reduction p) := by
  intro g
  let B : Mat (ZMod (p ^ 2)) := fun i j => ((g.val i j).val : ZMod (p ^ 2))
  have hB : (scalarReduction p).mapMatrix B = g.val := by
    ext i j
    change scalarReduction p ((g.val i j).val : ZMod (p ^ 2)) = g.val i j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hd : scalarReduction p B.det = 1 := by rw [(scalarReduction p).map_det, hB, g.prop]
  have hker : scalarReduction p (B.det - 1) = 0 := by rw [map_sub, hd, map_one, sub_self]
  have hz := kernel_mul_zero hker hker
  let D : Mat (ZMod (p ^ 2)) := !![2 - B.det, 0; 0, 1]
  have hdet : (D * B).det = 1 := by
    rw [Matrix.det_mul, show D.det = 2 - B.det by simp [D, Matrix.det_fin_two]]
    linear_combination -hz
  have hD : (scalarReduction p).mapMatrix D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, hd, RingHom.mapMatrix_apply]
    norm_num [map_ofNat]
  exact ⟨⟨D * B, hdet⟩, Subtype.ext (by
    change (scalarReduction p).mapMatrix (D * B) = g.val
    rw [map_mul, hD, one_mul, hB])⟩

private theorem binomial_collapse {S : Type*} [Ring S] {p : ℕ} (hp : p.Prime)
    (hfive : 5 ≤ p) (A : S) (hfour : A ^ 4 = 0) (hsquare : A ^ 2 * (p : S) = 0) :
    (1 + A) ^ p = 1 + A * (p : S) := by
  calc
    _ = ∑ k ∈ Finset.range (p + 1), A ^ k * (p.choose k : S) := by
      rw [add_comm, (Commute.one_right A).add_pow]
      simp
    _ = ∑ k ∈ Finset.range 2, A ^ k * (p.choose k : S) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (show 2 ≤ p + 1 by omega))
      intro k _ hk
      have hk2 : 2 ≤ k := by simpa using hk
      by_cases hk4 : 4 ≤ k
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk4
        simp [pow_add, hfour]
      · have hkp : k < p := by omega
        obtain ⟨j, hj⟩ := hp.dvd_choose_self (by omega : k ≠ 0) hkp
        have hz : A ^ k * (p : S) = 0 := by
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk2
          rw [Nat.add_comm, pow_add, mul_assoc, hsquare, mul_zero]
        rw [hj, Nat.cast_mul, ← mul_assoc, hz, zero_mul]
    _ = _ := by simp [Finset.sum_range_succ]

/-- The matrix unit in row zero, column one. -/
def upperNilpotent {R : Type*} [CommRing R] : Mat R := !![0, 1; 0, 0]

private theorem upper_sub_one {R : Type*} [CommRing R] : upper (1 : R) - 1 = upperNilpotent := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, upperNilpotent]

private theorem E_square {R : Type*} [CommRing R] : (upperNilpotent : Mat R) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperNilpotent, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private theorem red_p (p : ℕ) : scalarReduction p (p : ZMod (p ^ 2)) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

private theorem p_mul_zero_iff {p : ℕ} [NeZero p] (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔ scalarReduction p x = 0 := by
  constructor
  · intro hx
    have hdiv : p ^ 2 ∣ p * x.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hx])
    have hdiv' := (show p * p ∣ p ^ 2 by rw [pow_two]).trans hdiv
    have hval := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne p))).mp hdiv'
    calc
      scalarReduction p x = scalarReduction p (x.val : ZMod (p ^ 2)) := by rw [ZMod.natCast_zmod_val]
      _ = 0 := by rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hval
  · exact kernel_mul_zero (red_p p)

private theorem det_one_add_smul {R : Type*} [CommRing R] (k : ℕ) (C : Mat R) :
    (1 + k • C).det = 1 + (k : R) * C.trace + (k : R) ^ 2 * C.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply]
  simp [nsmul_eq_mul]
  ring

/-- A nonidentity element of the first congruence layer supplies a
nonzero trace-zero matrix modulo `p`, via its actual entries. -/
theorem first_layer_trace_zero {p : ℕ} [NeZero p] (g : SL (p ^ 2))
    (hg : reduction p g = 1) (hne : g ≠ 1) : ∃ C : Mat (ZMod (p ^ 2)),
    g.val = 1 + p • C ∧ ((scalarReduction p).mapMatrix C).trace = 0 ∧
      (scalarReduction p).mapMatrix C ≠ 0 := by
  have hr : (scalarReduction p).mapMatrix g.val = 1 := congrArg Subtype.val hg
  have hr' : (scalarReduction p).mapMatrix (g.val - 1) = 0 := by rw [map_sub, map_one, hr, sub_self]
  have he (i j : Fin 2) : ∃ c : ZMod (p ^ 2), (g.val - 1) i j = (p : ZMod (p ^ 2)) * c :=
    kernel_multiple (congrArg (fun M : Mat (ZMod p) => M i j) hr')
  choose c hc using he
  let C : Mat (ZMod (p ^ 2)) := c
  have hMat : g.val - 1 = p • C := by
    ext i j
    simpa only [Matrix.smul_apply, nsmul_eq_mul] using hc i j
  have hG : g.val = 1 + p • C := by rw [← hMat]; abel
  have hpp : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hd := g.prop
  rw [hG, det_one_add_smul, hpp, zero_mul, add_zero] at hd
  have hpC : (p : ZMod (p ^ 2)) * C.trace = 0 := by linear_combination hd
  refine ⟨C, hG, ?_, ?_⟩
  · simpa only [Matrix.trace_fin_two, map_add] using (p_mul_zero_iff C.trace).mp hpC
  · intro hzero
    have hPC : p • C = 0 := by
      ext i j
      change p • C i j = 0
      rw [nsmul_eq_mul]
      exact kernel_mul_zero (red_p p) (congrArg (fun M : Mat (ZMod p) => M i j) hzero)
    apply hne
    exact Subtype.ext (by simpa [hPC] using hG)

/-- Every lift of the basic shear, with arbitrary determinant, satisfies
the full matrix identity `T^p = I + p E₀₁` modulo `p²`. -/
theorem lift_pow_eq {p : ℕ} [Fact p.Prime] (hfive : 5 ≤ p) (T : Mat (ZMod (p ^ 2)))
    (hT : (scalarReduction p).mapMatrix T = upper (1 : ZMod p)) :
    T ^ p = 1 + p • (upperNilpotent : Mat (ZMod (p ^ 2))) := by
  let A := T - 1
  have hA : (scalarReduction p).mapMatrix A = upperNilpotent := by
    dsimp only [A]
    rw [map_sub, map_one, hT, upper_sub_one]
  have hA2 : (scalarReduction p).mapMatrix (A ^ 2) = 0 := by rw [map_pow, hA, E_square]
  have hker (i j : Fin 2) : scalarReduction p ((A ^ 2) i j) = 0 :=
    congrArg (fun M : Mat (ZMod p) => M i j) hA2
  have hfour : A ^ 4 = 0 := by
    rw [show 4 = 2 + 2 by decide, pow_add]
    ext i j
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => kernel_mul_zero (hker i k) (hker k j)
  have hright (B : Mat (ZMod (p ^ 2))) :
      B * (p : Mat (ZMod (p ^ 2))) = p • B := by
    rw [nsmul_eq_mul, Nat.cast_comm]
  have hsquare : A ^ 2 * (p : Mat (ZMod (p ^ 2))) = 0 := by
    rw [hright]
    ext i j
    rw [Matrix.smul_apply, nsmul_eq_mul]
    exact kernel_mul_zero (red_p p) (hker i j)
  have hE : (scalarReduction p).mapMatrix (upperNilpotent : Mat (ZMod (p ^ 2))) = upperNilpotent := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperNilpotent, RingHom.mapMatrix_apply]
  have hscale : p • A = p • (upperNilpotent : Mat (ZMod (p ^ 2))) := by
    ext i j
    have hdiff : scalarReduction p (A i j - upperNilpotent i j) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun M : Mat (ZMod p) => M i j) (hA.trans hE.symm)
    have hz := kernel_mul_zero (red_p p) hdiff
    simpa only [Matrix.smul_apply, nsmul_eq_mul, mul_sub, sub_eq_zero] using hz
  have ht : T = 1 + A := by dsimp [A]; abel
  rw [ht, binomial_collapse (Fact.out : p.Prime) hfive A hfour hsquare, hright, hscale]

theorem lift_pow_entry {p : ℕ} [Fact p.Prime] (hfive : 5 ≤ p) (T : Mat (ZMod (p ^ 2)))
    (hT : (scalarReduction p).mapMatrix T = upper (1 : ZMod p)) :
    (T ^ p) 0 1 = (p : ZMod (p ^ 2)) := by
  rw [lift_pow_eq hfive T hT]
  simp [upperNilpotent, nsmul_eq_mul]

theorem reduction_nonsplit {p : ℕ} [Fact p.Prime] (hfive : 5 ≤ p) :
    ¬ ∃ ψ : SL p →* SL (p ^ 2), ∀ x, reduction p (ψ x) = x := by
  rintro ⟨ψ, hψ⟩
  let T := ψ (upperElement p 1)
  have hr : (scalarReduction p).mapMatrix T.val = upper (1 : ZMod p) :=
    congrArg Subtype.val (hψ (upperElement p 1))
  have ht : T ^ p = 1 := by
    dsimp only [T]
    rw [← map_pow, upperElement_pow_self, map_one]
  have he := lift_pow_entry hfive T.val hr
  have hw : T.val ^ p = (1 : Mat (ZMod (p ^ 2))) := by
    simpa only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] using
      congrArg Subtype.val ht
  rw [hw, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at he
  have hd := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp he.symm
  have hp : 0 < p := by omega
  have hh := Nat.le_of_dvd hp hd
  nlinarith

/-- A concrete bad ordered pair is one on which multiplication fails. -/
noncomputable def badPairs {G H : Type*} [Group G] [Group H] [Fintype G]
    (F : G → H) : Finset (G × G) :=
  Finset.univ.filter (fun z => F (z.1 * z.2) ≠ F z.1 * F z.2)

theorem card_badPairs {G H : Type*} [Group G] [Group H] [Fintype G] (F : G → H) :
    (badPairs F).card = SectionDefect.defect F := by
  simp only [badPairs, SectionDefect.defect, SectionDefect.badRow, Finset.card_filter,
    Fintype.sum_prod_type]

theorem badPairs_bound {p : ℕ} [Fact p.Prime] (hfive : 5 ≤ p)
    (F : SL p → SL (p ^ 2)) (hF : ∀ x, reduction p (F x) = x) :
    Fintype.card (SL p) * Fintype.card (SL p) ≤ 6 * (badPairs F).card := by
  rw [card_badPairs]
  exact SectionDefect.defect_lower_bound_of_nonsplit _ _ hF (reduction_nonsplit hfive)

/-- A symmetric set mapping onto the first level contains in its triple
product an actual nonidentity kernel element with a nonzero traceless
coefficient. The witnesses come from a failed multiplication relation. -/
theorem exists_first_layer_in_cube {p : ℕ} [Fact p.Prime] (hfive : 5 ≤ p)
    (P : Set (SL (p ^ 2))) (hinv : ∀ z ∈ P, z⁻¹ ∈ P)
    (hfull : ∀ x : SL p, ∃ z ∈ P, reduction p z = x) :
    ∃ z ∈ P * P * P, reduction p z = 1 ∧ z ≠ 1 ∧ ∃ C : Mat (ZMod (p ^ 2)),
      z.val = 1 + p • C ∧ ((scalarReduction p).mapMatrix C).trace = 0 ∧
        (scalarReduction p).mapMatrix C ≠ 0 := by
  choose F hFP hF using hfull
  have hbound := badPairs_bound hfive F hF
  have hpos : 0 < Fintype.card (SL p) * Fintype.card (SL p) := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hcard : 0 < (badPairs F).card := by omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hcard
  have hbad : F (x * y) ≠ F x * F y := (Finset.mem_filter.mp hxy).2
  let z := F x * F y * (F (x * y))⁻¹
  have hred : reduction p z = 1 := by simp [z, hF, mul_assoc]
  have hne : z ≠ 1 := fun hz => hbad (mul_inv_eq_one.mp hz).symm
  exact ⟨z, Set.mul_mem_mul (Set.mul_mem_mul (hFP x) (hFP y)) (hinv _ (hFP (x * y))),
    hred, hne, first_layer_trace_zero z hred hne⟩

/-- The base may contain additional CRT factors, and the lift may depend
on all coordinates of that base. -/
theorem badPairs_bound_over_factor {p : ℕ} [Fact p.Prime] (hfive : 5 ≤ p)
    {G : Type*} [Group G] [Fintype G] (ρ : G →* SL p) (ι : SL p →* G)
    (hρι : ∀ x, ρ (ι x) = x) (F : G → SL (p ^ 2))
    (hF : ∀ x, reduction p (F x) = ρ x) :
    Fintype.card G * Fintype.card G ≤ 6 * (badPairs F).card := by
  rw [card_badPairs]
  exact SectionDefect.defect_lower_bound_of_nonsplit_factor _ ρ ι hρι F hF
    (reduction_nonsplit hfive)

private def leftMap {a b : ℕ} (h : a.Coprime b) : ZMod (a * b) →+* ZMod a :=
  (RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom

private def rightMap {a b : ℕ} (h : a.Coprime b) : ZMod (a * b) →+* ZMod b :=
  (RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom

private def crtMatrix {a b : ℕ} (h : a.Coprime b) (X : Mat (ZMod a)) (Y : Mat (ZMod b)) :
    Mat (ZMod (a * b)) := fun i j => (ZMod.chineseRemainder h).symm (X i j, Y i j)

private theorem crtMatrix_left {a b : ℕ} (h : a.Coprime b) (X : Mat (ZMod a)) (Y : Mat (ZMod b)) :
    (leftMap h).mapMatrix (crtMatrix h X Y) = X := by
  ext i j
  exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (X i j, Y i j))

private theorem crtMatrix_right {a b : ℕ} (h : a.Coprime b) (X : Mat (ZMod a)) (Y : Mat (ZMod b)) :
    (rightMap h).mapMatrix (crtMatrix h X Y) = Y := by
  ext i j
  exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (X i j, Y i j))

private def crtProjection {a b : ℕ} (h : a.Coprime b) : SL (a * b) →* SL a × SL b :=
  (Matrix.SpecialLinearGroup.map (leftMap h)).prod (Matrix.SpecialLinearGroup.map (rightMap h))

/-- The full CRT isomorphism for the two determinant-one matrix groups. -/
noncomputable def slCRT {a b : ℕ} (h : a.Coprime b) : SL (a * b) ≃* SL a × SL b := by
  apply MulEquiv.ofBijective (crtProjection h)
  constructor
  · intro x y hxy
    apply Subtype.ext
    ext i j
    apply (ZMod.chineseRemainder h).injective
    exact Prod.ext (congrArg (fun z : SL a × SL b => z.1.val i j) hxy)
      (congrArg (fun z : SL a × SL b => z.2.val i j) hxy)
  · rintro ⟨x, y⟩
    have hd : (crtMatrix h x.val y.val).det = 1 := by
      apply (ZMod.chineseRemainder h).injective
      rw [map_one]
      apply Prod.ext
      · change leftMap h (crtMatrix h x.val y.val).det = 1
        rw [(leftMap h).map_det, crtMatrix_left, x.prop]
      · change rightMap h (crtMatrix h x.val y.val).det = 1
        rw [(rightMap h).map_det, crtMatrix_right, y.prop]
    exact ⟨⟨crtMatrix h x.val y.val, hd⟩, Prod.ext (Subtype.ext (crtMatrix_left h x.val y.val))
      (Subtype.ext (crtMatrix_right h x.val y.val))⟩

/-- The ordinary reduction from modulus `p * m` to its factor `p`. -/
def factorReduction (p m : ℕ) : SL (p * m) →* SL p :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right p m) (ZMod p))

/-- Genuine coprime-modulus version: a choice of lift at `p²` can depend on
the entire input modulo `p * m`, including the other CRT coordinates. -/
theorem badPairs_bound_coprime_moduli {p m : ℕ} [Fact p.Prime] [NeZero m]
    (hfive : 5 ≤ p) (hm : p.Coprime m) (F : SL (p * m) → SL (p ^ 2))
    (hF : ∀ x, reduction p (F x) = factorReduction p m x) :
    Fintype.card (SL (p * m)) * Fintype.card (SL (p * m)) ≤ 6 * (badPairs F).card := by
  let ι := (slCRT hm).symm.toMonoidHom.comp (MonoidHom.inl (SL p) (SL m))
  apply badPairs_bound_over_factor hfive (factorReduction p m) ι ?_ F hF
  intro x
  have hleft : factorReduction p m = Matrix.SpecialLinearGroup.map (leftMap hm) :=
    congrArg Matrix.SpecialLinearGroup.map (RingHom.ext_zmod _ _)
  rw [hleft]
  change ((slCRT hm) ((slCRT hm).symm (x, 1))).1 = x
  rw [(slCRT hm).apply_symm_apply]

end Dedekind.Nonsplit
