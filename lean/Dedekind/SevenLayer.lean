import Mathlib

/-!
# Commutators in the congruence layers at 7

The leading-term calculation is carried out inside the truncated coefficient ring.
The lift representatives are arbitrary, and the two input congruence depths may differ.
-/

namespace Dedekind.SevenLayer

section Algebra

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- The associative-algebra Lie bracket. -/
def bracket (A B : R) : R := A * B - B * A

/-- The additive commutator of translated algebra elements is exactly bilinear. -/
theorem shifted_product_sub (d e : k) (A B : R) :
    (1 + d • A) * (1 + e • B) - (1 + e • B) * (1 + d • A) =
      (d * e) • bracket A B := by
  simp only [bracket, add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_add, smul_smul, smul_sub, mul_comm e d]
  abel

private theorem scaled_right_translate (s d : k) (A B : R) (h : s*d = 0) :
    (s • A) * (1 + d • B) = s • A := by
  simp [mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm d s, h]

/-- Under the two cubic vanishing conditions, the multiplicative commutator of
units has no terms after its leading Lie bracket. -/
theorem unit_commutator_leading (d e : k) (g t : Rˣ) (A B : R)
    (hg : g.val = 1 + d • A) (ht : t.val = 1 + e • B)
    (hd : (d*e)*d = 0) (he : (d*e)*e = 0) :
    (g*t*g⁻¹*t⁻¹).val = 1 + (d*e) • bracket A B := by
  let C := (d*e) • bracket A B
  have hCt : C * t.val = C := by
    rw [ht]
    exact scaled_right_translate _ _ _ _ he
  have hCg : C * g.val = C := by
    rw [hg]
    exact scaled_right_translate _ _ _ _ hd
  have hdiff : g.val*t.val - t.val*g.val = C := by
    rw [hg, ht]
    exact shifted_product_sub _ _ _ _
  have hprod : g.val * t.val = (1+C) * t.val * g.val := by
    rw [add_mul, one_mul, hCt, add_mul, hCg, add_comm (t.val*g.val) C]
    exact sub_eq_iff_eq_add.mp hdiff
  change g.val*t.val*(g⁻¹).val*(t⁻¹).val = 1+C
  rw [hprod, mul_assoc ((1+C)*t.val) g.val (g⁻¹).val, g.mul_inv, mul_one,
    mul_assoc (1+C) t.val (t⁻¹).val, t.mul_inv, mul_one]

private theorem scaled_mul_of_lifts (s f : k) (A B X Y : R) (h : s*f = 0) :
    s • ((A+f • X)*(B+f • Y)) = s • (A*B) := by
  simp [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, ← mul_assoc, h]

/-- Ambiguities in both input lifts vanish in the scaled bracket. -/
theorem scaled_bracket_of_lifts (s f : k) (A B X Y : R) (h : s*f = 0) :
    s • bracket (A+f • X) (B+f • Y) = s • bracket A B := by
  simp only [bracket, smul_sub, scaled_mul_of_lifts s f A B X Y h,
    scaled_mul_of_lifts s f B A Y X h]

/-- In a square-zero congruence layer, multiplication adds its coefficients. -/
theorem mul_same_layer (d : k) (A B : R) (hd : d*d = 0) :
    (1 + d • A) * (1 + d • B) = 1 + d • (A+B) := by
  simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_add, smul_smul, hd, zero_smul, add_zero]
  abel

/-- The leading coefficient of a depth-`r` unit is specified modulo `p^s`. -/
def liftsAt (p : k) (r s : ℕ) (g : Rˣ) (A : R) : Prop :=
  ∃ X : R, g.val = 1 + p^r • (A + p^s • X)

private theorem triple_first_order (d : k) (U V W : R) :
    (1+d • U)*(1+d • V)*(1+d • W) =
      1+d • ((U+V+W) + d • (U*V + U*W + V*W + d • (U*V*W))) := by
  simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_add, smul_smul, mul_assoc]
  abel

end Algebra

/-- Reduction modulo `7^l` kills every power of seven of exponent at least `l`. -/
theorem seven_pow_zero (l j : ℕ) (hle : l ≤ j) : (7 : ZMod (7^l))^j = 0 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h : (7 : ZMod (7^l))^l = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (7^l)
  rw [pow_add, h, zero_mul]

/-- In every modulus `7^l` with `l ≤ a+b+a`, the multiplicative commutator is independent of
the chosen higher digits of both lifts. It lies at depth `a+b` and has the
specified Lie bracket as its coefficient. This applies in particular to matrix algebras. -/
theorem seven_commutator_of_lifts (a b l : ℕ) (hab : a ≤ b) (hl : l ≤ a+b+a)
    {R : Type*} [Ring R] [Algebra (ZMod (7^l)) R]
    (g t : Rˣ) (A B X Y : R)
    (hg : g.val = 1 + (7 : ZMod (7^l))^a • (A + (7 : ZMod (7^l))^a • X))
    (ht : t.val = 1 + (7 : ZMod (7^l))^b • (B + (7 : ZMod (7^l))^a • Y)) :
    (g*t*g⁻¹*t⁻¹).val = 1 + (7 : ZMod (7^l))^(a+b) • bracket A B := by
  let p : ZMod (7^l) := 7
  have hd : (p^a*p^b)*p^a = 0 := by
    rw [← pow_add, ← pow_add]
    exact seven_pow_zero _ _ hl
  have he : (p^a*p^b)*p^b = 0 := by
    rw [← pow_add, ← pow_add]
    exact seven_pow_zero _ _ (by omega)
  rw [unit_commutator_leading (p^a) (p^b) g t _ _ hg ht hd he,
    scaled_bracket_of_lifts _ _ A B X Y hd, ← pow_add]

abbrev Mat₂ (k : Type*) := Matrix (Fin 2) (Fin 2) k

section Trace

variable {k : Type*} [CommRing k]

/-- The determinant expansion in dimension two holds over a ring with zero divisors. -/
theorem det_one_add_smul (d : k) (M : Mat₂ k) :
    (1 + d • M).det = 1 + d*M.trace + d^2*M.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- Every determinant-one element in a square-zero congruence layer admits
an exactly traceless representative for its leading coefficient. -/
theorem traceless_layer_representative (d : k) (M : Mat₂ k) (hd : d*d = 0)
    (hdet : (1 + d • M).det = 1) : ∃ B : Mat₂ k, B.trace = 0 ∧ d • B = d • M := by
  have htrace : d*(M 0 0 + M 1 1) = 0 := by
    rw [det_one_add_smul, pow_two, hd, zero_mul, add_zero, Matrix.trace_fin_two] at hdet
    linear_combination hdet
  refine ⟨!![M 0 0, M 0 1; M 1 0, -(M 0 0)], by simp [Matrix.trace_fin_two_of], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination -htrace

/-- Three determinant-one unipotents lift every traceless matrix to its
prescribed first-order coefficient. This works over any commutative ring. -/
theorem lift_traceless_first_order (d : k) (M : Mat₂ k) (htr : M.trace = 0) :
    ∃ g : (Mat₂ k)ˣ, g.val.det = 1 ∧ ∃ X : Mat₂ k, g.val = 1 + d • (M + d • X) := by
  let U : Mat₂ k := !![0, M 0 1 + M 0 0; 0, 0]
  let V : Mat₂ k := !![0, 0; M 1 0 - M 0 0, 0]
  let W : Mat₂ k := !![M 0 0, -(M 0 0); M 0 0, -(M 0 0)]
  have hsum : U+V+W = M := by
    rw [Matrix.trace_fin_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, W]
    linear_combination -htr
  have hU : (1 + d • U).det = 1 := by rw [det_one_add_smul]; simp [U, Matrix.det_fin_two_of]
  have hV : (1 + d • V).det = 1 := by rw [det_one_add_smul]; simp [V, Matrix.det_fin_two_of]
  have hW : (1 + d • W).det = 1 := by rw [det_one_add_smul]; simp [W, Matrix.det_fin_two_of]
  let G := (1+d • U)*(1+d • V)*(1+d • W)
  have hG : G.det = 1 := by simp only [G, Matrix.det_mul, hU, hV, hW, one_mul]
  obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det G).mpr (hG ▸ isUnit_one)
  refine ⟨g, hg ▸ hG, U*V + U*W + V*W + d • (U*V*W), ?_⟩
  rw [hg, ← hsum]
  exact triple_first_order d U V W

/-- The `H,E,F` calculation over any commutative ring. -/
theorem explicit_two_brackets (x y z : k) :
    (!![z, 2*x; 2*y, -z] : Mat₂ k) =
      bracket !![1, 0; 0, -1] !![0, x; -y, 0] +
      bracket !![0, 1; 0, 0] !![0, 0; z, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bracket] <;> ring

/-- Where `2` is invertible, each traceless matrix is the sum of two Lie
brackets, and all four input matrices can themselves be taken traceless. -/
theorem traceless_two_brackets (M : Mat₂ k) (htr : Matrix.trace M = 0)
    (half : k) (hh : 2*half = 1) :
    ∃ U V W T : Mat₂ k, U.trace = 0 ∧ V.trace = 0 ∧ W.trace = 0 ∧ T.trace = 0 ∧
      M = bracket U V + bracket W T := by
  have hd : M 1 1 = -(M 0 0) := by
    rw [Matrix.trace_fin_two] at htr
    linear_combination htr
  refine ⟨!![1, 0; 0, -1], !![0, half*M 0 1; -(half*M 1 0), 0],
    !![0, 1; 0, 0], !![0, 0; M 0 0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · simp [Matrix.trace_fin_two_of]
  · calc
      M = !![M 0 0, M 0 1; M 1 0, M 1 1] := Matrix.eta_fin_two M
      _ = !![M 0 0, 2*(half*M 0 1); 2*(half*M 1 0), -(M 0 0)] := by rw [hd, ← mul_assoc, hh, one_mul, ← mul_assoc, hh, one_mul]
      _ = _ := explicit_two_brackets _ _ _

end Trace

/-- The two-bracket statement at each `7`-power coefficient ring, with no
assumptions about the target other than its trace. -/
theorem seven_traceless_two_brackets (a : ℕ) (M : Mat₂ (ZMod (7^a))) (htr : M.trace = 0) :
    ∃ U V W T : Mat₂ (ZMod (7^a)), U.trace = 0 ∧ V.trace = 0 ∧ W.trace = 0 ∧ T.trace = 0 ∧
      M = bracket U V + bracket W T := by
  have hc : Nat.Coprime 2 (7^a) := (by decide : Nat.Coprime 2 7).pow_right a
  let u := ZMod.unitOfCoprime 2 hc
  apply traceless_two_brackets M htr (u⁻¹).val
  exact u.mul_inv

section Cover

open scoped Pointwise

/-- `P` covers the principal congruence subgroup of depth `h` modulo `p^m`.
Congruences are expressed as entrywise divisibility in the coefficient ring. -/
def coversLayer {k : Type*} [CommRing k] (p : k) (h m : ℕ) (P : Set (Mat₂ k)ˣ) : Prop :=
  ∀ u : (Mat₂ k)ˣ, u.val.det = 1 → (∃ A : Mat₂ k, u.val = 1 + p^h • A) →
    ∃ v ∈ P, ∃ D : Mat₂ k, v.val = u.val + p^m • D

/-- Coarse congruence coverage supplies any desired traceless input at each
admissible depth; its fine coefficients may depend on the chosen representative. -/
theorem coarse_supplies_lifts {k : Type*} [CommRing k] (p : k) (h m r s : ℕ)
    (hhr : h ≤ r) (hsr : s ≤ r) (hrm : r+s ≤ m) (P : Set (Mat₂ k)ˣ)
    (hc : coversLayer p h m P) (A : Mat₂ k) (hA : A.trace = 0) :
    ∃ v ∈ P, liftsAt p r s v A := by
  obtain ⟨u, hdet, X, hu⟩ := lift_traceless_first_order (p^r) A hA
  have hp (i j : ℕ) (hij : i ≤ j) : p^i*p^(j-i) = p^j := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  obtain ⟨v, hv, D, hd⟩ := hc u hdet ⟨p^(r-h) • (A + p^r • X), by rw [smul_smul, hp _ _ hhr, hu]⟩
  refine ⟨v, hv, p^(r-s) • X + p^(m-(r+s)) • D, ?_⟩
  have hp' : p^r * (p^s*p^(m-(r+s))) = p^m := by rw [← mul_assoc, ← pow_add, hp _ _ hrm]
  rw [hd, hu]
  simp only [smul_add, smul_smul, hp _ _ hsr, hp']
  abel

private theorem commutator_mem_four {G : Type*} [Group G] (P : Set G)
    (hi : ∀ x ∈ P, x⁻¹ ∈ P) {g t : G} (hg : g ∈ P) (ht : t ∈ P) : g*t*g⁻¹*t⁻¹ ∈ P^4 := by
  have h₂ : g*t ∈ P^2 := by
    rw [pow_two]
    exact ⟨_, hg, _, ht, rfl⟩
  have h₃ : g*t*g⁻¹ ∈ P^3 := by
    rw [pow_succ P 2]
    exact ⟨_, h₂, _, hi _ hg, rfl⟩
  rw [pow_succ P 3]
  exact ⟨_, h₃, _, hi _ ht, rfl⟩

/-- Coarse access to all traceless input coefficients at depths `a` and `b`
gives every traceless output at depth `a+b` in eight factors. The set of
available units may be any inverse-closed subset, including a subset of `SL₂`. -/
theorem fine_layer_covered_by_eight (a b l : ℕ) (hab : a ≤ b) (hl : l ≤ a+b+a)
    (P : Set (Mat₂ (ZMod (7^l)))ˣ) (hi : ∀ x ∈ P, x⁻¹ ∈ P)
    (ha : ∀ A : Mat₂ (ZMod (7^l)), A.trace = 0 →
      ∃ g ∈ P, liftsAt (7 : ZMod (7^l)) a a g A)
    (hb : ∀ B : Mat₂ (ZMod (7^l)), B.trace = 0 →
      ∃ t ∈ P, liftsAt (7 : ZMod (7^l)) b a t B)
    (M : Mat₂ (ZMod (7^l))) (hM : M.trace = 0) :
    ∃ u ∈ P^8, u.val = 1 + (7 : ZMod (7^l))^(a+b) • M := by
  let p : ZMod (7^l) := 7
  obtain ⟨U, V, W, T, hU, hV, hW, hT, hsum⟩ := seven_traceless_two_brackets _ M hM
  obtain ⟨g₁, hg₁, X₁, hX₁⟩ := ha U hU
  obtain ⟨t₁, ht₁, Y₁, hY₁⟩ := hb V hV
  obtain ⟨g₂, hg₂, X₂, hX₂⟩ := ha W hW
  obtain ⟨t₂, ht₂, Y₂, hY₂⟩ := hb T hT
  let w₁ := g₁*t₁*g₁⁻¹*t₁⁻¹
  let w₂ := g₂*t₂*g₂⁻¹*t₂⁻¹
  have hw₁ : w₁.val = 1 + p^(a+b) • bracket U V :=
    seven_commutator_of_lifts a b l hab hl _ _ _ _ _ _ hX₁ hY₁
  have hw₂ : w₂.val = 1 + p^(a+b) • bracket W T :=
    seven_commutator_of_lifts a b l hab hl _ _ _ _ _ _ hX₂ hY₂
  have hnil : p^(a+b)*p^(a+b) = 0 := by
    rw [← pow_add]
    exact seven_pow_zero _ _ (by omega)
  refine ⟨w₁*w₂, ?_, ?_⟩
  · rw [show 8 = 4+4 by decide, pow_add P 4 4]
    exact ⟨w₁, commutator_mem_four P hi hg₁ ht₁, w₂, commutator_mem_four P hi hg₂ ht₂, rfl⟩
  · change w₁.val*w₂.val = 1 + p^(a+b) • M
    rw [hw₁, hw₂, mul_same_layer _ _ _ hnil, hsum]

/-- The entire determinant-one congruence kernel at depth `a+b` is contained
in `P⁸` once the two coarser layers supply the indicated lifts. -/
theorem fine_kernel_covered_by_eight (a b l : ℕ) (hab : a ≤ b) (hl : l ≤ a+b+a)
    (P : Set (Mat₂ (ZMod (7^l)))ˣ) (hi : ∀ x ∈ P, x⁻¹ ∈ P)
    (ha : ∀ A : Mat₂ (ZMod (7^l)), A.trace = 0 →
      ∃ g ∈ P, liftsAt (7 : ZMod (7^l)) a a g A)
    (hb : ∀ B : Mat₂ (ZMod (7^l)), B.trace = 0 →
      ∃ t ∈ P, liftsAt (7 : ZMod (7^l)) b a t B)
    (u : (Mat₂ (ZMod (7^l)))ˣ) (hSL : u.val.det = 1)
    (hdeep : ∃ M : Mat₂ (ZMod (7^l)), u.val = 1 + (7 : ZMod (7^l))^(a+b) • M) :
    u ∈ P^8 := by
  let p : ZMod (7^l) := 7
  have hnil : p^(a+b)*p^(a+b) = 0 := by
    rw [← pow_add]
    exact seven_pow_zero _ _ (by omega)
  obtain ⟨M, hM⟩ := hdeep
  have hdet : (1 + p^(a+b) • M).det = 1 := hM ▸ hSL
  obtain ⟨B, hB, hscale⟩ := traceless_layer_representative _ _ hnil hdet
  obtain ⟨v, hv, hval⟩ := fine_layer_covered_by_eight a b l hab hl P hi ha hb B hB
  have heq : v = u := Units.ext (by rw [hval, hscale, ← hM])
  exact heq ▸ hv

/-- One full congruence lifting step. If the inverse-closed determinant-one set
`P` covers `K_h` modulo `7^(a+b)`, its ninth power covers `K_h` in the entire
ambient ring, for every depth `l ≤ a+b+a`, including a truncated final step. -/
theorem lift_cover_by_nine (h a b l : ℕ) (hha : h ≤ a) (hab : a ≤ b) (hl : l ≤ a+b+a)
    (P : Set (Mat₂ (ZMod (7^l)))ˣ) (hi : ∀ x ∈ P, x⁻¹ ∈ P)
    (hPSL : ∀ x ∈ P, x.val.det = 1) (hc : coversLayer (7 : ZMod (7^l)) h (a+b) P)
    (u : (Mat₂ (ZMod (7^l)))ˣ) (hu : u.val.det = 1)
    (hdeep : ∃ A : Mat₂ (ZMod (7^l)), u.val = 1 + (7 : ZMod (7^l))^h • A) :
    u ∈ P^9 := by
  let p : ZMod (7^l) := 7
  obtain ⟨v, hv, D, hD⟩ := hc u hu hdeep
  have hvdet := hPSL v hv
  have hvidet : (v⁻¹).val.det = 1 := by
    simpa only [Matrix.det_mul, hvdet, mul_one, Matrix.det_one] using congrArg Matrix.det v.inv_mul
  have hrdet : (v⁻¹*u).val.det = 1 := by
    change ((v⁻¹).val*u.val).det = 1
    rw [Matrix.det_mul, hvidet, hu, one_mul]
  have hu' : u.val = v.val - p^(a+b) • D := by rw [hD, add_sub_cancel_right]
  have hres : (v⁻¹*u).val = 1 + p^(a+b) • (-((v⁻¹).val*D)) := by
    change (v⁻¹).val*u.val = _
    rw [hu', mul_sub, v.inv_mul, Algebra.mul_smul_comm, smul_neg, sub_eq_add_neg]
  have hw : v⁻¹*u ∈ P^8 := fine_kernel_covered_by_eight a b l hab hl P hi
    (coarse_supplies_lifts p h (a+b) a a hha le_rfl (by omega) P hc)
    (coarse_supplies_lifts p h (a+b) b a (hha.trans hab) hab (by omega) P hc)
    (v⁻¹*u) hrdet ⟨_, hres⟩
  rw [show 9 = 1+8 by decide, pow_add P 1 8, pow_one]
  exact ⟨v, hv, v⁻¹*u, hw, by group⟩

/-- One coarse approximation followed by a fine correction of length eight
gives a word of length nine in the same set. -/
theorem cover_with_kernel_words {G : Type*} [Group G] (P : Set G) (H K : Subgroup G)
    (hcoarse : ∀ g ∈ H, ∃ u ∈ P, u⁻¹ * g ∈ K) (hfine : (K : Set G) ⊆ P^8) :
    (H : Set G) ⊆ P^9 := by
  intro g hg
  obtain ⟨u, hu, hk⟩ := hcoarse g hg
  rw [show 9 = 1+8 by decide, pow_add, pow_one]
  exact ⟨u, hu, u⁻¹*g, hfine hk, by group⟩

end Cover

/-- At a possibly odd depth `m`, the two input depths cover the required low
layers, and the available output depth increases by a factor of at least four thirds. -/
theorem split_depth (h m : ℕ) (hm : 2 ≤ m) (hh : 2*h ≤ m) :
    h ≤ m/2 ∧ m/2 ≤ m-m/2 ∧ m/2 + (m-m/2) = m ∧ 4*m ≤ 3*(m+m/2) := by omega

/-- Before the last truncation, `r` lifting steps grow the depth from `m` by
at least `(4/3)^r`, with integer floors retained at every step. -/
theorem iterated_depth_gain (r m : ℕ) (hm : 2 ≤ m) :
    4^r*m ≤ 3^r*(fun t : ℕ => t+t/2)^[r] m := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have step : 4*m ≤ 3*(m+m/2) := by omega
    have next := ih (m+m/2) (by omega)
    calc
      4^(r+1)*m = 4^r*(4*m) := by ring
      _ ≤ 4^r*(3*(m+m/2)) := Nat.mul_le_mul_left _ step
      _ = 3*(4^r*(m+m/2)) := by ring
      _ ≤ 3*(3^r*(fun t : ℕ => t+t/2)^[r] (m+m/2)) := Nat.mul_le_mul_left _ next
      _ = _ := by rw [Function.iterate_succ_apply]; ring

end Dedekind.SevenLayer
