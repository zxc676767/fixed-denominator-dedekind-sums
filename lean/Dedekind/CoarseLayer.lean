import Mathlib

/-!
# Exact fibers of the upper–lower–upper product

At the coarse modulus the three shear parameters are uniform. The lower
left matrix entry recovers the middle parameter. For a fixed output in
the image the remaining freedom is exactly the additive annihilator of
that parameter, including the case when the middle parameter is zero.
-/

namespace Dedekind.CoarseLayer

variable {R : Type*} [CommRing R]

def upper (x : R) : Matrix (Fin 2) (Fin 2) R := !![1, x; 0, 1]

def lower (c : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; c, 1]

def shearProduct (t : R × R × R) : Matrix (Fin 2) (Fin 2) R :=
  upper t.1 * lower t.2.1 * upper t.2.2

theorem shearProduct_entries (x c y : R) :
    shearProduct (x, c, y) = !![1 + x * c, x + y + x * c * y; c, 1 + c * y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearProduct, upper, lower, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem shearProduct_det (x c y : R) : (shearProduct (x, c, y)).det = 1 := by
  rw [shearProduct_entries, Matrix.det_fin_two]
  change (1 + x * c) * (1 + c * y) - (x + y + x * c * y) * c = 1
  ring

/-- Two triples give the same matrix exactly when their middle parameters
agree and their outside parameters have opposite changes killed by it. -/
theorem shearProduct_eq_iff (x' c' y' x c y : R) :
    shearProduct (x', c', y') = shearProduct (x, c, y) ↔
      c' = c ∧ c * (x' - x) = 0 ∧ y' = y - (x' - x) := by
  rw [shearProduct_entries, shearProduct_entries]
  constructor
  · intro h
    have hc : c' = c := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) h
    subst c'
    have h00 : 1 + x' * c = 1 + x * c :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
    have h11 : 1 + c * y' = 1 + c * y :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) h
    have h01 : x' + y' + x' * c * y' = x + y + x * c * y :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
    have hx := add_left_cancel h00
    have hy := add_left_cancel h11
    have hxy : x' * c * y' = x * c * y := by
      rw [hx, mul_assoc, hy, mul_assoc]
    rw [hxy] at h01
    have hsum := add_right_cancel h01
    exact ⟨rfl, by linear_combination hx, by linear_combination hsum⟩
  · rintro ⟨rfl, hz, hy'⟩
    have hx : x' * c' = x * c' := by linear_combination hz
    have hy : c' * y' = c' * y := by rw [hy']; linear_combination -hz
    have hsum : x' + y' = x + y := by rw [hy']; abel
    ext i j
    fin_cases i <;> fin_cases j
    · change 1 + x' * c' = 1 + x * c'
      rw [hx]
    · change x' + y' + x' * c' * y' = x + y + x * c' * y
      rw [hsum, hx, mul_assoc, hy, mul_assoc]
    · rfl
    · change 1 + c' * y' = 1 + c' * y
      rw [hy]

/-- The parameter in this equivalence is the change in the first shear. -/
def shearFiberEquiv (x c y : R) :
    {w : R × R × R // shearProduct w = shearProduct (x, c, y)} ≃ {z : R // c * z = 0} where
  toFun w := ⟨w.val.1 - x, ((shearProduct_eq_iff _ _ _ _ _ _).mp w.property).2.1⟩
  invFun z := ⟨(x + z.val, c, y - z.val),
    (shearProduct_eq_iff _ _ _ _ _ _).mpr ⟨rfl, by simpa using z.property, by simp⟩⟩
  left_inv := by
    rintro ⟨⟨x', c', y'⟩, hw⟩
    obtain ⟨hc, _, hy⟩ := (shearProduct_eq_iff _ _ _ _ _ _).mp hw
    apply Subtype.ext
    change (x + (x' - x), c, y - (x' - x)) = (x', c', y')
    exact Prod.ext (by dsimp; abel) (Prod.ext hc.symm hy.symm)
  right_inv := by
    intro z
    apply Subtype.ext
    change x + z.val - x = z.val
    abel

/-- Over a finite residue ring an attained output has precisely this
many preimages, including the singular lower-left entry `c = 0`. -/
theorem shearFiber_card {N : ℕ} [NeZero N] (x c y : ZMod N) :
    Nat.card {w : ZMod N × ZMod N × ZMod N // shearProduct w = shearProduct (x, c, y)} =
      N.gcd c.val := by
  let e : {z : ZMod N // c * z = 0} ≃ (nsmulAddMonoidHom c.val : ZMod N →+ ZMod N).ker :=
    Equiv.subtypeEquivRight fun z => by
      change c * z = 0 ↔ (nsmulAddMonoidHom c.val) z = 0
      simp [nsmul_eq_mul]
  rw [Nat.card_congr (shearFiberEquiv x c y), Nat.card_congr e,
    IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]

/-- The number of ordered collisions is the sum of the fiber size over
all input triples. Only the middle input appears in the resulting sum. -/
theorem shear_collision_count {N : ℕ} [NeZero N] :
    (∑ t : ZMod N × ZMod N × ZMod N,
      Nat.card {w : ZMod N × ZMod N × ZMod N // shearProduct w = shearProduct t}) =
      N ^ 2 * ∑ c : ZMod N, N.gcd c.val := by
  simp only [Fintype.sum_prod_type]
  simp_rw [shearFiber_card]
  simp [← Finset.mul_sum, pow_two, mul_assoc]

private theorem gcd_sum_divisors (N : ℕ) [NeZero N] :
    (∑ c : ZMod N, N.gcd c.val) = ∑ d ∈ N.divisors, d * Nat.totient (N / d) := by
  have hrep : (∑ c : ZMod N, N.gcd c.val) = ∑ i ∈ Finset.range N, N.gcd i := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact Fin.sum_univ_eq_sum_range (Nat.gcd (n + 1)) (n + 1)
  have hg (i : ℕ) (_ : i ∈ Finset.range N) : N.gcd i ∈ N.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left N i, NeZero.ne N⟩
  rw [hrep, ← Finset.sum_fiberwise_of_maps_to hg (Nat.gcd N)]
  apply Finset.sum_congr rfl
  intro d hd
  calc
    _ = ∑ i ∈ (Finset.range N).filter (fun i => N.gcd i = d), d :=
      Finset.sum_congr rfl fun _ hi => (Finset.mem_filter.mp hi).2
    _ = _ := by
      rw [Finset.sum_const, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
      simp [Nat.mul_comm]

/-- Exact gcd sum controlling the coarse collision probability at every depth,
including depth zero. The leading factor seven keeps the formula integral. -/
theorem seven_gcd_sum (s : ℕ) :
    7 * (∑ c : ZMod (7 ^ s), (7 ^ s).gcd c.val) = 7 ^ s * (7 + 6 * s) := by
  rw [gcd_sum_divisors, Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7),
    Finset.sum_range_succ, Nat.div_self (by positivity), Nat.totient_one, mul_one,
    Nat.mul_add, Finset.mul_sum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range s) :
      7 * (7 ^ i * Nat.totient (7 ^ s / 7 ^ i)) = 6 * 7 ^ s := by
    have hi' := Finset.mem_range.mp hi
    have hexp : s - i = (s - i - 1) + 1 := by omega
    have hsum : i + (s - i - 1) + 1 = s := by omega
    rw [Nat.pow_div hi'.le (by decide : 0 < 7), hexp,
      Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
    calc
      _ = 6 * 7 ^ (i + (s - i - 1) + 1) := by rw [pow_succ, pow_add]; ring
      _ = _ := by rw [hsum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_id]
  ring

/-- Multiplying the collision count by seven removes denominators.
Dividing this equality by seven times the total number `(7^s)^6` of
ordered pairs gives the squared counting ℓ² norm of the uniform triple. -/
theorem seven_shear_collision_count (s : ℕ) :
    7 * (∑ t : ZMod (7 ^ s) × ZMod (7 ^ s) × ZMod (7 ^ s),
      Nat.card {w : ZMod (7 ^ s) × ZMod (7 ^ s) × ZMod (7 ^ s) //
        shearProduct w = shearProduct t}) = (7 ^ s) ^ 3 * (7 + 6 * s) := by
  rw [shear_collision_count, mul_left_comm, seven_gcd_sum]
  ring

theorem sum_squared_fibers {α β : Type*} [Fintype α] [Fintype β] (f : α → β) :
    (∑ b : β, (Nat.card {a : α // f a = b}) ^ 2) =
      ∑ a : α, Nat.card {a' : α // f a' = f a} := by
  classical
  have hmap (a : α) (_ : a ∈ Finset.univ) : f a ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun a => Nat.card {a' : α // f a' = f a})]
  apply Finset.sum_congr rfl
  intro b _
  have hsum : (∑ a ∈ Finset.univ.filter (fun a => f a = b), Nat.card {a' : α // f a' = f a}) =
      ∑ a ∈ Finset.univ.filter (fun a => f a = b), Nat.card {a' : α // f a' = b} :=
    Finset.sum_congr rfl fun _ ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [hsum, Finset.sum_const]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, pow_two]

/-- The sum is over all matrices, with zero contribution off the image
in the determinant-one group. Its normalization gives the coarse energy. -/
theorem seven_shear_energy (s : ℕ) :
    7 * (∑ M : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ s)),
      (Nat.card {w : ZMod (7 ^ s) × ZMod (7 ^ s) × ZMod (7 ^ s) //
        shearProduct w = M}) ^ 2) = (7 ^ s) ^ 3 * (7 + 6 * s) := by
  rw [sum_squared_fibers]
  exact seven_shear_collision_count s

/-- The exact collision energy at any nonzero coarse modulus, including mixed
prime powers. The uniform distribution on the input triples contributes the
normalizing factor `N⁻⁶` to the squared probability mass. -/
theorem shear_energy_divisors (N : ℕ) [NeZero N] :
    (∑ M : Matrix (Fin 2) (Fin 2) (ZMod N),
      (Nat.card {w : ZMod N × ZMod N × ZMod N // shearProduct w = M}) ^ 2) =
      N ^ 2 * ∑ d ∈ N.divisors, d * Nat.totient (N / d) := by
  rw [sum_squared_fibers, shear_collision_count, gcd_sum_divisors]

/-- The projected three-shear law has counting L² energy at most τ(N)/N³
after normalization. This is the coarse-coordinate bound used before
merging conditional paths at a general modulus. -/
theorem shear_energy_le_tau (N : ℕ) [NeZero N] :
    (∑ M : Matrix (Fin 2) (Fin 2) (ZMod N),
      (Nat.card {w : ZMod N × ZMod N × ZMod N // shearProduct w = M}) ^ 2) ≤
      N ^ 3 * N.divisors.card := by
  have hterm (d : ℕ) (hd : d ∈ N.divisors) : d * Nat.totient (N / d) ≤ N := calc
    _ ≤ d * (N / d) := Nat.mul_le_mul_left d (Nat.totient_le _)
    _ = N := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  rw [shear_energy_divisors]
  calc
    _ ≤ N ^ 2 * ∑ _d ∈ N.divisors, N :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum hterm)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      ring

end Dedekind.CoarseLayer
