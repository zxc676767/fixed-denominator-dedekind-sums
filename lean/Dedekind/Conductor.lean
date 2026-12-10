import Dedekind.ConductorGroup

/-! # Dimension bounds for representations detecting a last congruence layer -/

open scoped TensorProduct

namespace Dedekind.Conductor

open Nonsplit

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The hypothesis and conclusion refer to the actual reduction map and a
genuine complex representation. Irreducibility is unnecessary locally. -/
theorem prime_power_dimension {p : ℕ} [Fact p.Prime] (n : ℕ)
    (ρ : Representation ℂ (SL (p ^ (n+1))) V)
    (h : ∃ g, lastReduction p n g = 1 ∧ ρ g ≠ 1) :
    p ^ (n+1) ≤ 8 * Module.finrank ℂ V :=
  dimension_of_upper_detects n ρ (upper_detects_last n ρ h)

/-- The restricted representation contains a primitive additive character,
with a common nonzero eigenvector for every upper shear in the ring. -/
theorem primitive_upper_character {p : ℕ} [Fact p.Prime] (n : ℕ)
    (ρ : Representation ℂ (SL (p ^ (n+1))) V)
    (h : ∃ g, lastReduction p n g = 1 ∧ ρ g ≠ 1) :
    ∃ χ : AddChar (ZMod (p^(n+1))) ℂ, χ.IsPrimitive ∧
      ∃ v : V, v ≠ 0 ∧ ∀ t, ρ (upperElement (p^(n+1)) t) v = χ t • v := by
  let A : Module.End ℂ V := ρ (upperElement (p^(n+1)) 1)
  have hbig : A ^ (p^(n+1)) = 1 := by dsimp [A]; rw [← map_pow, upperElement_pow_self, map_one]
  have hsmall : A ^ (p^n) ≠ 1 := by dsimp [A]; rw [← map_pow, upper_pow_nat]; exact upper_detects_last n ρ h
  obtain ⟨z, hz, ho⟩ := exists_primitive_eigenvalue n A hbig hsmall
  have hroot : IsPrimitiveRoot z (p^(n+1)) := IsPrimitiveRoot.iff_orderOf.mpr ho
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  refine ⟨AddChar.zmodChar _ hroot.pow_eq_one, AddChar.zmodChar_primitive_of_primitive_root _ hroot,
    v, hv.2, fun t => ?_⟩
  have heq : (upperElement (p^(n+1)) 1)^t.val = upperElement _ t := by rw [upper_pow_nat, ZMod.natCast_zmod_val]
  rw [← heq, map_pow]
  exact hv.pow_apply t.val

/-- On a stable space of functions, it suffices that one function notices
the last level. This formulation also applies to arbitrary finite-dimensional
stable subspaces of representations. -/
theorem stable_subspace_dimension {U : Type*} [AddCommGroup U] [Module ℂ U]
    {p : ℕ} [Fact p.Prime] (n : ℕ) (ρ : Representation ℂ (SL (p ^ (n+1))) U)
    (W : Submodule ℂ U) [FiniteDimensional ℂ W] (stable : ∀ g, W ≤ W.comap (ρ g))
    (h : ∃ g, lastReduction p n g = 1 ∧ ∃ f ∈ W, ρ g f ≠ f) :
    p ^ (n+1) ≤ 8 * Module.finrank ℂ W := by
  apply prime_power_dimension n (ρ.subrepresentation W stable)
  obtain ⟨g, hg, f, hf, hgf⟩ := h
  refine ⟨g, hg, fun he => hgf ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun he (⟨f, hf⟩ : W))

/-- The conductor-to-dimension bounds multiply for two actual local spaces
and their tensor product. -/
theorem tensor_dimension {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {p r : ℕ} [Fact p.Prime] [Fact r.Prime] (n m : ℕ)
    (ρ : Representation ℂ (SL (p ^ (n+1))) V) (τ : Representation ℂ (SL (r ^ (m+1))) W)
    (hρ : ∃ g, lastReduction p n g = 1 ∧ ρ g ≠ 1)
    (hτ : ∃ g, lastReduction r m g = 1 ∧ τ g ≠ 1) :
    p ^ (n+1) * r ^ (m+1) ≤ 8 ^ 2 * Module.finrank ℂ (V ⊗[ℂ] W) := by
  rw [Module.finrank_tensorProduct]
  calc
    _ ≤ (8 * Module.finrank ℂ V) * (8 * Module.finrank ℂ W) :=
      Nat.mul_le_mul (prime_power_dimension n ρ hρ) (prime_power_dimension m τ hτ)
    _ = _ := by ring

end Dedekind.Conductor
