import Mathlib

/-! # Counting-measure flattening on a finite group

For a finite-dimensional irreducible unitary representation of a finite group, the
operator norm of a weighted group sum is bounded by the counting-measure ℓ² norm
of its weights times the square root of the group order divided by the dimension.
The weights may be complex and the representation need not be faithful.
-/

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace Dedekind.SpectralFlattening

variable {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- Irreducibility expressed in terms of invariant complex subspaces. -/
def Irreducible (ρ : Representation ℂ G V) : Prop :=
  ∀ W : Submodule ℂ V, (∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Preservation of the given Hermitian inner product by each group element. -/
def Unitary (ρ : Representation ℂ G V) : Prop :=
  ∀ (g : G) (v w : V), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ

/-- The orbit frame operator, using counting measure on the group. -/
noncomputable def orbitFrame (ρ : Representation ℂ G V) (v : V) : V →ₗ[ℂ] V :=
  ∑ g : G, (innerₛₗ ℂ (ρ g v)).smulRight (ρ g v)

omit [FiniteDimensional ℂ V] [Nontrivial V] in
theorem orbitFrame_apply (ρ : Representation ℂ G V) (v x : V) :
    orbitFrame ρ v x = ∑ g : G, ⟪ρ g v, x⟫_ℂ • ρ g v := by
  classical
  simp [orbitFrame, LinearMap.sum_apply, innerₛₗ_apply]

omit [FiniteDimensional ℂ V] [Nontrivial V] in
theorem orbitFrame_commutes (ρ : Representation ℂ G V) (hu : Unitary ρ) (v : V)
    (h : G) (x : V) : orbitFrame ρ v (ρ h x) = ρ h (orbitFrame ρ v x) := by
  classical
  rw [orbitFrame_apply, orbitFrame_apply, map_sum]
  let f := fun g : G => ⟪ρ g v, ρ h x⟫_ℂ • ρ g v
  calc
    ∑ g : G, f g = ∑ g : G, f (h * g) := (Equiv.sum_comp (Equiv.mulLeft h) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [f, map_mul, Module.End.mul_apply, hu h, map_smul]

omit [Fintype G] in
theorem commuting_map_eq_scalar (ρ : Representation ℂ G V) (hi : Irreducible ρ)
    (A : V →ₗ[ℂ] V) (hA : ∀ g x, A (ρ g x) = ρ g (A x)) :
    ∃ c : ℂ, A = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  have htop : Module.End.eigenspace A c = ⊤ := by
    apply (hi (Module.End.eigenspace A c) ?_).resolve_left (Module.End.hasEigenvalue_iff.mp hc)
    intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hA, hx, map_smul]
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  apply Module.End.mem_eigenspace_iff.mp
  rw [htop]
  exact Submodule.mem_top

omit [Nontrivial V] in
theorem trace_orbitFrame (ρ : Representation ℂ G V) (hu : Unitary ρ) (v : V) :
    LinearMap.trace ℂ V (orbitFrame ρ v) =
      (Fintype.card G : ℂ) * (‖v‖ : ℂ) ^ 2 := by
  classical
  calc
    _ = ∑ g : G, ⟪ρ g v, ρ g v⟫_ℂ := by simp [orbitFrame, innerₛₗ_apply]
    _ = ∑ _g : G, ⟪v, v⟫_ℂ := Finset.sum_congr rfl fun g _ => hu g v v
    _ = _ := by simp [inner_self_eq_norm_sq_to_K]

/-- The sum of the orbit projections is a scalar operator, including when the
generating vector is zero. -/
theorem orbitFrame_eq (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (hi : Irreducible ρ) (v : V) :
    orbitFrame ρ v =
      (((Fintype.card G : ℂ) / (Module.finrank ℂ V : ℂ)) * (‖v‖ : ℂ) ^ 2) •
        LinearMap.id := by
  obtain ⟨c, hc⟩ := commuting_map_eq_scalar ρ hi _ (orbitFrame_commutes ρ hu v)
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Module.finrank_pos : 0 < Module.finrank ℂ V))
  have ht := trace_orbitFrame ρ hu v
  rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  have hscalar : c =
      (Fintype.card G : ℂ) / (Module.finrank ℂ V : ℂ) * (‖v‖ : ℂ) ^ 2 := by
    field_simp [hd]
    linear_combination ht
  rw [hc, hscalar]

/-- Schur orthogonality for the squared modulus of one matrix coefficient. -/
theorem sum_sq_matrixCoeff (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (hi : Irreducible ρ) (v x : V) :
    ∑ g : G, ‖⟪ρ g v, x⟫_ℂ‖ ^ 2 =
      ((Fintype.card G : ℝ) / Module.finrank ℂ V) * ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ⟪x, orbitFrame ρ v x⟫_ℂ := by
      rw [orbitFrame_apply, inner_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [inner_smul_right, ← inner_conj_symm x (ρ g v)]
      exact (Complex.mul_conj' _).symm
    _ = _ := by
      rw [orbitFrame_eq ρ hu hi]
      simp [inner_self_eq_norm_sq_to_K]

/-- The ℓ² norm for counting measure, with no division by the group order. -/
noncomputable def countingL2 (μ : G → ℂ) : ℝ := Real.sqrt (∑ g : G, ‖μ g‖ ^ 2)

/-- The finite group Fourier operator at the given representation. -/
noncomputable def fourierOperator (ρ : Representation ℂ G V) (μ : G → ℂ) : V →L[ℂ] V :=
  (∑ g : G, μ g • ρ g).toContinuousLinearMap

omit [Nontrivial V] in
theorem fourierOperator_apply (ρ : Representation ℂ G V) (μ : G → ℂ) (v : V) :
    fourierOperator ρ μ v = ∑ g : G, μ g • ρ g v := by
  classical
  simp [fourierOperator]

theorem fourier_matrixCoeff_le (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (hi : Irreducible ρ) (μ : G → ℂ) (v x : V) :
    ‖⟪fourierOperator ρ μ v, x⟫_ℂ‖ ≤
      Real.sqrt ((Fintype.card G : ℝ) / Module.finrank ℂ V) * countingL2 μ * ‖v‖ * ‖x‖ := by
  classical
  calc
    _ = ‖∑ g : G, conj (μ g) * ⟪ρ g v, x⟫_ℂ‖ := by
      simp [fourierOperator_apply, mul_comm]
    _ ≤ ∑ g : G, ‖μ g‖ * ‖⟪ρ g v, x⟫_ℂ‖ := by
      simpa using (norm_sum_le (Finset.univ : Finset G)
        (fun g => conj (μ g) * ⟪ρ g v, x⟫_ℂ))
    _ ≤ countingL2 μ * Real.sqrt (∑ g : G, ‖⟪ρ g v, x⟫_ℂ‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun g => ‖μ g‖) (fun g => ‖⟪ρ g v, x⟫_ℂ‖)
    _ = _ := by
      rw [sum_sq_matrixCoeff ρ hu hi,
        Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card G : ℝ) / Module.finrank ℂ V * ‖v‖ ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card G : ℝ) / Module.finrank ℂ V),
        Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg x)]
      ring

/-- Counting-measure flattening bounds the genuine complex operator norm on
every irreducible unitary representation. -/
theorem fourierOperator_norm_le (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (hi : Irreducible ρ) (μ : G → ℂ) :
    ‖fourierOperator ρ μ‖ ≤
      Real.sqrt ((Fintype.card G : ℝ) / Module.finrank ℂ V) * countingL2 μ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro v
  let z := fourierOperator ρ μ v
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have he := fourier_matrixCoeff_le ρ hu hi μ v z
  change ‖⟪z, z⟫_ℂ‖ ≤ _ at he
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp
  simpa [inner_self_eq_norm_sq_to_K, countingL2, pow_two, mul_comm ‖z‖] using he

/-- The normalized flattening input and any positive lower bound on the
representation dimension give an inverse square root in that lower bound. -/
theorem fourierOperator_norm_le_of_flattening (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (hi : Irreducible ρ) (μ : G → ℂ) {K D : ℝ} (hD : 0 < D)
    (hdim : D ≤ Module.finrank ℂ V)
    (hflat : Real.sqrt (Fintype.card G : ℝ) * countingL2 μ ≤ K) :
    ‖fourierOperator ρ μ‖ ≤ K / Real.sqrt D := by
  have hK : 0 ≤ K :=
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hflat
  calc
    _ ≤ Real.sqrt ((Fintype.card G : ℝ) / Module.finrank ℂ V) * countingL2 μ :=
      fourierOperator_norm_le ρ hu hi μ
    _ = (Real.sqrt (Fintype.card G : ℝ) * countingL2 μ) /
        Real.sqrt (Module.finrank ℂ V : ℝ) := by
      rw [Real.sqrt_div (by positivity)]
      ring
    _ ≤ K / Real.sqrt (Module.finrank ℂ V : ℝ) :=
      div_le_div_of_nonneg_right hflat (Real.sqrt_nonneg _)
    _ ≤ K / Real.sqrt D :=
      div_le_div_of_nonneg_left hK (Real.sqrt_pos.mpr hD) (Real.sqrt_le_sqrt hdim)

/-- Convolution with counting measure in the order corresponding to operator
composition (the right factor acts first). -/
noncomputable def countingConvolution (μ ν : G → ℂ) (k : G) : ℂ :=
  ∑ g : G, μ g * ν (g⁻¹ * k)

omit [Nontrivial V] in
theorem fourierOperator_convolution (ρ : Representation ℂ G V) (μ ν : G → ℂ) :
    fourierOperator ρ (countingConvolution μ ν) =
      (fourierOperator ρ μ).comp (fourierOperator ρ ν) := by
  classical
  ext v
  calc
    _ = ∑ k : G, ∑ g : G, (μ g * ν (g⁻¹ * k)) • ρ k v := by
      simp only [fourierOperator_apply, countingConvolution, Finset.sum_smul]
    _ = ∑ g : G, ∑ k : G, (μ g * ν (g⁻¹ * k)) • ρ k v := Finset.sum_comm
    _ = ∑ g : G, ∑ h : G, (μ g * ν h) • ρ (g * h) v := by
      apply Finset.sum_congr rfl
      intro g _
      let f := fun k : G => (μ g * ν (g⁻¹ * k)) • ρ k v
      calc
        ∑ k : G, f k = ∑ h : G, f (g * h) := (Equiv.sum_comp (Equiv.mulLeft g) f).symm
        _ = _ := by simp [f]
    _ = _ := by
      simp only [ContinuousLinearMap.comp_apply, fourierOperator_apply, map_sum, map_smul,
        Finset.smul_sum, smul_smul, map_mul, Module.End.mul_apply]
      rw [Finset.sum_comm]
      simp only [mul_comm]

theorem convolution_operator_norm_le (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (hi : Irreducible ρ) (μ ν : G → ℂ) :
    ‖(fourierOperator ρ μ).comp (fourierOperator ρ ν)‖ ≤
      Real.sqrt ((Fintype.card G : ℝ) / Module.finrank ℂ V) *
        countingL2 (countingConvolution μ ν) := by
  rw [← fourierOperator_convolution]
  exact fourierOperator_norm_le ρ hu hi _

end Dedekind.SpectralFlattening
