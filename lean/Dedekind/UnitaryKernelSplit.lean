import Dedekind.SpectralFlattening

/-! # Irreducible Fourier bounds on the orthogonal complement of kernel invariants -/

open scoped BigOperators InnerProductSpace

namespace Dedekind.UnitaryKernelSplit
open SpectralFlattening

universe u v

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev Stable (ρ : Representation ℂ G V) (P : Submodule ℂ V) : Prop :=
  ∀ g, P ≤ P.comap (ρ g)

noncomputable abbrev fixedSpace (ρ : Representation ℂ G V) (K : Subgroup G) : Submodule ℂ V :=
  Representation.invariants (ρ.comp K.subtype)

theorem mem_fixedSpace {ρ : Representation ℂ G V} {K : Subgroup G} {x : V} :
    x ∈ fixedSpace ρ K ↔ ∀ g ∈ K, ρ g x=x :=
  ⟨fun h g hg => h ⟨g,hg⟩, fun h g => h g.val g.property⟩

theorem mem_fixedSpace_orthogonal {ρ : Representation ℂ G V} {K : Subgroup G} {v : V} :
    v ∈ (fixedSpace ρ K)ᗮ ↔ ∀ w : V, (∀ g ∈ K, ρ g w=w) → ⟪w,v⟫_ℂ=0 := by
  simp only [Submodule.mem_orthogonal, mem_fixedSpace]

theorem unitary_subrepresentation (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (P : Submodule ℂ V) (hP : Stable ρ P) : Unitary (ρ.subrepresentation P hP) :=
  fun g x y => hu g x.val y.val

theorem stable_orthogonal (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (P : Submodule ℂ V) (hP : Stable ρ P) : Stable ρ Pᗮ := by
  intro g x hx y hy
  have h := hu g (ρ g⁻¹ y) x
  rw [Representation.self_inv_apply] at h
  exact h.trans ((P.mem_orthogonal x).mp hx _ (hP g⁻¹ hy))

theorem stable_fixedSpace_orthogonal (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (K : Subgroup G) [K.Normal] : Stable ρ (fixedSpace ρ K)ᗮ :=
  stable_orthogonal ρ hu _ (Representation.le_comap_invariants ρ K)

variable [Fintype G] [FiniteDimensional ℂ V]

theorem fourierOperator_subtype (ρ : Representation ℂ G V) (P : Submodule ℂ V)
    (hP : Stable ρ P) (μ : G → ℂ) (x : P) :
    ((fourierOperator (ρ.subrepresentation P hP) μ x : P) : V) = fourierOperator ρ μ x.val := by
  classical
  change P.subtype (fourierOperator _ _ _) = _
  rw [fourierOperator_apply, map_sum, fourierOperator_apply]
  apply Finset.sum_congr rfl
  intro g _
  rfl

theorem fourierOperator_mem (ρ : Representation ℂ G V) (P : Submodule ℂ V)
    (hP : Stable ρ P) (μ : G → ℂ) {x : V} (hx : x ∈ P) : fourierOperator ρ μ x ∈ P := by
  rw [fourierOperator_apply]
  exact P.sum_mem fun g _ => P.smul_mem _ (hP g hx)

/-- The only spectral hypothesis is a bound on actual irreducible subspaces of V
on which at least one element of K acts nontrivially. -/
def IrrepBound (ρ : Representation ℂ G V) (K : Subgroup G) (μ : G → ℂ) (b : ℝ) : Prop :=
  ∀ (P : Submodule ℂ V) (hP : Stable ρ P), P ≠ ⊥ →
    Irreducible (ρ.subrepresentation P hP) →
    (∃ k ∈ K, (ρ.subrepresentation P hP) k ≠ 1) →
    ‖fourierOperator (ρ.subrepresentation P hP) μ‖ ≤ b

omit [Fintype G] [FiniteDimensional ℂ V] in
private theorem proper_stable_subspace (ρ : Representation ℂ G V) {P : Submodule ℂ V}
    (hP : Stable ρ P) (hn : ¬Irreducible (ρ.subrepresentation P hP)) :
    ∃ A : Submodule ℂ V, A < P ∧ A ≠ ⊥ ∧ Stable ρ A := by
  classical
  unfold SpectralFlattening.Irreducible at hn
  push_neg at hn
  obtain ⟨T, ht, ht0, htt⟩ := hn
  let A := T.map P.subtype
  have hinj := Submodule.map_injective_of_injective P.subtype_injective
  have hne : A≠P := by
    intro he
    exact htt (hinj (he.trans P.map_subtype_top.symm))
  have hnot : A≠⊥ := by
    intro he
    exact ht0 (hinj (he.trans (Submodule.map_bot P.subtype).symm))
  refine ⟨A, lt_of_le_of_ne (P.map_subtype_le T) hne, hnot, ?_⟩
  intro g x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨(ρ.subrepresentation P hP) g y, ht g y hy, rfl⟩

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem detects_of_high (ρ : Representation ℂ G V) (K : Subgroup G)
    {P : Submodule ℂ V} (hP : Stable ρ P) (hnot : P ≠ ⊥) (hh : P ≤ (fixedSpace ρ K)ᗮ) :
    ∃ k ∈ K, (ρ.subrepresentation P hP) k ≠ 1 := by
  classical
  by_contra! hn
  obtain ⟨x, hx, hx0⟩ := P.ne_bot_iff.mp hnot
  have hfixed : x ∈ fixedSpace ρ K := by
    apply mem_fixedSpace.mpr
    intro k hk
    exact congrArg Subtype.val (LinearMap.congr_fun (hn k hk) (⟨x,hx⟩ : P))
  exact hx0 (inner_self_eq_zero.mp (((fixedSpace ρ K).mem_orthogonal _).mp (hh hx) x hfixed))

omit [FiniteDimensional ℂ V] in
private theorem orthogonal_bound (F : V →L[ℂ] V) {b : ℝ} (hb : 0 ≤ b) {x y : V}
    (hxy : ⟪x,y⟫_ℂ=0) (hFxy : ⟪F x,F y⟫_ℂ=0)
    (hx : ‖F x‖ ≤ b*‖x‖) (hy : ‖F y‖ ≤ b*‖y‖) :
    ‖F (x+y)‖ ≤ b*‖x+y‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  have hf : ‖F x + F y‖^2 = ‖F x‖^2 + ‖F y‖^2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hFxy
  have hv : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxy
  rw [map_add, hf, mul_pow, hv]
  have hx' := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (norm_nonneg _) hy 2
  nlinarith only [hx', hy']

/-- No decomposition or list of constituents is part of the hypotheses. Splitting
a reducible invariant subspace and descending in its dimension proves the bound. -/
theorem fourier_bound_on_stable (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (H : Submodule ℂ V) (hH : Stable ρ H) (μ : G → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hblocks : ∀ (P : Submodule ℂ V) (hP : Stable ρ P), P ≠ ⊥ →
      Irreducible (ρ.subrepresentation P hP) → P ≤ H →
      ‖fourierOperator (ρ.subrepresentation P hP) μ‖ ≤ b)
    {v : V} (hv : v ∈ H) : ‖fourierOperator ρ μ v‖ ≤ b*‖v‖ := by
  classical
  let F := fourierOperator ρ μ
  have hall : ∀ n : ℕ, ∀ (P : Submodule ℂ V), Module.finrank ℂ P = n → Stable ρ P →
      P ≤ H → ∀ x ∈ P, ‖F x‖ ≤ b*‖x‖ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hdim hP hPH x hx
      by_cases hzero : P=⊥
      · rw [hzero, Submodule.mem_bot] at hx
        simp [hx]
      by_cases hi : Irreducible (ρ.subrepresentation P hP)
      · have hnorm := hblocks P hP hzero hi hPH
        let y : P := ⟨x,hx⟩
        have hpoint := (fourierOperator (ρ.subrepresentation P hP) μ).le_opNorm y
        apply le_trans _ (mul_le_mul_of_nonneg_right hnorm (norm_nonneg y))
        change ‖F x‖ ≤ _
        rw [← fourierOperator_subtype ρ P hP μ y]
        exact hpoint
      obtain ⟨A, hAP, hA0, hA⟩ := proper_stable_subspace ρ hP hi
      let B := P ⊓ Aᗮ
      have hB : Stable ρ B := by
        intro g y hy
        exact ⟨hP g hy.1, stable_orthogonal ρ hu A hA g hy.2⟩
      have hBP : B < P := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro he
        obtain ⟨y, hy, hy0⟩ := A.ne_bot_iff.mp hA0
        have hyB : y ∈ B := he ▸ hAP.le hy
        exact hy0 (inner_self_eq_zero.mp ((A.mem_orthogonal _).mp hyB.2 y hy))
      have hAdim : Module.finrank ℂ A < n := hdim ▸ Submodule.finrank_lt_finrank_of_lt hAP
      have hBdim : Module.finrank ℂ B < n := hdim ▸ Submodule.finrank_lt_finrank_of_lt hBP
      obtain ⟨y, hy, z, hz, hsum⟩ := A.exists_add_mem_mem_orthogonal x
      have hzP : z ∈ P := by
        have hsub := P.sub_mem hx (hAP.le hy)
        simpa [hsum] using hsub
      have hzB : z ∈ B := ⟨hzP, hz⟩
      have hyEst := ih _ hAdim A rfl hA (hAP.le.trans hPH) y hy
      have hzEst := ih _ hBdim B rfl hB (hBP.le.trans hPH) z hzB
      have hFy := fourierOperator_mem ρ A hA μ hy
      have hFz := fourierOperator_mem ρ B hB μ hzB
      rw [hsum]
      exact orthogonal_bound F hb ((A.mem_orthogonal _).mp hz y hy)
        ((A.mem_orthogonal _).mp hFz.2 (F y) hFy) hyEst hzEst
  exact hall _ H rfl hH le_rfl v hv

theorem fourier_bound_on_fixed_orthogonal (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (K : Subgroup G) [K.Normal] (μ : G → ℂ) {b : ℝ} (hb : 0 ≤ b) (hblocks : IrrepBound ρ K μ b)
    {v : V} (hv : v ∈ (fixedSpace ρ K)ᗮ) : ‖fourierOperator ρ μ v‖ ≤ b*‖v‖ :=
  fourier_bound_on_stable ρ hu _ (stable_fixedSpace_orthogonal ρ hu K) μ hb
    (fun P hP hne hi hh => hblocks P hP hne hi (detects_of_high ρ K hP hne hh)) hv

theorem fourier_norm_on_fixed_orthogonal (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (K : Subgroup G) [K.Normal] (μ : G → ℂ) {b : ℝ} (hb : 0 ≤ b) (hblocks : IrrepBound ρ K μ b) :
    ‖fourierOperator (ρ.subrepresentation (fixedSpace ρ K)ᗮ (stable_fixedSpace_orthogonal ρ hu K)) μ‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  have he := fourierOperator_subtype ρ _ (stable_fixedSpace_orthogonal ρ hu K) μ v
  change ‖((_ : (fixedSpace ρ K)ᗮ) : V)‖ ≤ b*‖(v : V)‖
  rw [he]
  exact fourier_bound_on_fixed_orthogonal ρ hu K μ hb hblocks v.property

/-- A bound stated for all nonzero finite-dimensional unitary irreducible
representations of G that detect K. -/
def AllIrrepBound.{w} (K : Subgroup G) (μ : G → ℂ) (b : ℝ) : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] (σ : Representation ℂ G E), Unitary σ → SpectralFlattening.Irreducible σ →
    (∃ k ∈ K, σ k ≠ 1) → ‖fourierOperator σ μ‖ ≤ b

theorem irrepBound_of_all (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (K : Subgroup G) (μ : G → ℂ) {b : ℝ} (hall : AllIrrepBound.{v,u} K μ b) :
    IrrepBound ρ K μ b := by
  intro P hP hnonzero hirred hdetect
  letI : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hnonzero
  exact hall (ρ.subrepresentation P hP) (unitary_subrepresentation ρ hu P hP) hirred hdetect

/-- Transfer a bound for all irreducibles to a single vector, specified by its
inner products with vectors fixed by the subgroup. -/
theorem fourier_bound_of_inner_fixed_zero (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (K : Subgroup G) [K.Normal] (μ : G → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hall : AllIrrepBound.{v,u} K μ b) {v : V}
    (horth : ∀ w : V, (∀ g ∈ K, ρ g w = w) → ⟪w,v⟫_ℂ = 0) :
    ‖fourierOperator ρ μ v‖ ≤ b * ‖v‖ :=
  fourier_bound_on_fixed_orthogonal ρ hu K μ hb (irrepBound_of_all ρ hu K μ hall)
    (mem_fixedSpace_orthogonal.mpr horth)

end Dedekind.UnitaryKernelSplit
