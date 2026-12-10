import Dedekind.SpectralShortWalkLaw
import Dedekind.SpectralFlattening
import Dedekind.SLCardinality

/-! # Powers of the operator associated to the short walk -/

open scoped BigOperators InnerProductSpace Classical

namespace Dedekind.SpectralShortWalk

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open WeightedBSG (l2 conv)
open ProjectedWalk (doubles)
open SpectralFlattening

noncomputable section

variable {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The group algebra operator for a real mass function. -/
def operator (ρ : Representation ℂ G V) (f : G → ℝ) : V →L[ℂ] V :=
  fourierOperator ρ (fun g => (f g : ℂ))

theorem operator_apply (ρ : Representation ℂ G V) (f : G → ℝ) (v : V) :
    operator ρ f v = ∑ g, (f g : ℂ) • ρ g v := fourierOperator_apply _ _ _

theorem empirical_operator_apply {I : Type*} [Fintype I] (ρ : Representation ℂ G V)
    (f : I → G) (v : V) : operator ρ (empirical f) v =
      (Fintype.card I : ℂ)⁻¹ • ∑ i : I, ρ (f i) v := by
  classical
  rw [operator_apply]
  simp only [empirical, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← smul_smul, ← Finset.smul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun i (_ : i ∈ (Finset.univ : Finset I)) => Finset.mem_univ (f i))
    (fun i => ρ (f i) v)]
  apply Finset.sum_congr rfl
  intro g _
  have he := Finset.sum_congr (s₁ := Finset.univ.filter (fun i => f i = g)) rfl
    (fun i hi => congrArg (fun x => ρ x v) (Finset.mem_filter.mp hi).2)
  rw [he, Finset.sum_const]
  exact Nat.cast_smul_eq_nsmul ℂ _ _

/-- The actual operator is the normalized double sum over the integer
representatives `0,…,H-1` of the two parameters. -/
theorem sigma_operator_apply (H M : ℕ) [NeZero H] [NeZero M]
    (ρ : Representation ℂ (SL M) V) (v : V) : operator ρ (sigma H M) v =
      ((H : ℂ)^2)⁻¹ • ∑ i : ZMod H, ∑ j : ZMod H,
        ρ (Nonsplit.upperElement M (j.val : ZMod M) * Conductor.weyl M *
          Nonsplit.upperElement M (i.val : ZMod M)) v := by
  rw [sigma, empirical_operator_apply]
  simp [Fintype.card_prod, Fintype.sum_prod_type, ZMod.card, doubleTranslation, pow_two]

theorem operator_convolution (ρ : Representation ℂ G V) (f h : G → ℝ) :
    operator ρ (conv f h) = operator ρ f * operator ρ h := by
  have he : (fun z => (conv f h z : ℂ)) =
      countingConvolution (fun z => (f z : ℂ)) (fun z => (h z : ℂ)) := by
    funext z
    simp [conv, countingConvolution]
  rw [operator, he, fourierOperator_convolution]
  rfl

theorem operator_doubles (ρ : Representation ℂ G V) (f : G → ℝ) (k : ℕ) :
    operator ρ (doubles f k) = (operator ρ f) ^ (2 ^ k) := by
  induction k with
  | zero => simp [doubles]
  | succ k ih =>
    rw [doubles, operator_convolution, ih, pow_succ 2 k, pow_mul, pow_two]

theorem operator_reflect [CompleteSpace V] (ρ : Representation ℂ G V) (hu : Unitary ρ)
    (f : G → ℝ) : operator ρ (reflect f) = star (operator ρ f) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [operator_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    Complex.conj_ofReal]
  let b := fun g : G => (f g⁻¹ : ℂ) * ⟪y, ρ g x⟫_ℂ
  calc
    ∑ g : G, b g = ∑ g : G, b g⁻¹ := (Equiv.sum_comp (Equiv.inv G) b).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      have he := hu g y (ρ g⁻¹ x)
      rw [Representation.self_inv_apply] at he
      simp [b, he]

theorem shortWalk_operator [CompleteSpace V] (H M : ℕ) [NeZero H] [NeZero M]
    (ρ : Representation ℂ (SL M) V) (hu : Unitary ρ) :
    operator ρ (empirical (shortWalk H M)) =
      star (operator ρ (sigma H M)) * operator ρ (sigma H M) := by
  rw [shortWalk_law, operator_convolution, operator_reflect ρ hu]

theorem norm_shortWalk_doubles (H M : ℕ) [NeZero H] [NeZero M]
    (ρ : Representation ℂ (SL M) V) (hu : Unitary ρ) (k : ℕ) :
    ‖operator ρ (doubles (empirical (shortWalk H M)) k)‖ =
      ‖operator ρ (sigma H M)‖ ^ (2 ^ (k+1)) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  rw [operator_doubles, shortWalk_operator H M ρ hu, (IsSelfAdjoint.star_mul_self _).norm_pow_two_pow,
    CStarRing.norm_star_mul_self, ← pow_two, ← pow_mul, ← pow_succ']

omit [Group G] in
theorem countingL2_real (f : G → ℝ) : countingL2 (fun g => (f g : ℂ)) = l2 f := by
  simp [countingL2, l2]

theorem finite_power_bound [Nontrivial V] (H M : ℕ) [NeZero H] [NeZero M]
    (ρ : Representation ℂ (SL M) V) (hu : Unitary ρ) (hi : Irreducible ρ) (k : ℕ) :
    ‖operator ρ (sigma H M)‖ ^ (2 ^ (k+1)) ≤
      Real.sqrt ((Fintype.card (SL M) : ℝ) / Module.finrank ℂ V) *
        l2 (doubles (empirical (shortWalk H M)) k) := by
  rw [← norm_shortWalk_doubles H M ρ hu]
  simpa only [operator, countingL2_real] using
    fourierOperator_norm_le ρ hu hi
      (fun g => (doubles (empirical (shortWalk H M)) k g : ℂ))

/-- A finite counting-norm upper bound gives a power saving in every
high-dimensional irreducible unitary representation at this modulus. -/
theorem norm_of_counting_bound {M H k : ℕ} [NeZero M] [NeZero H] {θ : ℝ}
    (hf : l2 (doubles (empirical (shortWalk H M)) k)≤(M:ℝ)^(-(3/2:ℝ)+θ/4))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (ρ : Representation ℂ (SL M) E)
    (hu : Unitary ρ) (hi : Irreducible ρ) (hd : (M:ℝ)^θ≤Module.finrank ℂ E) :
    ‖operator ρ (sigma H M)‖ ≤ (M:ℝ)^(-(θ/4)/((2^(k+1):ℕ):ℝ)) := by
  let P : ℕ := 2^(k+1)
  have hP : 0<P := by dsimp [P]; positivity
  have hp : (0:ℝ)<M := Nat.cast_pos.mpr (NeZero.pos M)
  have hs : Real.sqrt ((M:ℝ)^θ)=(M:ℝ)^(θ/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]; congr 1; ring
  have hcard : (Fintype.card (SL M):ℝ)≤(M:ℝ)^3 := by
    exact_mod_cast (Nat.card_eq_fintype_card (α:=SL M)).symm.trans_le (SLCardinality.sl_card_upper M (NeZero.pos M))
  have hroot : Real.sqrt ((M:ℝ)^3)=(M:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul hp.le]; norm_num
  have Hpower : ‖operator ρ (sigma H M)‖^P≤(M:ℝ)^(θ/4)/Real.sqrt (Module.finrank ℂ E:ℝ) := by
    rw [show P=2^(k+1) by rfl,←SpectralShortWalk.norm_shortWalk_doubles H M ρ hu]
    apply SpectralFlattening.fourierOperator_norm_le_of_flattening ρ hu hi _ (Nat.cast_pos.mpr Module.finrank_pos) le_rfl
    rw [SpectralShortWalk.countingL2_real]
    calc
      _ ≤ Real.sqrt ((M:ℝ)^3)*(M:ℝ)^(-(3/2:ℝ)+θ/4) :=
        mul_le_mul (Real.sqrt_le_sqrt hcard) hf (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [hroot,←Real.rpow_add hp]; congr 1; ring
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hp.le _) hP.ne').mp
  apply Hpower.trans
  calc
    _ ≤ (M:ℝ)^(θ/4)/Real.sqrt ((M:ℝ)^θ) := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hp.le _) (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)) (Real.sqrt_le_sqrt hd)
    _ = _ := by
      rw [hs,←Real.rpow_sub hp,←Real.rpow_mul_natCast hp.le]
      congr 1
      change θ/4-θ/2=(-(θ/4)/(P:ℝ))*(P:ℝ)
      field_simp
      ring

end
end Dedekind.SpectralShortWalk
