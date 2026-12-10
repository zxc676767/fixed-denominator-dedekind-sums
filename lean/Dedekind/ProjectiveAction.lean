import Dedekind.ProjectiveDiscrepancy
import Dedekind.SpectralShortWalk

/-! # Permutation representation and the low-conductor projection on the projective line -/

open Finset
open scoped Classical InnerProductSpace ComplexConjugate

namespace Dedekind.ProjectiveAction

open Nonsplit (SL)
open ProjectiveFibers

noncomputable section

abbrev Space (M : ℕ) [NeZero M] := EuclideanSpace ℂ (Line M)

private def permIsometry {M : ℕ} [NeZero M] (g : SL M) : Space M ≃ₗᵢ[ℂ] Space M :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (MulAction.toPerm g)

def permRep (M : ℕ) [NeZero M] : Representation ℂ (SL M) (Space M) where
  toFun g := (permIsometry g).toLinearEquiv.toLinearMap
  map_one' := by
    ext v P
    exact congrArg (fun Q : Line M => v Q) ((congrArg (fun g : SL M => g • P)
      (inv_one : (1:SL M)⁻¹=1)).trans (one_smul (SL M) P))
  map_mul' g h := by
    ext v P
    change v ((g*h)⁻¹ • P) = v (h⁻¹ • (g⁻¹ • P))
    exact congrArg (fun Q : Line M => v Q) ((congrArg (fun a : SL M => a • P)
      (mul_inv_rev g h)).trans (mul_smul h⁻¹ g⁻¹ P))

@[simp] theorem permRep_apply {M : ℕ} [NeZero M] (g : SL M) (v : Space M) (P : Line M) :
    permRep M g v P = v (g⁻¹ • P) := rfl

theorem permRep_unitary (M : ℕ) [NeZero M] : SpectralFlattening.Unitary (permRep M) :=
  fun g v w => (permIsometry g).inner_map_map v w

def vector {M : ℕ} [NeZero M] (f : Line M → ℝ) : Space M :=
  WithLp.toLp 2 (fun P => (f P:ℂ))

def chartVector {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : Space M :=
  vector (affineExtension f)

@[simp] theorem vector_apply {M : ℕ} [NeZero M] (f : Line M → ℝ) (P : Line M) :
    vector f P = (f P:ℂ) := rfl

@[simp] theorem chartVector_apply {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (P : Line M) :
    chartVector f P = (affineExtension f P:ℂ) := rfl

def fiberValue {M k : ℕ} [NeZero M] (h : k ∣ M) (v : Space M) (P : Line k) : ℂ :=
  (∑ Q : AllLifts h P, v Q.val) / Nat.card (AllLifts h P)

def low {M k : ℕ} [NeZero M] (h : k ∣ M) (v : Space M) : Space M :=
  WithLp.toLp 2 (fun Q => fiberValue h v (reduce h Q))

/-- Subtracting the exact fiber mean gives zero sum on every fiber. -/
theorem sum_fiber_residual {M k : ℕ} [NeZero M] (h : k ∣ M) (v : Space M) (P : Line k) :
    (∑ Q : AllLifts h P, (v-low h v) Q.val)=0 := by
  change (∑ Q : AllLifts h P, (v Q.val-fiberValue h v (reduce h Q.val)))=0
  rw [Finset.sum_congr rfl (fun (Q : AllLifts h P) _ =>
    congrArg (fun p => v Q.val - fiberValue h v p) Q.property)]
  by_cases hn : Nonempty (AllLifts h P)
  · have hcard : (Nat.card (AllLifts h P):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,fiberValue]
    field_simp
    ring
  · letI : IsEmpty (AllLifts h P) := not_nonempty_iff.mp hn
    simp

private theorem sum_fibers {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M) (f : Line M → ℂ) :
    (∑ P : Line M, f P) = ∑ Q : Line k, ∑ P : AllLifts h Q, f P.val := by
  calc
    _ = ∑ z : (Σ Q, AllLifts h Q), f z.2.val := ((Equiv.sigmaFiberEquiv (reduce h)).sum_comp f).symm
    _ = _ := Fintype.sum_sigma (fun z : (Σ Q, AllLifts h Q) => f z.2.val)

theorem residual_orthogonal {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M) (v w : Space M)
    (hw : ∀ g : (DenseGroup.reduction h).ker, permRep M g.val w=w) :
    ⟪w,v-low h v⟫_ℂ=0 := by
  rw [PiLp.inner_apply,sum_fibers h]
  apply sum_eq_zero
  intro P _
  by_cases hn : Nonempty (AllLifts h P)
  · let z := Classical.choice hn
    have same (Q : AllLifts h P) : w Q.val=w z.val := by
      obtain ⟨a,ha⟩ := (kernel_orbit_iff h Q.val z.val).mpr (Q.property.trans z.property.symm)
      have he := congrArg (fun f : Space M => f z.val) (hw a)
      have hq : a.val⁻¹ • z.val = Q.val :=
        (congrArg (fun p : Line M => a.val⁻¹ • p) ha.symm).trans (inv_smul_smul a.val Q.val)
      change w (a.val⁻¹ • z.val)=w z.val at he
      exact (congrArg (fun p : Line M => w p) hq).symm.trans he
    simp_rw [same]
    simp only [RCLike.inner_apply]
    rw [←Finset.sum_mul,sum_fiber_residual,zero_mul]
  · letI : IsEmpty (AllLifts h P) := not_nonempty_iff.mp hn
    simp

theorem vector_norm_bound {M : ℕ} [NeZero M] (v : Space M) {b : ℝ}
    (hb : 0≤b) (hv : ∀ P, ‖v P‖ ≤ b) :
    ‖v‖ ≤ Real.sqrt (Nat.card (Line M):ℝ)*b := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hb)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ _P : Line M, b^2 := sum_le_sum (fun P _ => pow_le_pow_left₀ (norm_nonneg _) (hv P) 2)
    _ = _ := by simp [nsmul_eq_mul]

theorem empirical_contraction {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hu : SpectralFlattening.Unitary ρ)
    (μ : G → ℝ) (hμ : ∀ g,0≤μ g) (hs : ∑ g, μ g=1) (v : V) :
    ‖SpectralShortWalk.operator ρ μ v‖ ≤ ‖v‖ := by
  rw [SpectralShortWalk.operator_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ g : G, μ g*‖v‖ := by
      apply sum_congr rfl
      intro g _
      have hn : ‖ρ g v‖=‖v‖ := by
        rw [@norm_eq_sqrt_re_inner ℂ _ _ _ _ (ρ g v), hu,
          ← @norm_eq_sqrt_re_inner ℂ _ _ _ _ v]
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hμ g),hn]
    _ = _ := by rw [←sum_mul,hs,one_mul]
    _ ≤ _ := le_rfl

/-- The signed indicator of one interval after removing its Lebesgue mean
on the affine chart. -/
def intervalVector (M : ℕ) [NeZero M] (l r : ℝ) : Space M :=
  chartVector (fun x : ZMod M => (if l ≤ (x.val:ℝ)/M ∧ (x.val:ℝ)/M < r then 1 else 0)-(r-l))

theorem fiberValue_interval {M k : ℕ} [NeZero M] (h : k ∣ M) (P : Line k) (l r : ℝ) :
    fiberValue h (intervalVector M l r) P = (centeredFiberMean h P l r:ℂ) := by
  rw [centeredFiberMean_eq_average]
  simp [fiberValue,intervalVector]

def intervalTest {ι : Type*} (M : ℕ) [NeZero M] (S : Finset ι) (w l r : ι → ℝ) : Space M :=
  ∑ i ∈ S, (w i:ℂ) • intervalVector M (l i) (r i)

theorem space_sum_apply {ι : Type*} {M : ℕ} [NeZero M] (S : Finset ι)
    (v : ι → Space M) (P : Line M) : (∑ i ∈ S, v i) P = ∑ i ∈ S, v i P := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp only [sum_insert hj,PiLp.add_apply,ih]

theorem low_test_pointwise {ι : Type*} {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M)
    (S : Finset ι) (w l r : ι → ℝ) (hi : ∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) (Q : Line M) :
    ‖low h (intervalTest M S w l r) Q‖ ≤ (∑ i ∈ S, |w i|)*(2*(k:ℝ)/M) := by
  let P := reduce h Q
  have hlin : fiberValue h (intervalTest M S w l r) P =
      ∑ i ∈ S, (w i:ℂ)*fiberValue h (intervalVector M (l i) (r i)) P := by
    unfold fiberValue intervalTest
    simp only [space_sum_apply,PiLp.smul_apply,smul_eq_mul]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro i _
    rw [←mul_sum,mul_div_assoc]
  change ‖fiberValue h (intervalTest M S w l r) P‖ ≤ _
  rw [hlin]
  simp_rw [fiberValue_interval]
  simp only [←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact centered_test_bound h P S w l r hi

theorem low_test_norm {ι : Type*} {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M)
    (S : Finset ι) (w l r : ι → ℝ) (hi : ∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) :
    ‖low h (intervalTest M S w l r)‖ ≤ Real.sqrt (Nat.card (Line M):ℝ)*
      ((∑ i ∈ S, |w i|)*(2*(k:ℝ)/M)) :=
  vector_norm_bound _ (by positivity) (low_test_pointwise h S w l r hi)

end
end Dedekind.ProjectiveAction
