import Dedekind.ProjectiveAction
import Dedekind.PrimeConductorReductionDecay
import Dedekind.UnitaryKernelSplit

/-! # Short-translation mixing on centered affine interval tests modulo powers of seven -/

open Filter Finset
open scoped Classical Topology InnerProductSpace

namespace Dedekind.ProjectiveAction

open ProjectiveFibers
open SpectralShortWalk (operator sigma)
open UnitaryKernelSplit

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Once the modulus is large the bound applies simultaneously to every
eligible cutoff, every finite interval family and all its real coefficients. -/
theorem eventual_interval_operator (L : ℕ) (hL : 0<L) (θ : ℝ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), m ≤ n →
      ((7:ℝ)^n)^θ ≤ (7:ℝ)^(m+1) → ∀ {ι : Type*} (S : Finset ι) (w l r : ι → ℝ),
      (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) →
      let M := 7^n
      let v := intervalTest M S w l r
      let a := Real.sqrt (Nat.card (Line M):ℝ)*((∑ i ∈ S, |w i|)*(2*(7:ℝ)^m/M))
      ‖operator (permRep M) (sigma (7^(n/L)) M) v‖ ≤ ((7:ℝ)^n)^(-ε)*(‖v‖+a)+a := by
  obtain ⟨ε,hε,hdecay⟩ := PrimeConductorReduction.eventual_kernel_detection_decay.{0} L hL θ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [hdecay] with n hn
  intro m hm hcut ι S w l r hi
  dsimp only
  let M : ℕ := 7^n
  let h := pow_dvd_pow 7 hm
  let ρ := permRep M
  let K := (DenseGroup.reduction h).ker
  let μ := sigma (7^(n/L)) M
  let T := operator ρ μ
  let v := intervalTest M S w l r
  let a := Real.sqrt (Nat.card (Line M):ℝ)*((∑ i ∈ S, |w i|)*(2*(7:ℝ)^m/M))
  let b := ((7:ℝ)^n)^(-ε)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hμ := SpectralShortWalk.sigma_probability (7^(n/L)) M
  have hu := permRep_unitary M
  have hall : AllIrrepBound.{0,0} K (fun g => (μ g:ℂ)) b := by
    intro E _ _ _ _ τ hU hI hd
    exact hn τ hU hI m hm hcut hd
  have hhigh : ‖T (v-low h v)‖ ≤ b*‖v-low h v‖ :=
    fourier_bound_of_inner_fixed_zero ρ hu K _ hb hall
      (fun w hw => residual_orthogonal h v w (fun g => hw g.val g.property))
  have hlow : ‖low h v‖ ≤ a := by
    simpa only [a,v,M,Nat.cast_pow,Nat.cast_ofNat] using low_test_norm h S w l r hi
  change ‖T v‖ ≤ b*(‖v‖+a)+a
  calc
    _ = ‖T (v-low h v)+T (low h v)‖ := by rw [←map_add,sub_add_cancel]
    _ ≤ ‖T (v-low h v)‖+‖T (low h v)‖ := norm_add_le _ _
    _ ≤ b*‖v-low h v‖+‖low h v‖ := add_le_add hhigh (empirical_contraction ρ hu μ hμ.1 hμ.2 _)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add_left hlow _)) hb) hlow

theorem cutoff_scale (n D : ℕ) (hD : 0<D) :
    (7:ℝ)^(n/D) ≤ ((7:ℝ)^n)^(1/(D:ℝ)) ∧
      ((7:ℝ)^n)^(1/(D:ℝ)) ≤ (7:ℝ)^(n/D+1) := by
  let q := (7:ℝ)^n
  have hq : 0<q := by dsimp [q]; positivity
  have hp : (q^(1/(D:ℝ)))^D = q := by
    rw [←Real.rpow_mul_natCast hq.le, one_div_mul_cancel (by exact_mod_cast hD.ne'),Real.rpow_one]
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hD.ne').mp
    change ((7:ℝ)^(n/D))^D ≤ (q^(1/(D:ℝ)))^D
    rw [hp,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self n D)
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hD.ne').mp
    change (q^(1/(D:ℝ)))^D ≤ ((7:ℝ)^(n/D+1))^D
    rw [hp,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (n/D))).le

/-- Quantitative projective mixing on all centered, uniformly bounded tests
with interval complexity at most q^(1−2/D). Here the number of intervals is
allowed to increase with the modulus. -/
theorem eventual_bounded_test (L D : ℕ) (hL : 0<L) (hD : 0<D) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*}
      (S : Finset ι) (w l r : ι → ℝ), (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) →
      let q := (7:ℝ)^n
      let v := intervalTest (7^n) S w l r
      (∑ i ∈ S, |w i|) ≤ q^(1-2/(D:ℝ)) → (∀ P, ‖v P‖ ≤ 1) →
      ‖operator (permRep (7^n)) (sigma (7^(n/L)) (7^n)) v‖ ≤
        Real.sqrt (Nat.card (Line (7^n)):ℝ)*(3*q^(-ε)+2*q^(-(1/(D:ℝ)))) := by
  let θ := 1/(D:ℝ)
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨ε,hε,hbound⟩ := eventual_interval_operator L hL θ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [hbound] with n hn
  intro ι S w l r hi
  let q := (7:ℝ)^n
  let N := Real.sqrt (Nat.card (Line (7^n)):ℝ)
  let v := intervalTest (7^n) S w l r
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hscale := cutoff_scale n D hD
  dsimp only
  intro hJ hsup
  have hT := hn (n/D) (Nat.div_le_self _ _) hscale.2 S w l r hi
  have hnorm : ‖v‖ ≤ N := by simpa [N] using vector_norm_bound v zero_le_one hsup
  let J := ∑ i ∈ S, |w i|
  have he : J*(2*(7:ℝ)^(n/D)/q) ≤ 2*q^(-θ) := by
    have hzero : 0 ≤ J := by dsimp [J]; positivity
    calc
      _ = 2*(J*((7:ℝ)^(n/D)))/q := by ring
      _ ≤ 2*(q^(1-2/(D:ℝ))*q^θ)/q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hJ hscale.1 (by positivity)
          (Real.rpow_nonneg hp.le _)) (by norm_num)) hp.le
      _ = 2*q^(-θ) := by
        have hexp : (1-2/(D:ℝ)+θ)-1 = -θ := by dsimp [θ]; ring
        calc
          _ = 2*(q^(1-2/(D:ℝ)+θ)/q^(1:ℝ)) := by rw [Real.rpow_add hp,Real.rpow_one,mul_div_assoc]
          _ = _ := by rw [←Real.rpow_sub hp,hexp]
  have hz : q^(-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hθ.le)
  let A := N*(J*(2*(7:ℝ)^(n/D)/q))
  have ha : A ≤ N*(2*q^(-θ)) := mul_le_mul_of_nonneg_left he hN
  have ha' : A ≤ 2*N := ha.trans (by nlinarith [mul_nonneg hN (sub_nonneg.mpr hz)])
  have hh : ‖operator (permRep (7^n)) (sigma (7^(n/L)) (7^n)) v‖ ≤ q^(-ε)*(‖v‖+A)+A := by
    simpa only [A,N,J,q,v,Nat.cast_pow,Nat.cast_ofNat] using hT
  apply hh.trans
  calc
    _ ≤ q^(-ε)*(N+2*N)+N*(2*q^(-θ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hnorm ha') (Real.rpow_nonneg hp.le _)) ha
    _ = _ := by ring

end
end Dedekind.ProjectiveAction
