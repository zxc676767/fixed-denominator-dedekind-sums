import Dedekind.PrimePowerCorrelation

/-! # An unshifted two-test product law on the unit graph modulo seven powers -/

open Filter Finset
open scoped Classical Topology

namespace Dedekind.PrimePowerCorrelation

noncomputable section

/-- The negative inverse permutes the sampled units, including at modulus one. -/
def negInvEquiv (M : ℕ) : (ZMod M)ˣ ≃ (ZMod M)ˣ where
  toFun u := -(u⁻¹)
  invFun u := -(u⁻¹)
  left_inv u := by simp
  right_inv u := by simp

@[simp] theorem negInvEquiv_val (M : ℕ) (u : (ZMod M)ˣ) :
    (negInvEquiv M u).val = -(u⁻¹).val := rfl

theorem mean_sub_product (M : ℕ) [NeZero M] (f g : ZMod M → ℝ) (a b : ℝ) :
    mean M f g - a*b =
      mean M (fun x => f x-a) g + a*mean M (fun x => g x-b) (fun _ => 1) := by
  have hφ : (M.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have hp : (∑ u : (ZMod M)ˣ, g (-(u⁻¹).val)) = ∑ u : (ZMod M)ˣ, g u.val := by
    exact Equiv.sum_comp (negInvEquiv M) (fun u => g u.val)
  simp only [mean,sub_mul,mul_one,sum_sub_distrib,← mul_sum,hp]
  simp only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  field_simp
  ring

/-- Simultaneous quantitative factorisation for two interval tests on the genuine
unit and its negative inverse. All four unit-interval bounds hold for indicators. -/
theorem eventual_step_product (D : ℕ) (hD : 0<D) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*}
      (S T : Finset ι) (w l r v d e : ι → ℝ),
      (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) →
      (∀ i ∈ T, 0≤d i ∧ d i≤e i ∧ e i≤1) →
      (∑ i ∈ S, |w i|) ≤ ((7:ℝ)^n)^(1-2/(D:ℝ)) →
      (∑ i ∈ T, |v i|) ≤ ((7:ℝ)^n)^(1-2/(D:ℝ)) →
      (∀ x, sample (7^n) S w l r x ∈ Set.Icc (0:ℝ) 1) →
      (∀ x, sample (7^n) T v d e x ∈ Set.Icc (0:ℝ) 1) →
      integral S w l r ∈ Set.Icc (0:ℝ) 1 → integral T v d e ∈ Set.Icc (0:ℝ) 1 →
      |mean (7^n) (sample (7^n) S w l r) (sample (7^n) T v d e)
        - integral S w l r*integral T v d e| ≤
        24*(((7:ℝ)^n)^(-ε)+((7:ℝ)^n)^(-(1/(D:ℝ)))) := by
  obtain ⟨ε,hε,hbound⟩ := eventual_centered_correlation D hD
  refine ⟨ε,hε,?_⟩
  filter_upwards [hbound] with n hn
  intro ι S T w l r v d e hi hj hS hT hf hg ha hb
  let M := 7^n
  let f := sample M S w l r
  let g := sample M T v d e
  let a := integral S w l r
  let b := integral T v d e
  have hcf : ∀ x, |ProjectiveAction.centeredGrid M S w l r x| ≤ 1 := by
    intro x
    rw [centered_eq,abs_le]
    exact ⟨by linarith [(hf x).1,ha.2],by linarith [(hf x).2,ha.1]⟩
  have hcg : ∀ x, |ProjectiveAction.centeredGrid M T v d e x| ≤ 1 := by
    intro x
    rw [centered_eq,abs_le]
    exact ⟨by linarith [(hg x).1,hb.2],by linarith [(hg x).2,hb.1]⟩
  have hgc : ∀ x, |g x|≤1 := fun x => (abs_of_nonneg (hg x).1).le.trans (hg x).2
  have hone : ∀ _x : ZMod M, |(1:ℝ)| ≤ 1 := by simp
  have hv := (raw_variation M T v d e).trans (mul_le_mul_of_nonneg_left hT (by norm_num))
  have hv1 : AffineWalkVariation.variation (fun _ : ZMod M => (1:ℝ)) ≤ 2*((7:ℝ)^n)^(1-2/(D:ℝ)) := by
    simp only [AffineWalkVariation.variation,sub_self,abs_zero,sum_const_zero]
    positivity
  have h₁ := hn S w l r g hi hS hcf hgc hv
  have h₂ := hn T v d e (fun _ => 1) hj hT hcg hone hv1
  have h₁' : (fun x => f x-a) = ProjectiveAction.centeredGrid M S w l r := by
    funext x
    exact (centered_eq ..).symm
  have h₂' : (fun x => g x-b) = ProjectiveAction.centeredGrid M T v d e := by
    funext x
    exact (centered_eq ..).symm
  change |mean M f g-a*b| ≤ _
  rw [mean_sub_product,h₁',h₂']
  let X := mean M (ProjectiveAction.centeredGrid M S w l r) g
  let Y := mean M (ProjectiveAction.centeredGrid M T v d e) (fun _ => 1)
  let K := ((7:ℝ)^n)^(-ε)+((7:ℝ)^n)^(-(1/(D:ℝ)))
  have ha' : |a| ≤ 1 := (abs_of_nonneg ha.1).le.trans ha.2
  change |X+a*Y| ≤ 24*K
  calc
    _ ≤ |X|+|a*Y| := abs_add_le ..
    _ ≤ |X|+|Y| := by
      rw [abs_mul]
      exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg Y) ha') _
    _ ≤ 12*K+12*K := add_le_add h₁ h₂
    _ = _ := by ring

end
end Dedekind.PrimePowerCorrelation
