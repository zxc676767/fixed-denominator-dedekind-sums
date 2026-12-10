import Dedekind.CauchyStair
import Dedekind.SevenJointPoisson

/-! # Characteristic function of the difference of two independent marked Poisson vectors -/

open Finset
open scoped Classical
namespace Dedekind.ParityPGF
noncomputable section

/-- Each of the positive and negative copies in bin `i` has mean `μ i`. -/
theorem symmetric_poisson_phase {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i, 0≤μ i)
    (a : ι → ℝ) (t : ℝ) :
    JointDiscrete.complexExpect
        (JointDiscrete.poissonVector (fun k : Bool×ι => μ k.2) (fun k => hμ k.2))
        (fun v => CauchyStair.phase t (∑ i : ι, ((v (true,i):ℝ)*a i-(v (false,i):ℝ)*a i))) =
      (Real.exp (∑ i,2*μ i*(Real.cos (t*a i)-1)):ℂ) := by
  let u (i : ι) := ((t*a i:ℝ):ℂ)
  let angle (k : Bool×ι) : ℂ := if k.1 then u k.2*Complex.I else -(u k.2)*Complex.I
  have hphase (v : Bool×ι → ℕ) :
      CauchyStair.phase t (∑ i : ι, ((v (true,i):ℝ)*a i-(v (false,i):ℝ)*a i))=
      ∏ k, (Complex.exp (angle k))^(v k) := by
    simp_rw [←Complex.exp_nat_mul]
    rw [←Complex.exp_sum]
    unfold CauchyStair.phase
    congr 1
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    push_cast
    rw [mul_sum,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [angle,u]
    ring
  simp_rw [hphase]
  rw [JointDiscrete.poisson_complex,Complex.ofReal_exp]
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  have hcos := Complex.two_cos (u i)
  simp only [angle,Bool.false_eq_true,↓reduceIte]
  push_cast
  rw [show (t:ℂ)*(a i:ℂ)=u i from (Complex.ofReal_mul ..).symm]
  linear_combination (μ i:ℂ)*(-hcos)

end
end Dedekind.ParityPGF
