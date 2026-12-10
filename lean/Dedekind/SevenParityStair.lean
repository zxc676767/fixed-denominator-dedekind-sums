import Dedekind.SevenParityStairGeometry
import Dedekind.LevyParityBins

/-! # The characteristic function of the real signed stair statistic at q = 7ⁿ -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.SevenParity
open CauchyStair (cf edge stair phase alt)
noncomputable section

theorem stair_reference {ε h : ℝ} (hr : ∀ i,0<edge ε h i) (hm : Monotone (edge ε h)) (m : ℕ) (t : ℝ) :
    JointDiscrete.complexExpect (binLaw (edge ε h) hr hm (m+1)) (fun v => phase t (binValue (edge ε h) m (target v))) =
      ((Real.exp ((12/Real.pi^2)*∑ i∈range m,(1/edge ε h i-1/edge ε h (i+1))*(Real.cos (t*edge ε h i)-1)):ℝ):ℂ) := by
  let r := edge ε h
  let μ := fun i : Fin (m+1) => (6/Real.pi^2)*width r i
  have hμ (i : Fin (m+1)) : 0≤μ i := mul_nonneg (by positivity) (width_nonneg hr hm i)
  let H := fun v : Index (m+1)→ℕ => phase t (binValue r m v)
  have href : JointDiscrete.complexExpect (binLaw r hr hm (m+1)) (fun v => H (target v)) =
      ((Real.exp (∑ i,2*μ i*(Real.cos (t*binAmplitude r m i)-1)):ℝ):ℂ) := by
    calc
      _ = JointDiscrete.complexExpect (JointDiscrete.poissonVector (fun i : Bool×Fin (m+1) => μ i.2) (fun i => hμ i.2))
          (fun v => phase t (∑ i,((v (true,i):ℝ)*binAmplitude r m i-(v (false,i):ℝ)*binAmplitude r m i))) := by
        apply congrArg (JointDiscrete.complexExpect (binLaw r hr hm (m+1)))
        funext v
        exact congrArg (phase t) (binValue_target r m v)
      _ = _ := ParityPGF.symmetric_poisson_phase μ hμ (binAmplitude r m) t
  have hexp : (∑ i,2*μ i*(Real.cos (t*binAmplitude r m i)-1)) =
      (12/Real.pi^2)*∑ i∈range m,(1/r i-1/r (i+1))*(Real.cos (t*r i)-1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [binAmplitude,Fin.val_last,lt_irrefl,if_false,mul_zero,Real.cos_zero,sub_self,add_zero,
      Fin.coe_castSucc,Fin.is_lt,if_true,μ,binWidth_castSucc]
    rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simpa only [hexp] using href

theorem stair_phase_limit {ε h : ℝ} (he : 0<ε) (hh : 0<h) (m : ℕ) (t : ℝ) :
    Tendsto (fun n : ℕ => cf (7^n) (fun a =>
      alt (fun b => stair ε h m ((b:ℝ)/Real.log ((7^n:ℕ):ℝ))) (digits a (7^n))) t) atTop
      (𝓝 ((Real.exp ((12/Real.pi^2)*∑ i∈range m,(1/edge ε h i-1/edge ε h (i+1))*
        (Real.cos (t*edge ε h i)-1)):ℝ):ℂ)) := by
  let r := edge ε h
  have hm : Monotone r := CauchyStair.edge_mono _ hh.le
  have hr (i : ℕ) : 0<r i := he.trans_le (by simpa only [r,CauchyStair.edge_zero] using hm (Nat.zero_le i))
  have hT := bins_test r hr hm (fun v => phase t (binValue r m v)) (fun _ => (CauchyStair.phase_norm _ _).le)
  rw [stair_reference hr hm m t] at hT
  apply hT.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq : 1<(7:ℕ)^n := lt_of_lt_of_le (by decide : 1<7^1) (Nat.pow_le_pow_right (by decide) hn)
  have hlog : 0<Real.log ((7^n:ℕ):ℝ) := Real.log_pos (by exact_mod_cast hq)
  unfold cf
  congr 1
  exact sum_congr rfl fun a _ => congrArg (phase t) (binValue_observations he hh m n a hlog)

end
end Dedekind.SevenParity
