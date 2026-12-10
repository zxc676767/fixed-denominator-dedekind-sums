import Dedekind.GeneralEntireBins
import Dedekind.SevenParityStair

/-! # Signed finite stairs on any sequence with two-ended branch control -/

open Finset Filter
open scoped Topology Classical
namespace Dedekind.GeneralEntire
open CauchyStair (edge alt cf stair phase)
open SevenParity (binValue)
noncomputable section

theorem binValue_observed {ε h : ℝ} (he : 0<ε) (hh : 0<h) (m M a : ℕ) (hM : 0<Real.log (M:ℝ)) :
    binValue (edge ε h) m (observed (edge ε h) (m+1) M a) =
      alt (fun b => stair ε h m ((b:ℝ)/Real.log (M:ℝ))) (digits a M) := by
  rw [SevenParity.alt_stair_counts he hh hM]
  unfold binValue
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [observed,SevenParity.selected,SevenParity.difference,window,Fin.coe_castSucc,Fin.val_succ,
    Bool.false_eq_true,↓reduceIte]

theorem stair_phase_limit (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hb : BranchControl q)
    {ε h : ℝ} (he : 0<ε) (hh : 0<h) (m : ℕ) (t : ℝ) :
    Tendsto (fun n => cf (q n) (fun a => alt (fun b => stair ε h m ((b:ℝ)/Real.log (q n:ℝ))) (digits a (q n))) t)
      atTop (𝓝 ((Real.exp ((12/Real.pi^2)*∑ i∈range m,(1/edge ε h i-1/edge ε h (i+1))*
        (Real.cos (t*edge ε h i)-1)):ℝ):ℂ)) := by
  let r := edge ε h
  have hm : Monotone r := CauchyStair.edge_mono _ hh.le
  have hr (i : ℕ) : 0<r i := he.trans_le (by simpa only [r,CauchyStair.edge_zero] using hm (Nat.zero_le i))
  have h := bins_test q hq hb r hr hm (fun v => phase t (binValue r m v)) (fun _ => (CauchyStair.phase_norm _ _).le)
  rw [SevenParity.stair_reference hr hm m t] at h
  apply h.congr'
  filter_upwards [hq.eventually_gt_atTop 1] with n hn
  have hlog : 0<Real.log (q n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  unfold cf
  congr 1
  exact sum_congr rfl fun a _ => congrArg (phase t) (binValue_observed he hh m (q n) a hlog)

end
end Dedekind.GeneralEntire
