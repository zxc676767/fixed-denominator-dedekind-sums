import Dedekind.SevenParityPoisson
import Dedekind.LevyParityProfiles

/-! # All cumulative threshold tests on the entire reduced expansion -/

open Filter
open scoped Topology
namespace Dedekind.SevenParity
open ParityPGF
open StoppedMaximum (chi window)
noncomputable section

theorem entire_profile {x : ℝ} (hx : 0<x) (c d : RealProfile) (hc : Valid x c) (hd : Valid x d) :
    Tendsto (fun n => average (7^n) (fun a => wordTest (scaled c n) (scaled d n) (digits a (7^n))))
      atTop (𝓝 (Real.exp (-(6*Real.log 2/Real.pi^2)*(rate c+rate d)))) := by
  let F := fun n => factor (scaled c n)
  let G := fun n => factor (scaled d n)
  let L := fun α => Real.exp (-(α/chi*(rate c+rate d)/2))
  have h := entire_of_symmetric_sides hx F G (fun n => factor_range (scaled_good hc n))
    (fun n => factor_range (scaled_good hd n))
    (fun n b hb => ⟨factor_small (scaled_good hc n) (by omega),factor_small (scaled_good hd n) (by omega)⟩)
    L (by dsimp [L]; fun_prop) (fun α hα _ => by
      refine ⟨side_profile_seven (Or.inl ⟨rfl,rfl⟩) hα hx hc hd,?_,
        side_profile_seven (Or.inr ⟨rfl,rfl⟩) hα hx hc hd⟩
      simpa only [L,add_comm (rate d) (rate c)] using
        side_profile_seven (Or.inr ⟨rfl,rfl⟩) hα hx hd hc)
  have he : (L (1/2))^2=Real.exp (-(6*Real.log 2/Real.pi^2)*(rate c+rate d)) := by
    unfold L chi
    rw [sq,←Real.exp_add]
    congr 1
    field_simp [Real.pi_ne_zero,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  rw [he] at h
  exact h

theorem entire_cumulative {x : ℝ} (hx : 0<x) (c d : RealProfile) (hc : Valid x c) (hd : Valid x d)
    (hoc : c.Pairwise fun a b => a.1≤b.1) (hod : d.Pairwise fun a b => a.1≤b.1) :
    Tendsto (fun n => average (7^n) (fun a => powers (scaled c n) (digits a (7^n)) true*
      powers (scaled d n) (digits a (7^n)) false)) atTop
      (𝓝 (Real.exp (-(6*Real.log 2/Real.pi^2)*(rate c+rate d)))) :=
  (entire_profile hx c d hc hd).congr' (.of_forall (fun n => congrArg (average (7^n))
    (funext fun a => wordTest_cumulative _ _ (digits a (7^n)) (scaled_ordered hoc n) (scaled_ordered hod n))))

end
end Dedekind.SevenParity
