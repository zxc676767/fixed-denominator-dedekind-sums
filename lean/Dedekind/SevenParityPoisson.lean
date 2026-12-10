import Dedekind.SevenParityTransfer
import Dedekind.LevyParityStopped
import Dedekind.LevyParityPowers

/-! # Joint generating function of odd- and even-position exceedances -/

open Filter
open scoped Topology
namespace Dedekind.SevenParity
open ParityPGF (test mark hits atThreshold)
open SevenStoppedCorrelation (cutoff)
open StoppedMaximum (window chi)
noncomputable section

theorem entire_of_symmetric_sides {x : ℝ} (hx : 0<x) (F G : ℕ → ℕ → ℝ)
    (hF : ∀ n b,F n b∈Gauss.unitInterval) (hG : ∀ n b,G n b∈Gauss.unitInterval)
    (hoff : ∀ n b,b<window x n+1 → F n b=1 ∧ G n b=1)
    (L : ℝ → ℝ) (hc : ContinuousAt L (1/2))
    (hs : ∀ α : ℝ, 0<α → α<1/2 →
      Tendsto (fun n => sideTest 1 1 (cutoff α n) (F n) (G n)) atTop (𝓝 (L α)) ∧
      Tendsto (fun n => sideTest (1/2) 2 (cutoff α n) (G n) (F n)) atTop (𝓝 (L α)) ∧
      Tendsto (fun n => sideTest (1/2) 2 (cutoff α n) (F n) (G n)) atTop (𝓝 (L α))) :
    Tendsto (fun n => entireTest (7^n) (F n) (G n)) atTop (𝓝 ((L (1/2))^2)) := by
  apply entire_of_reference hx F G hF hG hoff (fun a => (L a)^2) (hc.pow 2)
  intro α hα ha
  obtain ⟨h₁,h₂,h₃⟩ := hs α hα ha
  have h := h₁.mul ((h₂.div_const 2).add (h₃.div_const 2))
  have he : L α*(L α/2+L α/2)=(L α)^2 := by ring
  simpa only [referenceTest,he] using h

/-- A threshold at `x log q` splits between odd and even positions into two
independent Poisson variables, each of mean `6/(π² x)`, in the joint PGF. -/
theorem entire_parity_pgf {x z₁ z₂ : ℝ} (hx : 0<x) (h₁ : z₁∈Gauss.unitInterval) (h₂ : z₂∈Gauss.unitInterval) :
    Tendsto (fun n => average (7^n) fun a => let c := hits (digits a (7^n)) (window x n+1)
      z₁^c.1*z₂^c.2) atTop (𝓝 (Real.exp ((z₁+z₂-2)*(6/(Real.pi^2*x))))) := by
  let F := fun n => atThreshold (window x n+1) z₁
  let G := fun n => atThreshold (window x n+1) z₂
  let L := fun α => Real.exp (-(((1-z₁)+(1-z₂))*(α/chi/x)/(2*Real.log 2)))
  have h := entire_of_symmetric_sides hx F G (fun n => ParityPGF.atThreshold_range _ h₁)
    (fun n => ParityPGF.atThreshold_range _ h₂)
    (fun n b hb => by simp [F,G,ParityPGF.atThreshold,not_le.mpr hb])
    L (by dsimp [L]; fun_prop) (fun α hα _ => by
      refine ⟨ParityPGF.side_full hα hx h₁ h₂,?_,ParityPGF.side_half hα hx h₁ h₂⟩
      simpa only [L,add_comm (1-z₂) (1-z₁)] using ParityPGF.side_half hα hx h₂ h₁)
  have he : (L (1/2))^2=Real.exp ((z₁+z₂-2)*(6/(Real.pi^2*x))) := by
    unfold L chi
    rw [sq,←Real.exp_add]
    congr 1
    field_simp [hx.ne',Real.pi_ne_zero,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards with n
  apply congrArg (average (7^n))
  funext a
  exact ParityPGF.mark_powers _ _ _ _

end
end Dedekind.SevenParity
