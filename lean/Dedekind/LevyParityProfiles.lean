import Dedekind.LevyParityPowers
import Dedekind.LevyParityStopped

/-! # Joint scaled threshold laws with the correct intensity at every real amplitude -/
open Filter
open scoped Topology
namespace Dedekind.ParityPGF
open Gauss StoppedMaximum
open SevenStoppedCorrelation (cutoff)
noncomputable section

abbrev RealProfile := List (ℝ × ℝ)

def scaled (c : RealProfile) (n : ℕ) : Profile := c.map (fun p => (window p.1 n,p.2))

/-- Integrated loss of a cumulative one-digit test against
`dy/(y² log 2)` on the positive amplitudes. -/
def rate : RealProfile → ℝ
  | [] => 0
  | (y,z)::c => z*rate c+(1-z)/(y*Real.log 2)

def Valid (x₀ : ℝ) (c : RealProfile) : Prop := ∀ p∈c, x₀≤p.1 ∧ p.2∈Gauss.unitInterval

theorem window_mono {a b : ℝ} (hab : a≤b) (n : ℕ) : window a n≤window b n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hab (Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ)≤7))))

theorem scaled_good {x₀ : ℝ} {c : RealProfile} (hc : Valid x₀ c) (n : ℕ) : Good (window x₀ n) (scaled c n) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact ⟨window_mono (hc a ha).1 _,(hc a ha).2⟩

theorem scaled_ordered {c : RealProfile} (hc : c.Pairwise (fun a b => a.1≤b.1)) (n : ℕ) :
    Ordered (scaled c n) := by
  apply List.pairwise_map.mpr
  exact hc.imp fun hab => window_mono hab n

theorem logQ_hole_limit {y : ℝ} (hy : 0<y) :
    Tendsto (fun n => logQ n*holeMass (window y n)) atTop (𝓝 (1/(y*Real.log 2))) := by
  have hr : Tendsto (fun n => ((window y n:ℝ)+1)/logQ n) atTop (𝓝 y) := by
    simpa only [add_div,add_zero] using (window_div_log hy).add (logQ_tendsto.const_div_atTop (1:ℝ))
  have h := (hr.inv₀ hy.ne').mul (holeMass_asymptotic.comp (window_tendsto hy))
  convert h using 1
  · ext n
    dsimp
    field_simp [show (window y n:ℝ)+1≠0 by positivity]
  · congr 1; ring

theorem logQ_penalty_limit {x₀ : ℝ} (hx : 0<x₀) {c : RealProfile} (hc : Valid x₀ c) :
    Tendsto (fun j => logQ j*penalty (scaled c j)) atTop (𝓝 (rate c)) := by
  induction c with
  | nil => simp [scaled,rate,penalty]
  | cons p c ih =>
    rcases p with ⟨y,z⟩
    have hy : 0<y := hx.trans_le (hc (y,z) (by simp)).1
    have h := ((ih fun p hp => hc p (by simp [hp])).const_mul z).add ((logQ_hole_limit hy).const_mul (1-z))
    convert h using 1
    · ext n; simp [scaled,penalty]; ring
    · congr 1; simp only [rate]; ring

theorem scaled_penalty_limit {x₀ : ℝ} (hx : 0<x₀) {c : RealProfile} (hc : Valid x₀ c) :
    Tendsto (fun j => ((window x₀ j:ℝ)+1)*penalty (scaled c j)) atTop (𝓝 (x₀*rate c)) := by
  have hr : Tendsto (fun n => ((window x₀ n:ℝ)+1)/logQ n) atTop (𝓝 x₀) := by
    simpa only [add_div,add_zero] using (window_div_log hx).add (logQ_tendsto.const_div_atTop (1:ℝ))
  apply (hr.mul (logQ_penalty_limit hx hc)).congr'
  filter_upwards [logQ_tendsto.eventually_gt_atTop 0] with j hj
  field_simp [hj.ne']

theorem side_profile_seven {h γ : ℝ} (hh : (h=1∧γ=1) ∨ (h=1/2∧γ=2)) {α x₀ : ℝ}
    (hα : 0<α) (hx : 0<x₀) {c d : RealProfile} (hc : Valid x₀ c) (hd : Valid x₀ d) :
    Tendsto (fun j => WordTest.side h γ (cutoff α j) (wordTest (scaled c j) (scaled d j))) atTop
      (𝓝 (Real.exp (-(α/chi*(rate c+rate d)/2)))) := by
  obtain ⟨hQ,ht⟩ := cutoff_window_ratio hα hx
  have h := side_profile_limit hh _ _ (scaled c) (scaled d) hQ (window_tendsto hx)
    (.of_forall fun j => ⟨scaled_good hc j,scaled_good hd j⟩) (div_pos hα hx) ht
    (scaled_penalty_limit hx hc) (scaled_penalty_limit hx hd)
  convert h using 2
  congr 2
  field_simp [hx.ne']

/-- This formulation records the powers of every genuine threshold count on
the actual word. The two profiles may have different numbers of edges. -/
theorem cumulative_side_seven {h γ : ℝ} (hh : (h=1∧γ=1) ∨ (h=1/2∧γ=2)) {α x₀ : ℝ}
    (hα : 0<α) (hx : 0<x₀) {c d : RealProfile} (hc : Valid x₀ c) (hd : Valid x₀ d)
    (hoc : c.Pairwise fun a b => a.1≤b.1) (hod : d.Pairwise fun a b => a.1≤b.1) :
    Tendsto (fun j => WordTest.side h γ (cutoff α j) (fun w =>
      powers (scaled c j) w true*powers (scaled d j) w false)) atTop
      (𝓝 (Real.exp (-(α/chi*(rate c+rate d)/2)))) :=
  (side_profile_seven hh hα hx hc hd).congr' (.of_forall fun j => congrArg (WordTest.side h γ (cutoff α j))
    (funext fun w => wordTest_cumulative _ _ w (scaled_ordered hoc j) (scaled_ordered hod j)))

end
end Dedekind.ParityPGF
