import Dedekind.SevenParityGeometry
import Dedekind.StoppedMaximumScale

/-! # Transferring alternating tests of large continued-fraction digits -/

open Finset Filter MeasureTheory
open scoped Classical Topology
namespace Dedekind.SevenParity
open SevenStoppedCorrelation (cutoff)
open StoppedMaximum (window logQ)
open ParityPGF (test test_range)

noncomputable section

def sideTest (h γ : ℝ) (Q : ℕ) (f g : ℕ → ℝ) :=
  ∑ w∈admissibleWords Q,test w f g * (γ * volume.real (realStoppedCell Q w ∩ Set.Iic h))

theorem left_side (Q : ℕ) (f g : ℕ → ℝ) : leftMean Q (fun w => test w f g)=sideTest 1 1 Q f g := by
  unfold leftMean sideTest
  apply sum_congr rfl
  intro w hw
  have hh : realStoppedCell Q w⊆Set.Iic (1:ℝ) := fun _ hx =>
    hx.1.2.trans (wordEndpoints_bounds w (mem_admissibleWords.mp hw).1).2.2
  rw [Set.inter_eq_left.mpr hh,realStoppedCell_volume hw,one_mul]

theorem right_side (Q : ℕ) (f g : ℕ → ℝ) : rightMean Q (fun w => test w f g)=sideTest (1/2) 2 Q f g/2 := by
  unfold rightMean sideTest
  rw [Finset.sum_div]
  exact sum_congr rfl (fun _ _ => by ring)

def referenceTest (Q : ℕ) (f g : ℕ → ℝ) := sideTest 1 1 Q f g *
  (sideTest (1/2) 2 Q g f/2 + sideTest (1/2) 2 Q f g/2)

/-- The two distinct right-mark orientations are averaged against the lower
half of the unit interval. Each summand comes from its own exact parity event. -/
theorem eventually_opposite_test {α : ℝ} (hα : 0≤α) (ha : α<1/2) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ (f g : ℕ → ℝ),
      (∀ b, f b∈Gauss.unitInterval) → (∀ b, g b∈Gauss.unitInterval) →
      |oppositeTest (7^n) (cutoff α n) f g-referenceTest (cutoff α n) f g|≤352*((7:ℝ)^n)^(-η) := by
  obtain ⟨η,hη,he⟩ := eventually_branch_test hα ha
  refine ⟨η,hη,?_⟩
  filter_upwards [he] with n hn
  intro f g hf hg
  let Q := cutoff α n
  let L := fun w => test w f g
  let R := fun w => test w g f
  have hL (w : List ℕ) (_ : w∈admissibleWords Q) : L w ∈ Set.Icc 0 1 := test_range w hf hg
  have hR (w : List ℕ) (_ : w∈admissibleWords Q) : R w ∈ Set.Icc 0 1 := test_range w hg hf
  have h := abs_add_le (branchMean (7^n) Q false L R-leftMean Q L*rightMean Q R)
    (branchMean (7^n) Q true L L-leftMean Q L*rightMean Q L)
  have hh := h.trans (add_le_add (hn false L R hL hR) (hn true L L hL hL))
  change |branchMean (7^n) Q false L R+branchMean (7^n) Q true L L-
    sideTest 1 1 Q f g*(sideTest (1/2) 2 Q g f/2+sideTest (1/2) 2 Q f g/2)| ≤ _
  rw [←left_side,←right_side,←right_side, mul_add,add_sub_add_comm]
  exact hh.trans_eq (by ring)

theorem scaled_omission {α x : ℝ} (hα : 0<α) (ha : α<1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ (f g : ℕ → ℝ),
      (∀ b,f b∈Gauss.unitInterval) → (∀ b,g b∈Gauss.unitInterval) →
      (∀ b<window x n+1,f b=1 ∧ g b=1) →
      |entireTest (7^n) f g-oppositeTest (7^n) (cutoff α n) f g|≤omittedMassAt (7^n) α x := by
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hq.eventually_ge_atTop 2] with n hn
  intro f g hf hg hoff
  have hqr : 1<(7:ℝ)^n := by exact_mod_cast (show 1<7^n by omega)
  have hh := Nat.floor_le (Real.rpow_nonneg (le_trans zero_le_one hqr.le) α)
  have hs : cutoff α n*cutoff α n<7^n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ ((7:ℝ)^n)^α*((7:ℝ)^n)^α := mul_le_mul hh hh (Nat.cast_nonneg _) (by positivity)
      _ = ((7:ℝ)^n)^(α+α) := (Real.rpow_add (zero_lt_one.trans hqr) _ _).symm
      _ < ((7:ℝ)^n)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hqr (by linarith)
      _ = _ := Real.rpow_one _
  have ht : ⌈x*logQ n⌉₊ ≤ window x n+1 := Nat.ceil_le.mpr
    (by simpa only [Nat.cast_add_one] using (Nat.lt_floor_add_one (x*logQ n)).le)
  have h := omission hn (SevenOppositeMoments.cutoff_bounds hα.le ha n).1 hs ht f g hf hg hoff
  simpa only [omittedMassAt,cutoff,logQ,Nat.cast_pow,Nat.cast_ofNat] using h

/-- Any convergent continuous-model tests whose effect starts above a fixed
positive multiple of log q transfer to the whole actual rational expansion.
The two parity branches are already accounted for in `referenceTest`. -/
theorem entire_of_reference {x : ℝ} (hx : 0<x) (F G : ℕ → ℕ → ℝ)
    (hF : ∀ n b,F n b∈Gauss.unitInterval) (hG : ∀ n b,G n b∈Gauss.unitInterval)
    (hoff : ∀ n b,b<window x n+1 → F n b=1 ∧ G n b=1)
    (L : ℝ → ℝ) (hc : ContinuousAt L (1/2)) (hL : ∀ α : ℝ, 0<α → α<1/2 →
      Tendsto (fun n => referenceTest (cutoff α n) (F n) (G n)) atTop (𝓝 (L α))) :
    Tendsto (fun n => entireTest (7^n) (F n) (G n)) atTop (𝓝 (L (1/2))) := by
  have ends (α : ℝ) (hα : 0<α) (ha : α<1/2) :
      Tendsto (fun n => oppositeTest (7^n) (cutoff α n) (F n) (G n)) atTop (𝓝 (L α)) := by
    obtain ⟨η,hη,he⟩ := eventually_opposite_test hα.le ha
    have hc₀ := (StoppedCounts.polynomial_times_power 0 hη).const_mul 2
    have ht : Tendsto (fun n : ℕ => 352*((7:ℝ)^n)^(-η)) atTop (𝓝 0) := by
      simpa only [pow_zero,one_mul,mul_zero, ←mul_assoc,show (2:ℝ)*176=352 by norm_num] using hc₀
    have hd : Tendsto (fun n => oppositeTest (7^n) (cutoff α n) (F n) (G n)-
        referenceTest (cutoff α n) (F n) (G n)) atTop (𝓝 0) :=
      squeeze_zero_norm' (he.mono (fun n hn => hn (F n) (G n) (hF n) (hG n))) ht
    simpa only [sub_add_cancel,zero_add] using hd.add (hL α hα ha)
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hep : 0<ε/3 := by positivity
  obtain ⟨α₀,h₀,hhi,hom⟩ := omittedMassAt_arbitrarily_small hx hep
  have hnear := (Metric.tendsto_nhds.mp hc.tendsto) (ε/3) hep
  have hpart : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α₀<α ∧ dist (L α) (L (1/2))<ε/3 :=
    ((lt_mem_nhds hhi).and hnear).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α<1/2 := self_mem_nhdsWithin
  obtain ⟨α,ha,hα₀,hαclose⟩ := (hh.and hpart).exists
  have hα := h₀.trans hα₀
  have ht := (Metric.tendsto_nhds.mp (ends α hα ha)) (ε/3) hep
  filter_upwards [scaled_omission (x:=x) hα ha,hq.eventually (hom α hα₀.le ha),ht] with n ho hsmall hn
  rw [Real.dist_eq] at hαclose hn ⊢
  have hA := abs_le.mp (ho (F n) (G n) (hF n) (hG n) (hoff n))
  have hB := abs_lt.mp hn
  have hC := abs_lt.mp hαclose
  exact abs_lt.mpr ⟨by linarith only [hA.1,hB.1,hC.1,hsmall],by linarith only [hA.2,hB.2,hC.2,hsmall]⟩

end
end Dedekind.SevenParity
