import Dedekind.GeneralFoldedLimit
import Dedekind.SevenParityTransfer

/-! # The arithmetic input for whole-word laws on arbitrary denominator sequences -/

open Finset Filter
open scoped Topology Classical
namespace Dedekind.GeneralEntire
open SevenParity
open GeneralStopped (cutoff)
open SevenStoppedCorrelation (mass)
open SevenFoldedCorrelation (branchProbability halfMass)
noncomputable section

def window (x : ℝ) (q : ℕ) := ⌊x*Real.log (q:ℝ)⌋₊

/-- Each full-denominator power cutoff below the square-root barrier has a
uniformly vanishing rectangular discrepancy on each genuine parity branch. -/
def BranchControl (q : ℕ→ℕ) : Prop := ∀ α : ℝ, 0<α → α<1/2 →
  ∃ E : ℕ→ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero (q n)]
    (s t : Finset (List ℕ)) (b : Bool), s⊆admissibleWords (cutoff α (q n)) →
    t⊆admissibleWords (cutoff α (q n)) →
    |branchProbability (q n) (cutoff α (q n)) s t b-mass (cutoff α (q n)) s*halfMass (cutoff α (q n)) t|≤E n

theorem cutoff_geometry {α : ℝ} (hα : 0<α) (ha : α<1/2) {q : ℕ} (hq : 2<q) :
    1≤cutoff α q ∧ cutoff α q*cutoff α q<q ∧ 2*cutoff α q<q := by
  have hqr : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have hQ : 1≤cutoff α q := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hqr.le hα.le)
  have hh := Nat.floor_le (Real.rpow_nonneg (le_trans zero_le_one hqr.le) α)
  have hs : cutoff α q*cutoff α q<q := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ (q:ℝ)^α*(q:ℝ)^α := mul_le_mul hh hh (Nat.cast_nonneg _) (by positivity)
      _ = (q:ℝ)^(α+α) := (Real.rpow_add (zero_lt_one.trans hqr) _ _).symm
      _ < (q:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hqr (by linarith)
      _ = _ := Real.rpow_one _
  refine ⟨hQ,hs,?_⟩
  by_cases h : 2≤cutoff α q
  · exact (Nat.mul_le_mul_right _ h).trans_lt hs
  · omega

private theorem finite_test {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 1≤Q) (hbig : 2*Q<q) (E : ℝ)
    (he : ∀ (s t : Finset (List ℕ)) (b : Bool),s⊆admissibleWords Q → t⊆admissibleWords Q →
      |branchProbability q Q s t b-mass Q s*halfMass Q t|≤E)
    (f g : ℕ→ℝ) (hf : ∀ b,f b∈Gauss.unitInterval) (hg : ∀ b,g b∈Gauss.unitInterval) :
    |oppositeTest q Q f g-referenceTest Q f g|≤2*E := by
  let L := fun w => ParityPGF.test w f g
  let R := fun w => ParityPGF.test w g f
  have hL (w : List ℕ) (_ : w∈admissibleWords Q) : L w∈Set.Icc 0 1 := ParityPGF.test_range w hf hg
  have hR (w : List ℕ) (_ : w∈admissibleWords Q) : R w∈Set.Icc 0 1 := ParityPGF.test_range w hg hf
  have h₁ := finite_branch_error hq hQ hbig E false (fun s hs t ht => he s t false hs ht) L R hL hR
  have h₂ := finite_branch_error hq hQ hbig E true (fun s hs t ht => he s t true hs ht) L L hL hL
  change |branchMean q Q false L R+branchMean q Q true L L-
    sideTest 1 1 Q f g*(sideTest (1/2) 2 Q g f/2+sideTest (1/2) 2 Q f g/2)| ≤ _
  rw [←left_side,←right_side,←right_side,mul_add,add_sub_add_comm,two_mul]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

theorem entire_of_reference (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hB : BranchControl q)
    {x : ℝ} (hx : 0<x) (F G : ℕ→ℕ→ℝ)
    (hF : ∀ n b,F n b∈Gauss.unitInterval) (hG : ∀ n b,G n b∈Gauss.unitInterval)
    (hoff : ∀ n b,b<window x (q n)+1 → F n b=1 ∧ G n b=1)
    (L : ℝ→ℝ) (hc : ContinuousAt L (1/2)) (hL : ∀ α : ℝ,0<α → α<1/2 →
      Tendsto (fun n => referenceTest (cutoff α (q n)) (F n) (G n)) atTop (𝓝 (L α))) :
    Tendsto (fun n => entireTest (q n) (F n) (G n)) atTop (𝓝 (L (1/2))) := by
  have ends (α : ℝ) (hα : 0<α) (ha : α<1/2) :
      Tendsto (fun n => oppositeTest (q n) (cutoff α (q n)) (F n) (G n)) atTop (𝓝 (L α)) := by
    obtain ⟨E,hE,he⟩ := hB α hα ha
    have ht := hE.const_mul 2
    rw [mul_zero] at ht
    have hd : Tendsto (fun n => oppositeTest (q n) (cutoff α (q n)) (F n) (G n)-
        referenceTest (cutoff α (q n)) (F n) (G n)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ ht
      filter_upwards [he,hq.eventually_gt_atTop 2] with n hn hqn
      letI : NeZero (q n) := ⟨by omega⟩
      obtain ⟨hQ,_,hbig⟩ := cutoff_geometry hα ha hqn
      exact finite_test hqn hQ hbig _ (hn) (F n) (G n) (hF n) (hG n)
    simpa only [sub_add_cancel,zero_add] using hd.add (hL α hα ha)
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
  filter_upwards [hq.eventually_gt_atTop 2,hq.eventually (hom α hα₀.le ha),ht] with n hqn hsmall hn
  rw [Real.dist_eq] at hαclose hn ⊢
  obtain ⟨hQ,hlarge,_⟩ := cutoff_geometry hα ha hqn
  have hT : ⌈x*Real.log (q n:ℝ)⌉₊≤window x (q n)+1 := Nat.ceil_le.mpr
    (by simpa only [window,Nat.cast_add_one] using (Nat.lt_floor_add_one (x*Real.log (q n:ℝ))).le)
  have hA := abs_le.mp (omission hqn.le hQ hlarge hT (F n) (G n) (hF n) (hG n) (hoff n))
  have hB := abs_lt.mp hn
  have hC := abs_lt.mp hαclose
  change -(omittedMassAt (q n) α x)≤_ ∧ _≤omittedMassAt (q n) α x at hA
  exact abs_lt.mpr ⟨by linarith only [hA.1,hB.1,hC.1,hsmall],by linarith only [hA.2,hB.2,hC.2,hsmall]⟩

end
end Dedekind.GeneralEntire
