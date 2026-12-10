import Dedekind.SevenPrefixPair
import Dedekind.ReversedMaximum

/-! # Maximum digits at both ends of one rational at seven-power denominators -/

open Filter Finset
open scoped Classical Topology

namespace Dedekind.SevenTwoEndMaximum
open ReversedMaximum (height)
open SevenPrefixPair (jointCDF)

noncomputable section

/-- The left and right maxima use the same Euclidean word, including if
the algorithm terminates before m digits have been read. -/
def endsCDF (q m : ℕ) (x y : ℝ) : ℝ :=
  PricingMedian.sampleMass (units q) fun a =>
    (height (digits a q) m:ℝ) ≤ x ∧ (height (digits a q).reverse m:ℝ) ≤ y

private def lengthScale (n : ℕ) : ℝ := Real.log ((7^n:ℕ):ℝ)
private def raw (c x y : ℝ) (n : ℕ) : ℝ :=
  jointCDF (7^n) ⌊c*lengthScale n⌋₊ (x*lengthScale n) (y*lengthScale n)
private def ends (c x y : ℝ) (n : ℕ) : ℝ :=
  endsCDF (7^n) ⌊c*lengthScale n⌋₊ (x*lengthScale n) (y*lengthScale n)
private def law (c x y : ℝ) : ℝ :=
  Real.exp (-c/(x*Real.log 2))*Real.exp (-c/(y*Real.log 2))

private theorem height_mono (w : List ℕ) {i j : ℕ} (h : i≤j) : height w i≤height w j := by
  induction w generalizing i j with
  | nil => simp [height]
  | cons b w ih =>
    cases i with
    | zero => simp [height,digitMax]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        exact max_le_max_left b (ih (Nat.le_of_succ_le_succ h))

private theorem sample_mono {q : ℕ} {P S : ℕ → Prop}
    (h : ∀ a ∈ units q, P a → S a) :
    PricingMedian.sampleMass (units q) P ≤ PricingMedian.sampleMass (units q) S := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hs : (units q).filter P ⊆ (units q).filter S := by
    intro a ha
    obtain ⟨hu,hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,h a hu hp⟩
  exact_mod_cast card_le_card hs

private theorem comparison (c x y t : ℝ) (hc : 0<c) (ht : 0<t) :
    ∀ᶠ n : ℕ in atTop, raw (c+t) x (y-t) n ≤ ends c x y n ∧
      ends c x y n ≤ raw c x (y+t) n := by
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop :=
    Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hL : Tendsto lengthScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hq)
  filter_upwards [hq.eventually_ge_atTop 3,hL.eventually_ge_atTop 0,
    (hL.const_mul_atTop ht).eventually_ge_atTop 2] with n hqn hL₀ htn
  let q : ℕ := 7^n
  let L := lengthScale n
  let m := ⌊c*L⌋₊
  let M := ⌊(c+t)*L⌋₊
  have hq₃ : 2<q := by change 2<7^n; omega
  have hsize : 2≤t*L := htn
  have hm : m+1≤M := by
    apply Nat.le_floor
    have hf : (m:ℝ)≤c*L := Nat.floor_le (mul_nonneg hc.le hL₀)
    push_cast
    nlinarith only [hf,hsize]
  constructor
  · apply sample_mono
    intro a ha hl
    change (height (digits a q) M:ℝ)≤x*L ∧
      (height (digits (SevenStoppedCorrelation.inverseNumerator q a) q) M:ℝ)≤(y-t)*L at hl
    change (height (digits a q) m:ℝ)≤x*L ∧ (height (digits a q).reverse m:ℝ)≤y*L
    refine ⟨(Nat.cast_le.mpr (height_mono _ (Nat.le_of_succ_le hm))).trans hl.1,?_⟩
    have h := (ReversedMaximum.compare hq₃ ha m).2
    have h' := h.trans (Nat.add_le_add_right (height_mono _ hm) 2)
    have hh : (height (digits a q).reverse m:ℝ) ≤
      (height (digits (SevenStoppedCorrelation.inverseNumerator q a) q) M:ℝ)+2 := by exact_mod_cast h'
    nlinarith only [hh,hl.2,hsize]
  · apply sample_mono
    intro a ha hl
    change (height (digits a q) m:ℝ)≤x*L ∧ (height (digits a q).reverse m:ℝ)≤y*L at hl
    change (height (digits a q) m:ℝ)≤x*L ∧
      (height (digits (SevenStoppedCorrelation.inverseNumerator q a) q) m:ℝ)≤(y+t)*L
    refine ⟨hl.1,?_⟩
    have hh : (height (digits (SevenStoppedCorrelation.inverseNumerator q a) q) m:ℝ)≤
        (height (digits a q).reverse m:ℝ)+2 := by exact_mod_cast (ReversedMaximum.compare hq₃ ha m).1
    nlinarith only [hh,hl.2,hsize]

private theorem positive_near_zero {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ t : ℝ, 0<t ∧ P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0:ℝ), P t := h.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  exact (hp.and h').exists

/-- Joint law for the first and the last floor(c log q) digits of one
ordinary Euclidean expansion, at separate positive thresholds. -/
theorem two_end_maximum_cdf (c x y : ℝ) (hc : 0<c) (hc' : c<1/(4*Real.log 3))
    (hx : 0<x) (hy : 0<y) :
    Tendsto (fun n : ℕ => let q : ℕ := 7^n
      endsCDF q ⌊c*Real.log (q:ℝ)⌋₊ (x*Real.log (q:ℝ)) (y*Real.log (q:ℝ)))
      atTop (𝓝 (Real.exp (-c/(x*Real.log 2))*Real.exp (-c/(y*Real.log 2)))) := by
  change Tendsto (ends c x y) atTop (𝓝 (law c x y))
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlow : Tendsto (fun t : ℝ => law (c+t) x (y-t)) (𝓝 0) (𝓝 (law c x y)) := by
    have h : ContinuousAt (fun t : ℝ => law (c+t) x (y-t)) 0 := by
      unfold law
      fun_prop (disch := simp [hy.ne',h₂])
    simpa using h.tendsto
  have hupp : Tendsto (fun t : ℝ => law c x (y+t)) (𝓝 0) (𝓝 (law c x y)) := by
    have h : ContinuousAt (fun t : ℝ => law c x (y+t)) 0 := by
      unfold law
      fun_prop (disch := simp [hy.ne',h₂])
    simpa using h.tendsto
  have hraw (a b : ℝ) (ha : 0<a) (ha' : a<1/(4*Real.log 3)) (hb : 0<b) :
      Tendsto (raw a x b) atTop (𝓝 (law a x b)) :=
    SevenPrefixPair.joint_prefix_maximum_cdf a x b ha ha' hx hb
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have small := lt_min (sub_pos.mpr hc') hy
    obtain ⟨t,ht,hsize,hprob⟩ := positive_near_zero
      ((gt_mem_nhds small).and ((tendsto_order.mp hlow).1 z hz))
    have hcs : c+t<1/(4*Real.log 3) := by linarith [lt_min_iff.mp hsize |>.1]
    have hys : 0<y-t := sub_pos.mpr (lt_min_iff.mp hsize).2
    filter_upwards [comparison c x y t hc ht,
      (tendsto_order.mp (hraw (c+t) (y-t) (add_pos hc ht) hcs hys)).1 z hprob] with n hn hv
    exact hv.trans_le hn.1
  · intro z hz
    obtain ⟨t,ht,hprob⟩ := positive_near_zero (hupp.eventually_lt_const hz)
    filter_upwards [comparison c x y t hc ht,(hraw c (y+t) hc hc' (add_pos hy ht)).eventually_lt_const hprob]
      with n hn hv
    exact hn.2.trans_lt hv

/-- If both thresholds agree, testing the whole word gives this explicit
upper bound on its lower tail. -/
theorem entire_maximum_upper {c x η : ℝ} (hc : 0<c) (hc' : c<1/(4*Real.log 3))
    (hx : 0<x) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, let q : ℕ := 7^n
      PricingMedian.sampleMass (units q) (fun a =>
        (digitMax (digits a q):ℝ)≤x*Real.log (q:ℝ)) < Real.exp (-(2*c)/(x*Real.log 2))+η := by
  have he : Real.exp (-c/(x*Real.log 2))*Real.exp (-c/(x*Real.log 2)) =
      Real.exp (-(2*c)/(x*Real.log 2)) := by rw [← Real.exp_add]; congr 1; ring
  have ht := two_end_maximum_cdf c x x hc hc' hx hx
  rw [he] at ht
  filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ hη)] with n hn
  apply lt_of_le_of_lt _ hn
  apply sample_mono
  intro a _ ha
  have hmax (w : List ℕ) (m : ℕ) : height w m≤digitMax w := by
    have h := height_mono w (Nat.le_max_right w.length m)
    simpa [height,List.take_of_length_le (Nat.le_max_left w.length m)] using h
  have hrev (w : List ℕ) : digitMax w.reverse=digitMax w := by
    have happ (a b : List ℕ) : digitMax (a++b)=max (digitMax a) (digitMax b) := by
      induction a with
      | nil => simp [digitMax]
      | cons x a ih => simp [digitMax,ih,max_assoc]
    induction w with
    | nil => rfl
    | cons b w ih => simp [List.reverse_cons,happ,digitMax,ih,max_comm]
  refine ⟨(Nat.cast_le.mpr (hmax _ _)).trans ha,?_⟩
  exact (Nat.cast_le.mpr ((hmax _ _).trans (hrev _).le)).trans ha

end
end Dedekind.SevenTwoEndMaximum
