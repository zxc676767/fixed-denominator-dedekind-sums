import Dedekind.BarkanMoment
import Dedekind.Median
import Dedekind.TypicalScale

/-!
# Statements of the fixed-denominator laws for the actual empirical samples

Each limit is over the filter of all integer denominators. The marked law
uses disjoint parity--amplitude bins, including unbounded upper tails.
The implications proved here concern the actual data returned by Euclid.
-/

open Filter Set
open scoped Topology Classical

namespace Dedekind.FixedDenominator

noncomputable section

open PricingMedian (sampleMass)

def rate (x : ℝ) : ℝ := 12/(Real.pi^2*x)

def poissonMass (mean : ℝ) (k : ℕ) : ℝ := Real.exp (-mean) * mean^k / k.factorial

def cauchyCDF (t : ℝ) : ℝ := 1/2 + Real.arctan t / Real.pi

def scaledSum (q a : ℕ) : ℝ := 2*Real.pi*sawSum a q / Real.log (q:ℝ)

def scaledAlternating (q a : ℕ) : ℝ :=
  Real.pi * (alternating (digits a q) : ℝ) / (6*Real.log (q:ℝ))

/-- A strict exceedance, with its integer threshold computed before counting. -/
def exceed (q a : ℕ) (x : ℝ) : ℕ :=
  digitCount (digits a q) (⌊x*Real.log (q:ℝ)⌋₊+1)

structure Bin where
  /-- The first digit occupies the odd class. -/
  odd : Bool
  lower : ℝ
  /-- No upper endpoint denotes the entire tail. -/
  upper : Option ℝ

def Bin.Valid (b : Bin) : Prop :=
  0 < b.lower ∧ ∀ u ∈ b.upper, b.lower < u

def Bin.InAmplitude (b : Bin) (y : ℝ) : Prop :=
  b.lower < y ∧ ∀ u ∈ b.upper, y ≤ u

def Bin.Separate (b c : Bin) : Prop :=
  b.odd ≠ c.odd ∨ ∀ y, ¬(b.InAmplitude y ∧ c.InAmplitude y)

def Bin.intensity (b : Bin) : ℝ :=
  (6/Real.pi^2)*(1/b.lower - b.upper.elim 0 (fun u => 1/u))

def markedCount (q a : ℕ) (b : Bin) : ℕ :=
  ((digits a q).zipIdx.filter (fun v =>
    decide (((v.2 % 2 == 0) = b.odd) ∧ b.InAmplitude ((v.1:ℝ)/Real.log q)))).length

/-- Joint convergence on every finite collection of disjoint marked bins. -/
def MarkedPoissonLaw : Prop :=
  ∀ (m : ℕ) (bins : Fin m → Bin), (∀ i, (bins i).Valid) →
    (∀ i j, i ≠ j → (bins i).Separate (bins j)) → ∀ k : Fin m → ℕ,
    Tendsto (fun q => sampleMass (units q) (fun a => ∀ i, markedCount q a (bins i) = k i))
      atTop (𝓝 (∏ i, poissonMass (bins i).intensity (k i)))

def CountLaw : Prop :=
  ∀ (x : ℝ), 0 < x → ∀ k : ℕ,
    Tendsto (fun q => sampleMass (units q) (fun a => exceed q a x = k))
      atTop (𝓝 (poissonMass (rate x) k))

def FactorialMomentLaw : Prop :=
  ∀ (x : ℝ), 0 < x → ∀ k : ℕ,
    Tendsto (fun q => average q (fun a => ((exceed q a x).descFactorial k : ℝ)))
      atTop (𝓝 ((rate x)^k))

def MaximumLaw : Prop :=
  ∀ (x : ℝ), 0 < x →
    Tendsto (fun q => sampleMass (units q) (fun a =>
      (digitMax (digits a q) : ℝ) ≤ x*Real.log q)) atTop (𝓝 (Real.exp (-(rate x))))

def SignedLaw (X : ℕ → ℕ → ℝ) : Prop :=
  ∀ t, Tendsto (fun q => sampleMass (units q) (fun a => X q a ≤ t)) atTop (𝓝 (cauchyCDF t))

/-- The manuscript's probability conclusions in terms of reduced numerators. -/
def FixedDenominatorLimitLaws : Prop :=
  MarkedPoissonLaw ∧ CountLaw ∧ FactorialMomentLaw ∧ MaximumLaw ∧ SignedLaw scaledSum

theorem exceed_zero_iff {q : ℕ} (a : ℕ) {x : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    exceed q a x = 0 ↔ (digitMax (digits a q) : ℝ) ≤ x*Real.log q := by
  have hw : 0 ≤ x*Real.log (q:ℝ) := mul_nonneg hx (Real.log_nonneg (by exact_mod_cast hq))
  rw [← Nat.le_floor_iff hw]
  have h := digitCount_pos_iff (digits a q) (t := ⌊x*Real.log (q:ℝ)⌋₊+1) (by omega)
  unfold exceed
  omega

/-- Zero exceedances give the Fréchet CDF on the actual numerator samples. -/
theorem maximum_of_count (hc : CountLaw) : MaximumLaw := by
  intro x hx
  have h := hc x hx 0
  simp only [poissonMass, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
  have he : (fun a => exceed q a x = 0) = (fun a => (digitMax (digits a q) : ℝ) ≤ x*Real.log q) :=
    funext (fun a => propext (exceed_zero_iff a hx.le hq))
  rw [he]

private theorem sample_mono {ι : Type*} (s : Finset ι) {P Q : ι → Prop}
    (h : ∀ a ∈ s, P a → Q a) : sampleMass s P ≤ sampleMass s Q := by
  have sub : s.filter P ⊆ s.filter Q := by
    intro a ha
    obtain ⟨ha,hp⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha,h a ha hp⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub) (Nat.cast_nonneg _)

private theorem below_close {F : ℝ → ℝ} {t l : ℝ} (hf : ContinuousAt F t) (hl : l < F t) :
    ∃ u < t, l < F u := by
  have h : ∀ᶠ u in 𝓝[<] t, l < F u :=
    ((tendsto_order.mp hf).1 l hl).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  exact (hu.and h).exists

private theorem above_close {F : ℝ → ℝ} {t l : ℝ} (hf : ContinuousAt F t) (hl : F t < l) :
    ∃ u > t, F u < l := by
  have h : ∀ᶠ u in 𝓝[>] t, F u < l :=
    ((tendsto_order.mp hf).2 l hl).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
  exact (hu.and h).exists

private theorem cauchy_cont : Continuous cauchyCDF :=
  continuous_const.add (Real.continuous_arctan.div_const Real.pi)

/-- Uniformly vanishing error preserves the Cauchy distribution along finite samples,
including samples with atoms at the test threshold. -/
theorem signed_along_of_uniform {D : ℕ → Finset ℕ} {X Y : ℕ → ℕ → ℝ} {r : ℕ → ℝ}
    (hX : ∀ t : ℝ, Tendsto (fun n => sampleMass (D n) (fun a => X n a ≤ t))
      atTop (𝓝 (cauchyCDF t)))
    (hr : Tendsto r atTop (𝓝 0))
    (hXY : ∀ᶠ n in atTop, ∀ a ∈ D n, |X n a - Y n a| ≤ r n) :
    ∀ t : ℝ, Tendsto (fun n => sampleMass (D n) (fun a => Y n a ≤ t))
      atTop (𝓝 (cauchyCDF t)) := by
  intro t
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨u, hu, hlu⟩ := below_close cauchy_cont.continuousAt hl
    filter_upwards [(tendsto_order.mp (hX u)).1 _ hlu,
      (tendsto_order.mp hr).2 (t-u) (by linarith), hXY] with q hq he hdist
    apply hq.trans_le
    apply sample_mono
    intro a ha hxa
    linarith [(abs_le.mp (hdist a ha)).1]
  · intro l hl
    obtain ⟨u, hu, hul⟩ := above_close cauchy_cont.continuousAt hl
    filter_upwards [(tendsto_order.mp (hX u)).2 _ hul,
      (tendsto_order.mp hr).2 (u-t) (by linarith), hXY] with q hq he hdist
    apply lt_of_le_of_lt _ hq
    apply sample_mono
    intro a ha hya
    linarith [(abs_le.mp (hdist a ha)).2]

theorem signedLaw_of_uniform {X Y : ℕ → ℕ → ℝ} {r : ℕ → ℝ} (hX : SignedLaw X)
    (hr : Tendsto r atTop (𝓝 0))
    (hXY : ∀ᶠ q in atTop, ∀ a ∈ units q, |X q a - Y q a| ≤ r q) : SignedLaw Y :=
  signed_along_of_uniform hX hr hXY

/-- The two Cauchy claims are equivalent without any analytic hypothesis. -/
theorem signedLaw_iff_alternating : SignedLaw scaledSum ↔ SignedLaw scaledAlternating := by
  let r := fun q : ℕ => (Real.pi/2)/Real.log (q:ℝ)
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h : ∀ᶠ q in atTop, ∀ a ∈ units q, |scaledSum q a - scaledAlternating q a| ≤ r q := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq a ha
    have hlog : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
    have hscale : 0 ≤ Real.pi/(6*Real.log (q:ℝ)) := by positivity
    have he : scaledSum q a - scaledAlternating q a =
        (Real.pi/(6*Real.log (q:ℝ)))*(normalizedSum a q - (alternating (digits a q) : ℝ)) := by
      unfold scaledSum scaledAlternating normalizedSum
      ring
    rw [he, abs_mul, abs_of_nonneg hscale]
    calc
      _ ≤ Real.pi/(6*Real.log (q:ℝ))*3 :=
        mul_le_mul_of_nonneg_left (normalized_alternating_bound_units hq ha) hscale
      _ = r q := by dsimp [r]; ring
  refine ⟨fun hs => signedLaw_of_uniform hs hr h, fun hs => signedLaw_of_uniform hs hr ?_⟩
  simpa only [abs_sub_comm (scaledAlternating _ _)] using h

private theorem central_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sampleMass s (fun a => |f a| ≤ t) =
    sampleMass s (fun a => f a ≤ t) - sampleMass s (fun a => f a < -t) := by
  let A := s.filter (fun a => f a < -t)
  let B := s.filter (fun a => |f a| ≤ t)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (not_lt_of_ge (abs_le.mp (Finset.mem_filter.mp hb).2).1) (Finset.mem_filter.mp ha).2
  have hu : A ∪ B = s.filter (fun a => f a ≤ t) := by
    ext a
    simp only [A, B, Finset.mem_union, Finset.mem_filter, abs_le]
    constructor
    · rintro (⟨ha,h⟩|⟨ha,_,h⟩)
      · exact ⟨ha,by linarith⟩
      · exact ⟨ha,h⟩
    · rintro ⟨ha,h⟩
      by_cases hlt : f a < -t
      · exact Or.inl ⟨ha,hlt⟩
      · exact Or.inr ⟨ha,le_of_not_gt hlt,h⟩
  unfold PricingMedian.sampleMass
  rw [← hu, Finset.card_union_of_disjoint hd, Nat.cast_add, add_div]
  change (B.card:ℝ)/s.card = (A.card:ℝ)/s.card + (B.card:ℝ)/s.card - (A.card:ℝ)/s.card
  ring

/-- Central probabilities for the same sequence of finite samples as the signed law. -/
theorem central_along {D : ℕ → Finset ℕ} {X : ℕ → ℕ → ℝ}
    (hX : ∀ u : ℝ, Tendsto (fun n => sampleMass (D n) (fun a => X n a ≤ u))
      atTop (𝓝 (cauchyCDF u))) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => sampleMass (D n) (fun a => |X n a| ≤ t)) atTop
      (𝓝 (2/Real.pi*Real.arctan t)) := by
  have hlo : Tendsto (fun n => sampleMass (D n) (fun a => X n a < -t)) atTop
      (𝓝 (cauchyCDF (-t))) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      obtain ⟨u,hu,hlu⟩ := below_close cauchy_cont.continuousAt hl
      filter_upwards [(tendsto_order.mp (hX u)).1 _ hlu] with q h
      exact h.trans_le (sample_mono _ (fun a _ hxa => lt_of_le_of_lt hxa hu))
    · intro l hl
      filter_upwards [(tendsto_order.mp (hX (-t))).2 _ hl] with q h
      exact lt_of_le_of_lt (sample_mono _ (fun a _ hxa => le_of_lt hxa)) h
  simp_rw [central_eq _ _ ht.le]
  have h := (hX t).sub hlo
  convert h using 2
  unfold cauchyCDF
  rw [Real.arctan_neg]
  ring

theorem central_of_signed {X : ℕ → ℕ → ℝ} (hX : SignedLaw X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun q => sampleMass (units q) (fun a => |X q a| ≤ t)) atTop
      (𝓝 (2/Real.pi*Real.arctan t)) :=
  central_along hX ht

/-- The signed law in the manuscript directly implies the pricing conclusion
along every denominator sequence and for every choice of absolute median. -/
theorem price_median_of_signed (hc : SignedLaw scaledSum) (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    {d : ℝ} (hd : 0 < d) (m : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, PricingMedian.IsSampleMedian (units (q n))
      (fun a => |midpointPrice a (q n) d - d/4|) (m n)) :
    Tendsto (fun n => m n/(d*Real.log (q n : ℝ)/(2*Real.pi*(q n : ℝ)))) atTop (𝓝 1) := by
  apply PricingMedian.midpoint_median_ratio_tendsto q hq hd m hm
  exact fun t ht => (central_of_signed hc ht).comp hq

end
end Dedekind.FixedDenominator
