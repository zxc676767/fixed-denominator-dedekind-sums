import Dedekind.Midpoint

/-!
# Empirical medians of the midpoint pricing error

The arithmetic input is convergence of the central probabilities for the
scaled Dedekind sum. The median may be chosen anywhere in the usual
closed interval of sample medians. All probabilities give equal weight
to each reduced numerator.
-/

open Filter
open scoped Topology Classical

namespace Dedekind.PricingMedian

noncomputable section

def sampleMass {ι : Type*} (D : Finset ι) (p : ι → Prop) : ℝ :=
  ((D.filter p).card : ℝ) / (D.card : ℝ)

/-- At least half the observations are on either closed side of a median. -/
def IsSampleMedian {ι : Type*} (D : Finset ι) (f : ι → ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ sampleMass D (fun i => f i ≤ m) ∧
  1 / 2 ≤ sampleMass D (fun i => m ≤ f i)

private theorem mass_mono {ι : Type*} {D : Finset ι} {p r : ι → Prop}
    (h : ∀ i ∈ D, p i → r i) : sampleMass D p ≤ sampleMass D r := by
  have hsub : D.filter p ⊆ D.filter r := by
    intro i hi
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, h i hi hp⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card hsub

private theorem disjoint_mass_le_one {ι : Type*} {D : Finset ι} {p r : ι → Prop}
    (h : ∀ i ∈ D, p i → ¬ r i) : sampleMass D p + sampleMass D r ≤ 1 := by
  have hd : Disjoint (D.filter p) (D.filter r) := by
    refine Finset.disjoint_left.mpr fun i hp hr => ?_
    exact h i (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
  have hcard : (D.filter p).card + (D.filter r).card ≤ D.card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  unfold sampleMass
  by_cases hD : D.card = 0
  · simp [hD]
  · have hpos : 0 < (D.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
    rw [← add_div, div_le_one hpos]
    exact_mod_cast hcard

theorem IsSampleMedian.const_mul {ι : Type*} {D : Finset ι} {f : ι → ℝ} {m c : ℝ}
    (h : IsSampleMedian D f m) (hc : 0 < c) :
    IsSampleMedian D (fun i => c * f i) (c * m) := by
  simpa only [IsSampleMedian, mul_le_mul_iff_right₀ hc] using h

private theorem median_bracket {ι : Type*} {D : Finset ι} {f g : ι → ℝ} {m r l u : ℝ}
    (hm : IsSampleMedian D g m) (he : ∀ i ∈ D, |g i - f i| ≤ r)
    (hl : sampleMass D (fun i => f i ≤ l) < 1 / 2)
    (hu : 1 / 2 < sampleMass D (fun i => f i ≤ u)) :
    l - r < m ∧ m ≤ u + r := by
  constructor
  · by_contra! hbad
    have hsub : sampleMass D (fun i => g i ≤ m) ≤ sampleMass D (fun i => f i ≤ l) := by
      apply mass_mono
      intro i hi hgi
      have hi' := (abs_le.mp (he i hi)).1
      linarith
    exact (not_lt_of_ge (hm.1.trans hsub)) hl
  · by_contra! hbad
    have hsum : sampleMass D (fun i => f i ≤ u) + sampleMass D (fun i => m ≤ g i) ≤ 1 := by
      apply disjoint_mass_le_one
      intro i hi hfi hgi
      have hi' := (abs_le.mp (he i hi)).2
      linarith
    linarith [hm.2]

/-- A vanishing uniform perturbation preserves every median of a sample
whose central probabilities converge to those of the standard Cauchy law. -/
theorem median_tendsto_of_cauchy_central {ι : Type*} (D : ℕ → Finset ι)
    (f g : ℕ → ι → ℝ) (m r : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, IsSampleMedian (D n) (g n) (m n))
    (he : ∀ᶠ n in atTop, ∀ i ∈ D n, |g n i - f n i| ≤ r n)
    (hr : Tendsto r atTop (𝓝 0))
    (hc : ∀ t : ℝ, 0 < t → Tendsto (fun n => sampleMass (D n) (fun i => f n i ≤ t))
      atTop (𝓝 (2 / Real.pi * Real.arctan t))) :
    Tendsto m atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := min (ε / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hη₁ : η ≤ 1 / 4 := min_le_right _ _
  have hc₁ : 2 / Real.pi * Real.arctan 1 = 1 / 2 := by
    rw [Real.arctan_one]
    field_simp [Real.pi_ne_zero]
    ring
  have hmono : StrictMono (fun t => 2 / Real.pi * Real.arctan t) :=
    fun _ _ h => mul_lt_mul_of_pos_left (Real.arctan_lt_arctan h) (by positivity)
  have hlo : 2 / Real.pi * Real.arctan (1 - η) < 1 / 2 := by
    rw [← hc₁]
    exact hmono (by linarith : 1 - η < 1)
  have hhi : 1 / 2 < 2 / Real.pi * Real.arctan (1 + η) := by
    rw [← hc₁]
    exact hmono (by linarith : 1 < 1 + η)
  have hlo' := (tendsto_order.mp (hc (1 - η) (by linarith))).2 _ hlo
  have hhi' := (tendsto_order.mp (hc (1 + η) (by linarith))).1 _ hhi
  have hr' := (tendsto_order.mp hr).2 η hη
  filter_upwards [hm, he, hlo', hhi', hr'] with n hn he' hl hu hsmall
  obtain ⟨hl', hu'⟩ := median_bracket hn he' hl hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

def absDedekindStatistic (a N : ℕ) : ℝ :=
  Real.pi / (6 * Real.log (N : ℝ)) * |normalizedSum a N|

def priceScale (N : ℕ) (d : ℝ) : ℝ := 2 * Real.pi * (N : ℝ) / (d * Real.log (N : ℝ))

private theorem log_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < N by omega))

theorem absDedekindStatistic_eq {N : ℕ} (hN : 2 ≤ N) (a : ℕ) :
    absDedekindStatistic a N = |2 * Real.pi * sawSum a N / Real.log (N : ℝ)| := by
  unfold absDedekindStatistic normalizedSum
  simp only [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (log_pos hN)]
  norm_num
  ring

/-- Uniform price-to-arithmetic comparison for every reduced numerator. -/
theorem midpoint_scaled_uniform {N a : ℕ} (hN : 2 ≤ N) (ha : a.Coprime N)
    {d : ℝ} (hd : 0 < d) :
    |priceScale N d * |midpointPrice a N d - d / 4| - absDedekindStatistic a N| ≤
      (Real.pi / 2) / Real.log (N : ℝ) := by
  have hL := log_pos hN
  have hk : 0 < Real.pi / (6 * Real.log (N : ℝ)) := by positivity
  have hs : priceScale N d * |midpointPrice a N d - d / 4| =
      (Real.pi / (6 * Real.log (N : ℝ))) *
        (12 * (N : ℝ) * |midpointPrice a N d - d / 4| / d) := by
    unfold priceScale
    field_simp [hL.ne', hd.ne']
    ring
  rw [hs, absDedekindStatistic, ← mul_sub, abs_mul, abs_of_pos hk]
  calc
    _ ≤ (Real.pi / (6 * Real.log (N : ℝ))) * 3 :=
      mul_le_mul_of_nonneg_left (midpoint_scaled_abs_error_bound hN ha hd) hk.le
    _ = _ := by ring

/-- On any denominator sequence for which the Cauchy central-probability
limit is known, the ratio of *every* unscaled absolute-price-error median
to `d log q / (2 π q)` tends to one. -/
theorem midpoint_median_ratio_tendsto (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    {d : ℝ} (hd : 0 < d) (m : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, IsSampleMedian (units (q n))
      (fun a => |midpointPrice a (q n) d - d / 4|) (m n))
    (hc : ∀ t : ℝ, 0 < t → Tendsto (fun n => sampleMass (units (q n))
      (fun a => |2 * Real.pi * sawSum a (q n) / Real.log (q n : ℝ)| ≤ t))
      atTop (𝓝 (2 / Real.pi * Real.arctan t))) :
    Tendsto (fun n => m n / (d * Real.log (q n : ℝ) / (2 * Real.pi * (q n : ℝ))))
      atTop (𝓝 1) := by
  have h2 := hq.eventually_ge_atTop 2
  have htop : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hL := Real.tendsto_log_atTop.comp htop
  have hr : Tendsto (fun n => (Real.pi / 2) / Real.log (q n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hL).const_mul (Real.pi / 2)
  have hresult := median_tendsto_of_cauchy_central (fun n => units (q n))
    (fun n a => absDedekindStatistic a (q n))
    (fun n a => priceScale (q n) d * |midpointPrice a (q n) d - d / 4|)
    (fun n => priceScale (q n) d * m n) _ ?_ ?_ hr ?_
  · convert hresult using 1
    funext n
    unfold priceScale
    ring_nf
    simp only [inv_inv]
    ring
  · filter_upwards [hm, h2] with n hn hN
    apply hn.const_mul
    unfold priceScale
    have hpos : 0 < (q n : ℝ) := by exact_mod_cast (show 0 < q n by omega)
    have := log_pos hN
    positivity
  · filter_upwards [h2] with n hN
    intro a ha
    exact midpoint_scaled_uniform hN (Finset.mem_filter.mp ha).2 hd
  · intro t ht
    apply (hc t ht).congr'
    filter_upwards [h2] with n hN
    simp_rw [absDedekindStatistic_eq hN]

end

end Dedekind.PricingMedian
