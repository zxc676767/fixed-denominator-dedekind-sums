import Dedekind.PrimeTowerFlattening
import Dedekind.SquarefreeBlockFlattening
import Dedekind.ShortWalkCofactor

/-! # Spectral decay for the true short translation along all deep prime powers -/

open Filter
open scoped Classical Topology

namespace Dedekind.PrimeTower

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)
open SpectralShortWalk (operator sigma)
open SpectralFlattening (Unitary Irreducible)

universe u

noncomputable section

/-- The convolution time and the minimum depth are independent of the prime
and of the interval length. The interval only needs to contain one complete
residue system modulo the coarse prime power. -/
theorem uniform_flattening (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) [NeZero p] (H : ℕ) [NeZero H],
      p.Prime → p^(n/L)≤H →
      l2 (doubles (empirical (shortWalk H (p^n))) k)≤((p:ℝ)^n)^(-(3/2:ℝ)+ζ) := by
  obtain ⟨δ,hδ,hs⟩ := choose_scale L hL ζ hζ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (BlockGrowth.small_losses hδ)
  let β := (3/2:ℝ)-ζ
  obtain ⟨k,hk⟩ := exists_nat_ge (β/δ)
  have hcount : β≤(k:ℝ)*δ := (div_le_iff₀ hδ).mp hk
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (8*L),eventually_ge_atTop N] with n hn hNn
  intro p _ H _ hp hH
  let q := (p:ℝ)^n
  have hq₁ : 1≤q := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hqN := hN (p^n) (hNn.trans (n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)))
  simp only [Nat.cast_pow] at hqN
  obtain ⟨hi,hl⟩ := hs p n hp hn hqN.1 hqN.2.1 hqN.2.2
  have h8 : 8≤n/L := (Nat.le_div_iff_mul_le hL).mpr hn
  have he : 3-2*β=2*ζ := by dsimp [β]; ring
  have h := ProjectedWalk.doubling_exponent (f:=empirical (shortWalk H (p^n)))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) q δ β hq₁ k hcount
    (fun j _ => finite_step hp hL h8 hH j δ β (by linarith only [hqN.1]) hi (by rwa [he]))
  simpa only [q,β,neg_sub,neg_add_eq_sub] using h

private theorem coarse_below_scale {p L : ℕ} (hp : p.Prime) {κ : ℝ}
    (hκ : 0<κ) (hLκ : 1≤κ*(L:ℝ)) (n : ℕ) :
    ((p^(n/L):ℕ):ℝ)≤((p^n:ℕ):ℝ)^κ := by
  have hs : ((n/L:ℕ):ℝ)*L≤n := by exact_mod_cast Nat.div_mul_le_self n L
  have hsn : ((n/L:ℕ):ℝ)≤(n:ℝ)*κ := calc
    _ ≤ ((n/L:ℕ):ℝ)*(κ*L) := by simpa using mul_le_mul_of_nonneg_left hLκ (Nat.cast_nonneg (n/L) : 0≤((n/L:ℕ):ℝ))
    _ = (((n/L:ℕ):ℝ)*L)*κ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hκ.le
  push_cast
  rw [←Real.rpow_natCast (p:ℝ) (n/L),←Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hsn

/-- Uniform flattening for every true interval above an arbitrary fixed
power, along all prime powers whose exponents tend to infinity. -/
theorem flattening_along {p n : ℕ→ℕ} (hp : ∀ i,(p i).Prime) (hn : Tendsto n atTop atTop) :
    IntervalFlattening.Along (fun i => p i ^ n i) := by
  intro κ hκ ζ hζ
  obtain ⟨L,hL⟩ := exists_nat_ge (1/κ)
  have hLp : 0<L := Nat.cast_pos.mp ((div_pos zero_lt_one hκ).trans_le hL)
  have hLκ : 1≤κ*(L:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hκ).mp hL
  obtain ⟨k,hk⟩ := uniform_flattening L hLp ζ hζ
  refine ⟨k,?_⟩
  filter_upwards [hn.eventually hk] with i h
  intro _ H _ hH
  letI : NeZero (p i) := ⟨(hp i).ne_zero⟩
  have hb := (coarse_below_scale (hp i) hκ hLκ (n i)).trans hH
  simpa only [Nat.cast_pow] using h (p i) H (hp i) (Nat.cast_le.mp hb)

/-- The spectral saving is uniform even if the prime changes with the depth.
There are no assumptions on the size of the prime or the ratio between
successive moduli. -/
theorem dimension_decay_along {p n : ℕ→ℕ} (hp : ∀ i,(p i).Prime) (hn : Tendsto n atTop atTop) :
    FullModulus.DimensionDecayAlong (fun i => p i ^ n i) :=
  (flattening_along hp hn).dimension

/-- Every fixed prime, including two and three. -/
theorem dimension_decay {p : ℕ} (hp : p.Prime) :
    FullModulus.DimensionDecayAlong (fun n => p^n) :=
  dimension_decay_along (fun _ => hp) tendsto_id

/-- The moduli of any such varying-prime tower tend to infinity. -/
theorem power_tendsto {p n : ℕ→ℕ} (hp : ∀ i,(p i).Prime) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => p i ^ n i) atTop atTop :=
  tendsto_atTop_mono (f:=n) (fun i => (n i).lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (hp i).two_le _)) hn

/-- All five fixed-denominator limits on arbitrary varying-prime deep towers. -/
theorem limit_laws_along {p n : ℕ→ℕ} (hp : ∀ i,(p i).Prime) (hn : Tendsto n atTop atTop) :
    FixedDenominator.LimitLawsAlong (fun i => p i ^ n i) :=
  FullModulus.laws_of_dimension (power_tendsto hp hn) (dimension_decay_along hp hn)

theorem cofactor_tendsto {p n a : ℕ→ℕ} (hp : ∀ i,(p i).Prime)
    (hn : Tendsto n atTop atTop) (hpos : ∀ᶠ i : ℕ in atTop,0<a i) :
    Tendsto (fun i => a i*p i ^ n i) atTop atTop :=
  tendsto_atTop_mono' atTop (f₁:=fun i => p i ^ n i)
    (hpos.mono fun i h => Nat.le_mul_of_pos_left (p i ^ n i) h) (power_tendsto hp hn)

/-- A cofactor may grow by any subpower of the main prime power and may
share that prime. Both the prime and its exponent may vary with the index. -/
theorem cofactor_laws_along {p n a : ℕ→ℕ} (hp : ∀ i,(p i).Prime)
    (hn : Tendsto n atTop atTop) (hpos : ∀ᶠ i : ℕ in atTop,0<a i)
    (ha : ∀ ρ : ℝ, 0<ρ → ∀ᶠ i : ℕ in atTop, (a i:ℝ)≤((p i ^ n i:ℕ):ℝ)^ρ) :
    FixedDenominator.LimitLawsAlong (fun i => a i * p i ^ n i) :=
  FullModulus.laws_of_dimension (cofactor_tendsto hp hn hpos) (((flattening_along hp hn).cofactor ha).dimension)

open FixedDenominator PricingMedian Real

/-- The signed, scaled midpoint price errors over the actual reduced
numerators converge to the standard Cauchy distribution. -/
theorem price_cdf_along {p n a : ℕ→ℕ} (hp : ∀ i,(p i).Prime)
    (hn : Tendsto n atTop atTop) (hpos : ∀ᶠ i : ℕ in atTop,0<a i)
    (ha : ∀ ρ : ℝ, 0<ρ → ∀ᶠ i : ℕ in atTop, (a i:ℝ)≤((p i ^ n i:ℕ):ℝ)^ρ)
    {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun i => let q := a i*p i ^ n i
      sampleMass (units q) (fun j => priceScale q d*(midpointPrice j q d-d/4)≤t)) atTop (𝓝 (cauchyCDF t)) :=
  FixedDenominator.price_cdf_along _ (cofactor_tendsto hp hn hpos) hd
    (cofactor_laws_along hp hn hpos ha).2.2.2.2 t

/-- Every choice of empirical median of the absolute price error has the
same first-order equivalent on the full cofactor family. -/
theorem price_median_along {p n a : ℕ→ℕ} (hp : ∀ i,(p i).Prime)
    (hn : Tendsto n atTop atTop) (hpos : ∀ᶠ i : ℕ in atTop,0<a i)
    (ha : ∀ ρ : ℝ, 0<ρ → ∀ᶠ i : ℕ in atTop, (a i:ℝ)≤((p i ^ n i:ℕ):ℝ)^ρ)
    {d : ℝ} (hd : 0<d) (m : ℕ→ℝ)
    (hm : ∀ᶠ i : ℕ in atTop, let q := a i*p i ^ n i
      IsSampleMedian (units q) (fun j => |midpointPrice j q d-d/4|) (m i)) :
    Tendsto (fun i => let q := a i*p i ^ n i
      m i/(d*log (q:ℝ)/(2*π*(q:ℝ)))) atTop (𝓝 1) := by
  apply midpoint_median_ratio_tendsto _ (cofactor_tendsto hp hn hpos) hd m hm
  exact fun _ ht => central_along (cofactor_laws_along hp hn hpos ha).2.2.2.2 ht

end
end Dedekind.PrimeTower
