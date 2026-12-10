import Dedekind.SmoothSquarefreeLaws
import Dedekind.SquarefreeSmoothSpectrum
import Dedekind.PrimorialSmooth
import Mathlib.Data.Nat.Prime.Factorial

/-! # Fixed-denominator laws with unrestricted prime multiplicities -/

open Filter Real Finset
open scoped Topology
namespace Dedekind.SmoothModulus
open FixedDenominator PricingMedian

theorem dimension_decay {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop)
    (hp : SmoothSquarefree.Smooth Q) : FullModulus.DimensionDecayAlong Q := by
  intro κ hκ θ hθ
  obtain ⟨η,hη,ε,hε,hb⟩ := BlockGrowth.eventual_dimension_smooth.{0} κ θ hκ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht.eventually hb,hp η hη] with n hn hf
  intro _
  exact hn hf

theorem limit_laws_along {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop) (hp : SmoothSquarefree.Smooth Q) :
    LimitLawsAlong Q := FullModulus.laws_of_dimension ht (dimension_decay ht hp)

theorem price_cdf_along {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop)
    (hp : SmoothSquarefree.Smooth Q) {d : ℝ} (hd : 0<d) (t : ℝ) :
    Tendsto (fun n => sampleMass (units (Q n)) (fun a =>
      priceScale (Q n) d*(midpointPrice a (Q n) d-d/4)≤t)) atTop (𝓝 (cauchyCDF t)) :=
  FixedDenominator.price_cdf_along Q ht hd (limit_laws_along ht hp).2.2.2.2 t

theorem price_median_along {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop)
    (hp : SmoothSquarefree.Smooth Q) {d : ℝ} (hd : 0<d) (m : ℕ→ℝ)
    (hm : ∀ᶠ n in atTop, IsSampleMedian (units (Q n))
      (fun a => |midpointPrice a (Q n) d-d/4|) (m n)) :
    Tendsto (fun n => m n/(d*log (Q n:ℝ)/(2*π*(Q n:ℝ)))) atTop (𝓝 1) := by
  apply midpoint_median_ratio_tendsto Q ht hd m hm
  exact fun _ hu => central_along (limit_laws_along ht hp).2.2.2.2 hu

private theorem factorial_factors (n : ℕ) : n.factorial.primeFactors=(primorial n).primeFactors := by
  rw [Primorial.primeFactors_eq]
  ext p
  simp only [Nat.mem_primeFactors,Finset.mem_filter,Finset.mem_range_succ_iff]
  exact ⟨fun ⟨hp,hd,_⟩ => ⟨hp.dvd_factorial.mp hd,hp⟩,
    fun ⟨hle,hp⟩ => ⟨hp,hp.dvd_factorial.mpr hle,(Nat.factorial_pos n).ne'⟩⟩

theorem factorial_smooth : SmoothSquarefree.Smooth Nat.factorial := by
  intro δ hδ
  filter_upwards [Primorial.prime_factors_subpower hδ] with n hn
  intro p hp
  have he := (factorial_factors n).trans (Primorial.primeFactors_eq n)
  have hd : primorial n ∣ n.factorial := by
    unfold primorial
    rw [←he]; exact Nat.prod_primeFactors_dvd _
  exact (hn p (factorial_factors n ▸ hp)).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) hd) hδ.le)

theorem factorial_laws : LimitLawsAlong Nat.factorial := by
  apply limit_laws_along _ factorial_smooth
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (Nat.lt_factorial_self hn).le

end Dedekind.SmoothModulus
