import Dedekind.Symmetry
import Dedekind.DenseGroupSquare
import Dedekind.ReducedGridRay

/-! # The central point of the signed limit, along all integer denominators -/

open Filter Finset
open scoped Topology Classical

namespace Dedekind.FixedDenominator

noncomputable section

open DenseGroup

/-- The normalized mass of exact zeros is bounded by the inverse size of
the image of the squaring map on units. -/
theorem zero_mass_bound {q : ℕ} (hq : 2 ≤ q) :
    PricingMedian.sampleMass (units q) (fun a => sawSum a q = 0) ≤
      (8 : ℝ)^q.primeFactors.card / q := by
  letI : NeZero q := ⟨by omega⟩
  let Z := (units q).filter (fun a => sawSum a q = 0)
  let e : ↥Z ↪ (ZMod q)ˣ :=
    ⟨fun a => reducedUnitEquiv q ⟨a.val,(mem_filter.mp a.property).1⟩, by
      intro a b h
      exact Subtype.ext (congrArg (fun v : ↥(units q) => v.val) ((reducedUnitEquiv q).injective h))⟩
  let U := (univ : Finset ↥Z).map e
  let f := squareHom (ZMod q)ˣ
  have hZ : U.card = Z.card := by simp [U]
  have sub : U.image f ⊆ {-1} := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    rw [mem_singleton]
    apply Units.ext
    change (a.val : ZMod q)^2 = -1
    exact square_eq_neg_one_of_sawSum_zero hq (mem_filter.mp a.property).1
      (mem_filter.mp a.property).2
  have hone : (U.image f).card ≤ 1 := by simpa using card_le_card sub
  have hi : Z.card * unitSquareCount q ≤ q.totient := calc
    _ = U.card * Nat.card f.range := by rw [hZ]
    _ ≤ (U.image f).card * Fintype.card (ZMod q)ˣ := hom_image_proportion f U
    _ ≤ 1 * Fintype.card (ZMod q)ˣ := Nat.mul_le_mul_right _ hone
    _ = _ := by rw [one_mul, ZMod.card_units_eq_totient]
  have hsize : Z.card * q ≤ 8^q.primeFactors.card * q.totient := calc
    _ ≤ Z.card * (8^q.primeFactors.card * unitSquareCount q) :=
      Nat.mul_le_mul_left _ (modulus_le_unitSquareCount q)
    _ = 8^q.primeFactors.card * (Z.card * unitSquareCount q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hi
  change (Z.card : ℝ)/(units q).card ≤ _
  rw [units_card_eq_totient]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))) (by exact_mod_cast (show 0 < q by omega))).mpr
  exact_mod_cast hsize

/-- Power-saving bound for ties, with a loss of any fixed positive exponent. -/
theorem zero_mass_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q →
      PricingMedian.sampleMass (units q) (fun a => sawSum a q = 0) ≤ C*(q:ℝ)^(δ-1) := by
  obtain ⟨C,hC,hfour⟩ := four_pow_primeFactors_subpower (δ := δ/2) (by positivity)
  refine ⟨C^2, by positivity, ?_⟩
  intro q hq
  have hpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hf := hfour q (by omega)
  have h8 : (8 : ℝ)^q.primeFactors.card ≤ C^2*(q:ℝ)^δ := calc
    _ ≤ (16 : ℝ)^q.primeFactors.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((4 : ℝ)^q.primeFactors.card)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ (C*(q:ℝ)^(δ/2))^2 := pow_le_pow_left₀ (by positivity) hf _
    _ = _ := by rw [mul_pow, sq ((q:ℝ)^(δ/2)), ← Real.rpow_add hpos, add_halves]
  calc
    _ ≤ _ := zero_mass_bound hq
    _ ≤ (C^2*(q:ℝ)^δ)/q := div_le_div_of_nonneg_right h8 hpos.le
    _ = _ := by rw [Real.rpow_sub hpos, Real.rpow_one, mul_div_assoc]

theorem zero_mass_tendsto : Tendsto
    (fun q => PricingMedian.sampleMass (units q) (fun a => sawSum a q = 0)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := zero_mass_subpower (δ := 1/2) (by norm_num)
  have hpow : Tendsto (fun q : ℕ => (q:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall (fun q => by unfold PricingMedian.sampleMass; positivity))
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq
    simpa only [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num] using hC q hq
  · simpa only [mul_zero] using hpow.const_mul C

/-- The CDF at the origin, unconditionally and without averaging denominators. -/
theorem signed_cdf_at_zero : Tendsto
    (fun q => PricingMedian.sampleMass (units q) (fun a => scaledSum q a ≤ 0))
      atTop (𝓝 (cauchyCDF 0)) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add zero_mass_tendsto).div_const 2
  apply (show Tendsto (fun q => (1+PricingMedian.sampleMass (units q)
      (fun a => sawSum a q = 0))/2) atTop (𝓝 (cauchyCDF 0)) from by
    simpa [cauchyCDF] using h).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with q hq
  exact (central_sample_exact hq).symm

end
end Dedekind.FixedDenominator
