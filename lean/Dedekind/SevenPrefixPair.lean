import Dedekind.SevenStoppedCorrelation
import Dedekind.PrefixLaw

/-! # Joint maximum of logarithmic Euclidean prefixes at inverse numerators -/

open Filter Finset
open scoped BigOperators Topology Classical

namespace Dedekind.SevenPrefixPair
open SevenStoppedCorrelation (inverseNumerator mass probability)

noncomputable section

private def window (z : ℝ) (q : ℕ) : ℕ := ⌊z * Real.log (q : ℝ)⌋₊
private def radius (c : ℝ) : ℝ := 1/4 + c*Real.log 3
private def bound (α : ℝ) (q : ℕ) : ℕ := ⌊(q : ℝ)^α⌋₊
private def limit (c z : ℝ) : ℝ := Real.exp (-(c/z)/Real.log 2)
private def family (c z : ℝ) (q Q : ℕ) := kept (window z q) (window c q) Q
private def descendants (Q : ℕ) (U : Finset (List ℕ)) :=
  (admissibleWords Q).filter fun w => ∃ v ∈ U, v <+: w

private theorem family_sub (c z : ℝ) (q Q : ℕ) : family c z q Q ⊆ admissibleWords Q := by
  intro v hv
  obtain ⟨hw,hK⟩ := mem_filter.mp hv
  exact mem_admissibleWords.mpr ⟨fun b hb => (((mem_digitWords _ _ _).mp hw).2 b hb).1, hK⟩

private theorem prefix_of_stopped {q Q a : ℕ} {w v : List ℕ} (hstop : a ∈ stoppedWordSample q Q w)
    (had : v ∈ admissibleWords Q) (hv : v <+: digits a q) : v <+: w := by
  have hword := (mem_sdiff.mp hstop).1
  obtain ⟨ha,hw⟩ := mem_filter.mp hword
  rcases List.prefix_or_prefix_of_prefix hv hw with h | ⟨t,rfl⟩
  · exact h
  cases t with
  | nil => simp
  | cons b t =>
    have hp : w++[b] <+: w++b::t := ⟨t, by simp⟩
    have hc : w++[b] ∈ admissibleChildren Q w := mem_filter.mpr
      ⟨mem_admissibleWords_of_prefix hp had, b, rfl⟩
    exact ((mem_sdiff.mp hstop).2 (mem_biUnion.mpr
      ⟨w++[b],hc,mem_filter.mpr ⟨ha,hp.trans hv⟩⟩)).elim

private theorem descendants_sample {q Q : ℕ} (hQ : 1 ≤ Q) (U : Finset (List ℕ))
    (hU : U ⊆ admissibleWords Q) :
    (descendants Q U).biUnion (stoppedWordSample q Q) = U.biUnion (wordSample q) := by
  ext a
  constructor
  · intro ha
    obtain ⟨w,hw,hs⟩ := mem_biUnion.mp ha
    obtain ⟨v,hv,hp⟩ := (mem_filter.mp hw).2
    obtain ⟨hu,hw'⟩ := mem_filter.mp (mem_sdiff.mp hs).1
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hu,hp.trans hw'⟩⟩
  · intro ha
    obtain ⟨v,hv,hs⟩ := mem_biUnion.mp ha
    obtain ⟨hu,hp⟩ := mem_filter.mp hs
    rw [← stoppedWords_cover_units q Q hQ,mem_biUnion] at hu
    obtain ⟨w,hw,hstop⟩ := hu
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,v,hv,prefix_of_stopped hstop (hU hv) hp⟩,hstop⟩

private theorem bound_pos {α : ℝ} (hα : 0 ≤ α) {q : ℕ} (hq : 1 ≤ q) : 1 ≤ bound α q :=
  Nat.le_floor (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ q by exact_mod_cast hq) hα)

private theorem kept_marginals (c z : ℝ) (hc : 0 < c) (hc' : 4*c*Real.log 3 < 1) (hz : 0 < z) :
    let Q := bound (radius c)
    Tendsto (fun q : ℕ => wordFamilyMass q (family c z q (Q q))) atTop (𝓝 (limit c z)) ∧
    Tendsto (fun q : ℕ => mass (Q q) (descendants (Q q) (family c z q (Q q)))) atTop
      (𝓝 (limit c z)) := by
  let Q := bound (radius c)
  let U := fun q => family c z q (Q q)
  let S := fun q => descendants (Q q) (U q)
  obtain ⟨hα,hh,hN,hm,hT⟩ := prefix_scale c z hc hc' hz
  have hk : Tendsto (fun q => wordFamilyMass q (U q)) atTop (𝓝 (limit c z)) :=
    kept_limit hα hh _ _ hN hm hT
  refine ⟨hk,?_⟩
  have hS (q : ℕ) : S q ⊆ admissibleWords (Q q) := filter_subset ..
  have hE := stoppedFamily_Lebesgue_transfer hα hh S (Eventually.of_forall hS)
  have he : Tendsto (fun q => wordFamilyMass q (U q) - mass (Q q) (S q)) atTop (𝓝 0) := by
    apply hE.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    change (((S q).biUnion (stoppedWordSample q (Q q))).card : ℝ)/(units q).card -
      _ = (((U q).biUnion (wordSample q)).card : ℝ)/(units q).card - _
    have hSet : (S q).biUnion (stoppedWordSample q (Q q)) = (U q).biUnion (wordSample q) :=
      descendants_sample (Q := Q q) (bound_pos hα hq) _ (family_sub c z q (Q q))
    rw [SevenStoppedCorrelation.mass_eq_volume _ (hS q),hSet]
    rfl
  simpa only [sub_sub_cancel,sub_zero] using hk.sub he

private def observed (q m : ℕ) (z : ℝ) : Finset ℕ :=
  (units q).filter fun a => (digitMax ((digits a q).take m) : ℝ) ≤ z

private theorem max_le (v : List ℕ) (N : ℕ) : digitMax v ≤ N ↔ ∀ b ∈ v, b ≤ N := by
  induction v with
  | nil => simp [digitMax]
  | cons b v ih => simp [digitMax,ih]

private theorem kept_sub_observed (q m : ℕ) {z : ℝ} (hz : 0 ≤ z) (Q : ℕ) :
    (kept ⌊z⌋₊ m Q).biUnion (wordSample q) ⊆ observed q m z := by
  intro a ha
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp ha
  obtain ⟨hu,t,he⟩ := mem_filter.mp h
  obtain ⟨hm,hb⟩ := (mem_digitWords _ _ _).mp (mem_filter.mp hv).1
  have heq : (digits a q).take m = v := by rw [← he,← hm]; simp
  apply mem_filter.mpr
  refine ⟨hu,?_⟩
  rw [heq]
  exact (Nat.cast_le.mpr ((max_le _ _).mpr (fun b h => (hb b h).2))).trans (Nat.floor_le hz)

private def perm (q : ℕ) [NeZero q] : ↥(units q) ≃ ↥(units q) :=
  (reducedUnitEquiv q).trans ((PrimePowerCorrelation.negInvEquiv q).trans (reducedUnitEquiv q).symm)

private theorem perm_val (q : ℕ) [NeZero q] (a : ↥(units q)) :
    (perm q a).val = inverseNumerator q a.val :=
  congrArg (fun z : ZMod q => (-z).val) (ZMod.inv_coe_unit (reducedUnitEquiv q a)).symm

private theorem inverse_mem {q a : ℕ} [NeZero q] (ha : a ∈ units q) :
    inverseNumerator q a ∈ units q := (perm_val q ⟨a,ha⟩) ▸ (perm q ⟨a,ha⟩).property

private theorem inverse_injective {q : ℕ} [NeZero q] : (units q : Set ℕ).InjOn (inverseNumerator q) := by
  intro a ha b hb hab
  have he : perm q ⟨a,ha⟩ = perm q ⟨b,hb⟩ := Subtype.ext
    ((perm_val q ⟨a,ha⟩).trans (hab.trans (perm_val q ⟨b,hb⟩).symm))
  exact congrArg Subtype.val ((perm q).injective he)

private def pairSet (q : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (units q).filter fun a => a ∈ A ∧ inverseNumerator q a ∈ B

private theorem pair_card_bounds {q : ℕ} [NeZero q] {A B S T : Finset ℕ}
    (hS : S ⊆ A) (hT : T ⊆ B) :
    (pairSet q S T).card ≤ (pairSet q A B).card ∧
    (pairSet q A B).card ≤ (pairSet q S T).card + (A.card-S.card) + (B.card-T.card) := by
  refine ⟨card_le_card (fun a h => mem_filter.mpr
    ⟨(mem_filter.mp h).1, hS (mem_filter.mp h).2.1, hT (mem_filter.mp h).2.2⟩),?_⟩
  let R := (units q).filter fun a => inverseNumerator q a ∈ B \ T
  have hR : R.card ≤ (B \ T).card := card_le_card_of_injOn (inverseNumerator q)
    (fun _ h => (mem_filter.mp h).2)
    (fun _ h₁ _ h₂ h => inverse_injective (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 h)
  have hsub : pairSet q A B ⊆ pairSet q S T ∪ (A \ S) ∪ R := by
    intro a ha
    obtain ⟨hu,hA,hB⟩ := mem_filter.mp ha
    by_cases hs : a ∈ S
    · by_cases ht : inverseNumerator q a ∈ T
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hu,hs,ht⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hu,mem_sdiff.mpr ⟨hB,ht⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hA,hs⟩))
  have hh := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) hR))
  simpa only [card_sdiff_of_subset hS,card_sdiff_of_subset hT] using hh

/-- The actual joint CDF. If Euclid terminated early, the maximum uses all
available digits on that side. The maximum of the empty list is zero. -/
def jointCDF (q m : ℕ) (x y : ℝ) : ℝ :=
  PricingMedian.sampleMass (units q) fun a =>
    (digitMax ((digits a q).take m) : ℝ) ≤ x ∧
    (digitMax ((digits (inverseNumerator q a) q).take m) : ℝ) ≤ y

private theorem cdf_as_pair (q m : ℕ) [NeZero q] (x y : ℝ) :
    jointCDF q m x y = ((pairSet q (observed q m x) (observed q m y)).card : ℝ)/(units q).card := by
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ)/(units q).card)
  ext a
  simp only [pairSet,observed,mem_filter]
  exact ⟨fun h => ⟨h.1,⟨h.1,h.2.1⟩,inverse_mem h.1,h.2.2⟩,fun h => ⟨h.1,h.2.1.2,h.2.2.2⟩⟩

private def cdf (q m : ℕ) (z : ℝ) : ℝ := ((observed q m z).card : ℝ)/(units q).card

private theorem comparison {q Q m : ℕ} [NeZero q] (hQ : 1 ≤ Q) {x y : ℝ}
    (U V : Finset (List ℕ)) (hU : U ⊆ admissibleWords Q) (hV : V ⊆ admissibleWords Q)
    (h₁ : U.biUnion (wordSample q) ⊆ observed q m x) (h₂ : V.biUnion (wordSample q) ⊆ observed q m y) :
    let p := probability q Q (descendants Q U) (descendants Q V)
    p ≤ jointCDF q m x y ∧ jointCDF q m x y ≤
      p + (cdf q m x-wordFamilyMass q U) + (cdf q m y-wordFamilyMass q V) := by
  let A := observed q m x
  let B := observed q m y
  let S := U.biUnion (wordSample q)
  let T := V.biUnion (wordSample q)
  let Z := ((units q).card : ℝ)
  have hZ : 0 ≤ Z := Nat.cast_nonneg _
  have hP : probability q Q (descendants Q U) (descendants Q V) =
      ((pairSet q S T).card : ℝ)/Z := by
    unfold probability SevenStoppedCorrelation.pairedNumerators
    rw [descendants_sample hQ U hU, descendants_sample hQ V hV, ← units_card_eq_totient]
    rfl
  have hj : jointCDF q m x y = ((pairSet q A B).card : ℝ)/Z := cdf_as_pair q m x y
  obtain ⟨hlo,hhi⟩ := pair_card_bounds (q := q) h₁ h₂
  have hh : ((pairSet q A B).card : ℝ) ≤ (pairSet q S T).card +
      ((A.card : ℝ)-S.card) + ((B.card : ℝ)-T.card) := by
    have hn : (pairSet q A B).card ≤ (pairSet q S T).card + (A.card-S.card) + (B.card-T.card) := hhi
    have hcast := (Nat.cast_le (α := ℝ)).mpr hn
    simpa only [Nat.cast_add, Nat.cast_sub (show S.card ≤ A.card from card_le_card h₁),
      Nat.cast_sub (show T.card ≤ B.card from card_le_card h₂)] using hcast
  dsimp only
  rw [hP,hj]
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hlo) hZ,?_⟩
  change _ ≤ (pairSet q S T).card/Z + ((A.card : ℝ)/Z-S.card/Z) + ((B.card : ℝ)/Z-T.card/Z)
  simpa only [add_div,sub_div] using div_le_div_of_nonneg_right hh hZ

/-- Joint CDF of the actual initial Euclidean maxima over uniform reduced
numerators a and their negative modular inverses modulo 7^n. -/
theorem joint_prefix_maximum_cdf (c x y : ℝ) (hc : 0 < c) (hc' : c < 1/(4*Real.log 3))
    (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ => let q : ℕ := 7^n
      jointCDF q ⌊c*Real.log (q : ℝ)⌋₊ (x*Real.log (q : ℝ)) (y*Real.log (q : ℝ)))
      atTop (𝓝 (Real.exp (-c/(x*Real.log 2)) * Real.exp (-c/(y*Real.log 2)))) := by
  have hcsmall : 4*c*Real.log 3 < 1 := by
    have h := (lt_div_iff₀ (show 0 < 4*Real.log 3 by positivity)).mp hc'
    nlinarith only [h]
  let q := fun n : ℕ => (7 : ℕ)^n
  let α := radius c
  let Q := fun n => bound α (q n)
  let m := fun n => window c (q n)
  let Y := fun z n => z*Real.log (q n : ℝ)
  let U := fun z n => family c z (q n) (Q n)
  let S := fun z n => descendants (Q n) (U z n)
  let P := fun n => probability (q n) (Q n) (S x n) (S y n)
  let J := fun n => jointCDF (q n) (m n) (Y x n) (Y y n)
  let L := limit c x * limit c y
  have hq : Tendsto q atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (7 : ℕ))
  have hqp (n : ℕ) : 1 ≤ q n := one_le_pow₀ (by decide)
  have hα : 0 ≤ α := (prefix_scale c x hc hcsmall hx).1
  have hhalf : α < 1/2 := (prefix_scale c x hc hcsmall hx).2.1
  have hQeq (n : ℕ) : SevenStoppedCorrelation.cutoff α n = Q n := by
    simp [SevenStoppedCorrelation.cutoff,Q,bound,q]
  have hS (z : ℝ) (n : ℕ) : S z n ⊆ admissibleWords (SevenStoppedCorrelation.cutoff α n) := by
    rw [hQeq]
    exact filter_subset ..
  have hsep := SevenStoppedCorrelation.probability_sub_product_tendsto α hα hhalf (S x) (S y)
    (Eventually.of_forall (hS x)) (Eventually.of_forall (hS y))
  simp only [hQeq] at hsep
  have hkeep (z : ℝ) (hz : 0 < z) :
      Tendsto (fun n => wordFamilyMass (q n) (U z n)) atTop (𝓝 (limit c z)) ∧
      Tendsto (fun n => mass (Q n) (S z n)) atTop (𝓝 (limit c z)) :=
    ⟨(kept_marginals c z hc hcsmall hz).1.comp hq, (kept_marginals c z hc hcsmall hz).2.comp hq⟩
  have hxk := hkeep x hx
  have hyk := hkeep y hy
  have hP : Tendsto P atTop (𝓝 L) := by
    simpa only [sub_add_cancel,zero_add] using hsep.add (hxk.2.mul hyk.2)
  have hA (z : ℝ) (hz : 0 < z) : Tendsto (fun n => cdf (q n) (m n) (Y z n)) atTop (𝓝 (limit c z)) :=
    (FixedDenominator.prefix_maximum_cdf c z hc hcsmall hz).comp hq
  have hbounds (n : ℕ) :
      P n ≤ J n ∧ J n ≤ P n +
      (cdf (q n) (m n) (Y x n)-wordFamilyMass (q n) (U x n)) +
      (cdf (q n) (m n) (Y y n)-wordFamilyMass (q n) (U y n)) := by
    have hn : 0 ≤ Real.log (q n : ℝ) := Real.log_nonneg (by exact_mod_cast hqp n)
    exact comparison (bound_pos hα (hqp n)) (U x n) (U y n)
      (family_sub ..) (family_sub ..)
      (kept_sub_observed (q n) (m n) (mul_nonneg hx.le hn) (Q n))
      (kept_sub_observed (q n) (m n) (mul_nonneg hy.le hn) (Q n))
  have hup := (hP.add ((hA x hx).sub hxk.1)).add ((hA y hy).sub hyk.1)
  have hJ : Tendsto J atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP (by simpa only [sub_self,add_zero] using hup)
      (fun n => (hbounds n).1) (fun n => (hbounds n).2)
  convert hJ using 1
  simp only [L,limit,div_mul_eq_div_div,neg_div]

end
end Dedekind.SevenPrefixPair
