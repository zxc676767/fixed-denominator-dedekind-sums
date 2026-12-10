import Dedekind.ReducedGridWords
import Dedekind.ReducedGridWordCount

/-! # Uniform transfer for varying finite families of rational continued-fraction words -/

open Filter Finset
open scoped BigOperators Topology

namespace Dedekind
open Continuant

noncomputable def wordLengthMass (w : List ℕ) : ℝ := (wordEndpoints w).2-(wordEndpoints w).1

private noncomputable def gridPoint (q : ℕ) (x : ℝ) : Finset ℕ :=
  (units q).filter fun a => (a : ℝ)/q = x

private theorem gridPoint_card_le_one {q : ℕ} (hq : 0 < q) (x : ℝ) :
    (gridPoint q x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have he := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have he' := (div_left_inj' (Nat.cast_ne_zero.mpr hq.ne' : (q : ℝ) ≠ 0)).mp he
  exact_mod_cast he'

theorem wordSample_card_error {q : ℕ} (hq : 2 ≤ q) (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    |((wordSample q w).card : ℝ)-(q.totient : ℝ)*wordLengthMass w| ≤
      1+2*(2 : ℝ)^q.primeFactors.card := by
  let l := (wordEndpoints w).1
  let r := (wordEndpoints w).2
  let S := wordSample q w
  let G := gridInterval q l r
  have hqp : 0 < q := by omega
  have h₁ : S ⊆ G ∪ gridPoint q l := by
    intro a ha
    obtain ⟨hau, hp⟩ := Finset.mem_filter.mp ha
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp hau).1).le
    obtain ⟨hl, hr⟩ := (word_prefix_sandwich w hw hqp ha').2 hp
    rcases hl.eq_or_lt with he | he
    · exact mem_union_right _ (mem_filter.mpr ⟨hau, he.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hau, he, hr⟩)
  have h₂ : G ⊆ S ∪ gridPoint q r := by
    intro a ha
    obtain ⟨hau, hl, hr⟩ := Finset.mem_filter.mp ha
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp hau).1).le
    rcases hr.eq_or_lt with he | he
    · exact mem_union_right _ (mem_filter.mpr ⟨hau, he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hau, (word_prefix_sandwich w hw hqp ha').1 ⟨hl, he⟩⟩)
  have H₁ := (card_le_card h₁).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (gridPoint_card_le_one hqp l) _))
  have H₂ := (card_le_card h₂).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (gridPoint_card_le_one hqp r) _))
  have hre₁ : (S.card : ℝ) ≤ G.card+1 := by exact_mod_cast H₁
  have hre₂ : (G.card : ℝ) ≤ S.card+1 := by exact_mod_cast H₂
  have hb : |(S.card : ℝ)-G.card| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hl, hlr, hr⟩ := wordEndpoints_bounds w hw
  change |(S.card : ℝ)-(q.totient : ℝ)*(r-l)| ≤ _
  exact (abs_sub_le (S.card : ℝ) G.card _).trans
    (add_le_add hb (gridInterval_discrepancy hq hl hlr.le hr))

/-- Uniform in the word, with both rational endpoints included in the estimate. -/
theorem wordSample_mass_error {q : ℕ} (hq : 2 ≤ q) (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    |((wordSample q w).card : ℝ)/(units q).card-wordLengthMass w| ≤
      3*(4 : ℝ)^q.primeFactors.card/q := by
  have hp : 0 < q := by omega
  have ht : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have hpow : 1 ≤ (2 : ℝ)^q.primeFactors.card := one_le_pow₀ (by norm_num)
  rw [units_card_eq_totient, div_sub' ht.ne', abs_div, abs_of_pos ht]
  calc
    _ ≤ (1+2*(2 : ℝ)^q.primeFactors.card)/q.totient :=
      div_le_div_of_nonneg_right (wordSample_card_error hq w hw) ht.le
    _ ≤ (3*(2 : ℝ)^q.primeFactors.card)/q.totient := by gcongr; linarith
    _ = 3*((2 : ℝ)^q.primeFactors.card/q.totient) := by ring
    _ ≤ 3*((4 : ℝ)^q.primeFactors.card/q) :=
      mul_le_mul_of_nonneg_left (pow_primeFactors_div_totient_le hp) (by norm_num)
    _ = _ := by ring

noncomputable def wordFamilyMass (q : ℕ) (s : Finset (List ℕ)) : ℝ :=
  ((s.biUnion (wordSample q)).card : ℝ)/(units q).card

theorem fixedLength_wordSamples_disjoint {n : ℕ} (q : ℕ) (s : Finset (List ℕ))
    (hn : ∀ w ∈ s, w.length=n) :
    (s : Set (List ℕ)).PairwiseDisjoint (wordSample q) := by
  intro w hw v hv hne
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨t', ht'⟩ := (Finset.mem_filter.mp hb).2
  have h₁ : (digits a q).take n = w := by rw [← ht, ← hn w hw]; simp
  have h₂ : (digits a q).take n = v := by rw [← ht', ← hn v hv]; simp
  exact hne (h₁.symm.trans h₂)

/-- For any equal-length family, even when the length varies with q, the
actual frequency differs from the sum of the cylinder lengths by at most 3J·4^ω(q)/q. -/
theorem fixedLength_wordFamily_error {q n : ℕ} (hq : 2 ≤ q) (s : Finset (List ℕ))
    (hn : ∀ w ∈ s, w.length=n) (hw : ∀ w ∈ s, ∀ b ∈ w, 0 < b) :
    |wordFamilyMass q s - ∑ w ∈ s, wordLengthMass w| ≤
      (s.card : ℝ)*(3*(4 : ℝ)^q.primeFactors.card/q) := by
  rw [wordFamilyMass, Finset.card_biUnion (fixedLength_wordSamples_disjoint q s hn),
    Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _w ∈ s, 3*(4 : ℝ)^q.primeFactors.card/q :=
      Finset.sum_le_sum fun w h => wordSample_mass_error hq w (hw w h)
    _ = _ := by simp

theorem fixedLength_bounded_wordFamily_error {q n Q : ℕ} (hq : 2 ≤ q)
    (s : Finset (List ℕ)) (hn : ∀ w ∈ s, w.length=n)
    (hw : ∀ w ∈ s, (∀ b ∈ w, 0 < b) ∧ K w ≤ Q) :
    |wordFamilyMass q s - ∑ w ∈ s, wordLengthMass w| ≤
      ((3*Q+1 : ℕ) : ℝ)^2*(3*(4 : ℝ)^q.primeFactors.card/q) := by
  apply (fixedLength_wordFamily_error hq s hn (fun w h => (hw w h).1)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (show s ⊆ admissibleWords Q from
    fun w h => mem_admissibleWords.mpr (hw w h))).trans (admissibleWords_card_le Q)

theorem wordCatalogue_error_tendsto {α : ℝ} (hα : 0 ≤ α) (hhalf : α < 1/2) :
    Tendsto (fun q : ℕ => ((3*⌊(q : ℝ)^α⌋₊+1 : ℕ) : ℝ)^2 *
      (3*(4 : ℝ)^q.primeFactors.card/q)) atTop (𝓝 0) := by
  let δ := (1-2*α)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A, hA, hAq⟩ := four_pow_primeFactors_subpower hδ
  have hdec : Tendsto (fun q : ℕ => (q : ℝ)^(-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hcap := hdec.const_mul (48*A)
  rw [mul_zero] at hcap
  apply squeeze_zero_norm' _ hcap
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hqp : 0 < q := by omega
  have hp := Nat.cast_pos (α := ℝ).mpr hqp
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hr := Real.one_le_rpow hq1 hα
  have hle : (((3*⌊(q : ℝ)^α⌋₊+1 : ℕ) : ℝ)) ≤ 4*(q : ℝ)^α := by
    push_cast
    linarith [Nat.floor_le (show 0 ≤ (q : ℝ)^α by positivity)]
  have he : (q : ℝ)^α*(q : ℝ)^α*(q : ℝ)^δ/q = (q : ℝ)^(-δ) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp,
      show -δ=(α+α+δ)-1 by dsimp [δ]; ring, Real.rpow_sub hp, Real.rpow_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (4*(q : ℝ)^α)^2 * (3*(A*(q : ℝ)^δ)/q) := by
      gcongr
      exact hAq q hqp
    _ = (48*A)*((q : ℝ)^α*(q : ℝ)^α*(q : ℝ)^δ/q) := by ring
    _ = _ := by rw [he]

/-- Both the common word length and the event may change at every modulus.
Every power cutoff strictly below the square-root scale gives vanishing transfer error. -/
theorem fixedLength_power_wordFamily_tendsto {α : ℝ} (hα : 0 ≤ α) (hhalf : α < 1/2)
    (s : ℕ → Finset (List ℕ)) (n : ℕ → ℕ)
    (hn : ∀ᶠ q in atTop, ∀ w ∈ s q, w.length=n q)
    (hw : ∀ᶠ q in atTop, ∀ w ∈ s q, (∀ b ∈ w, 0 < b) ∧ K w ≤ ⌊(q : ℝ)^α⌋₊) :
    Tendsto (fun q : ℕ => wordFamilyMass q (s q) - ∑ w ∈ s q, wordLengthMass w)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (wordCatalogue_error_tendsto hα hhalf)
  filter_upwards [hn, hw, eventually_ge_atTop 2] with q hqn hqw hq
  rw [Real.norm_eq_abs]
  exact fixedLength_bounded_wordFamily_error hq (s q) hqn hqw

end Dedekind
