import Dedekind.SevenFoldedCorrelation
import Dedekind.SevenStoppedMoments

/-! # Mixed factorial moments of the two stopped ends of the same Euclidean word -/

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace Dedekind.SevenOppositeMoments
open StoppedCounts
open SevenFoldedCorrelation (stoppedIn endsProbability halfMass)
open SevenStoppedCorrelation (cutoff mass)
open SevenStoppedMoments (continuous)

noncomputable section

def IsLongest (Q : ℕ) (d w : List ℕ) :=
  w ∈ admissibleWords Q ∧ w <+: d ∧ ∀ v ∈ admissibleWords Q, v <+: d → v <+: w

private theorem exists_longest {Q : ℕ} (hQ : 1 ≤ Q) (d : List ℕ) : ∃ w, IsLongest Q d w := by
  let P := (admissibleWords Q).filter fun w => w <+: d
  have hn : P.Nonempty := ⟨[],mem_filter.mpr ⟨mem_admissibleWords.mpr
    ⟨by simp,by simpa [Continuant.K,Continuant.word] using hQ⟩,List.nil_prefix⟩⟩
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image P List.length hn
  obtain ⟨ha,hp⟩ := mem_filter.mp hw
  refine ⟨w,ha,hp,?_⟩
  intro v hv hpre
  rcases List.prefix_or_prefix_of_prefix hpre hp with h | h
  · exact h
  · have hl := hmax v (mem_filter.mpr ⟨hv,hpre⟩)
    exact (h.eq_of_length (le_antisymm h.length_le hl)) ▸ List.prefix_refl _

/-- The longest prefix of an actual finite list of digits with continuant ≤ Q. -/
def stopped (Q : ℕ) (d : List ℕ) : List ℕ :=
  if h : ∃ w, IsLongest Q d w then h.choose else []

theorem stopped_spec {Q : ℕ} (hQ : 1 ≤ Q) (d : List ℕ) : IsLongest Q d (stopped Q d) := by
  have h := exists_longest hQ d
  simpa only [stopped,dif_pos h] using h.choose_spec

theorem stoppedIn_iff {Q : ℕ} (hQ : 1 ≤ Q) (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q)
    (d : List ℕ) : stoppedIn Q s d ↔ stopped Q d ∈ s := by
  obtain ⟨ha,hp,hmax⟩ := stopped_spec hQ d
  constructor
  · rintro ⟨v,hv,hpre,hn⟩
    obtain ⟨t,ht⟩ := hmax v (hs hv) hpre
    cases t with
    | nil => simpa [← ht] using hv
    | cons b t =>
      have hchild : v++[b] <+: stopped Q d := ⟨t,by simpa using ht⟩
      have hin : v++[b] ∈ admissibleChildren Q v :=
        mem_filter.mpr ⟨mem_admissibleWords_of_prefix hchild ha,b,rfl⟩
      exact (hn _ hin (hchild.trans hp)).elim
  · intro hin
    refine ⟨_,hin,hp,?_⟩
    intro v hv hpre
    have h := (hmax v (mem_filter.mp hv).1 hpre).length_le
    have hl := admissibleChildren_length Q (stopped Q d) v hv
    omega

/-- On a rational input, stopping the digit list reproduces the original
denominator-stopped sample word. -/
theorem stopped_digits_eq {q Q a : ℕ} (hQ : 1 ≤ Q) (ha : a ∈ units q) :
    stopped Q (digits a q) = wordAt q Q a := by
  let w := wordAt q Q a
  obtain ⟨had,hs⟩ := wordAt_spec hQ ha
  have hu : ({w} : Finset (List ℕ)) ⊆ admissibleWords Q := singleton_subset_iff.mpr had
  have h : stoppedIn Q {w} (digits a q) := by
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hs
    refine ⟨w,mem_singleton_self _,(mem_filter.mp hw).2,?_⟩
    intro v hv hp
    exact hn (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨ha,hp⟩⟩)
  exact mem_singleton.mp ((stoppedIn_iff hQ {w} hu _).mp h)

/-- Both counts are evaluated on one actual reduced numerator. Digits are read
from the front and from the back of the same list, without canonicalizing it. -/
def rational (q Q B C k l : ℕ) : ℝ :=
  average q fun a =>
    weight k (digitCount (stopped Q (digits a q)) B) *
    weight l (digitCount (stopped Q (digits a q).reverse) C)

/-- The right marginal is normalized Lebesgue measure on the lower half. -/
def lowerContinuous (Q C l : ℕ) : ℝ :=
  ∑ w ∈ admissibleWords Q, weight l (digitCount w C) *
    (2*volume.real (realStoppedCell Q w ∩ Set.Iic (1/2 : ℝ)))

private theorem histogram {ι : Type*} [Fintype ι] (F G : ι → ℕ) (U : ℕ) (f g : ℕ → ℝ) (D : ℝ)
    (hf : ∀ a, F a ≤ U) (hg : ∀ a, G a ≤ U) :
    (∑ a, f (F a)*g (G a))/D = ∑ i ∈ range (U+1), ∑ j ∈ range (U+1),
      (f i*g j)*((((univ : Finset ι).filter fun a => F a=i ∧ G a=j).card : ℝ)/D) := by
  let I := range (U+1)
  have hc (i j) : (((univ : Finset ι).filter fun a => F a=i ∧ G a=j).card : ℝ) =
      ∑ a : ι, if F a=i ∧ G a=j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  let X := fun i j (a : ι) => f i * g j * (if F a=i ∧ G a=j then (1 : ℝ) else 0)
  have hpoint (a : ι) : (∑ i ∈ I, ∑ j ∈ I, X i j a) = f (F a)*g (G a) := by
    rw [Finset.sum_eq_single (F a)]
    · rw [Finset.sum_eq_single (G a)]
      · simp [X]
      · intro j _ hj
        simp [X, Ne.symm hj]
      · exact fun h => (h (mem_range.mpr (Nat.lt_succ_iff.mpr (hg a)))).elim
    · intro i _ hi
      exact sum_eq_zero fun j _ => by simp [X,Ne.symm hi]
    · exact fun h => (h (mem_range.mpr (Nat.lt_succ_iff.mpr (hf a)))).elim
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  apply congrArg (fun r : ℝ => r/D)
  simp_rw [hc,Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i ∈ I, ∑ j ∈ I, X i j a := Finset.sum_congr rfl fun a _ => (hpoint a).symm
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ a, X i j a := by
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem sum_stopped_pair (q Q B C U : ℕ) (f g : ℕ → ℝ) [NeZero q] (hQ : 1 ≤ Q)
    (hB : ∀ w ∈ admissibleWords Q, digitCount w B ≤ U)
    (hC : ∀ w ∈ admissibleWords Q, digitCount w C ≤ U) :
    average q (fun a => f (digitCount (stopped Q (digits a q)) B)*g (digitCount (stopped Q (digits a q).reverse) C)) =
      ∑ i ∈ range (U+1), ∑ j ∈ range (U+1), (f i*g j)*endsProbability q Q (level Q B i) (level Q C j) := by
  let F := fun a : ℕ => digitCount (stopped Q (digits a q)) B
  let G := fun a : ℕ => digitCount (stopped Q (digits a q).reverse) C
  have hprob (i j : ℕ) : endsProbability q Q (level Q B i) (level Q C j) =
      (((univ : Finset (ZMod q)ˣ).filter fun u => F u.val.val=i ∧ G u.val.val=j).card : ℝ)/q.totient := by
    unfold endsProbability
    congr 3
    apply filter_congr
    intro u _
    rw [stoppedIn_iff hQ _ (level_sub ..), stoppedIn_iff hQ _ (level_sub ..)]
    simp only [level,mem_filter,(stopped_spec hQ _).1,true_and]
    rfl
  simp_rw [hprob]
  have hsum : (∑ u : (ZMod q)ˣ, f (F u.val.val)*g (G u.val.val)) =
      ∑ a ∈ units q, f (F a)*g (G a) :=
    ((reducedUnitEquiv q).symm.sum_comp (fun a => f (F a.val)*g (G a.val))).trans
      (Finset.sum_coe_sort (units q) (fun a => f (F a)*g (G a)))
  unfold average
  rw [units_card_eq_totient, ← hsum]
  exact histogram (fun u : (ZMod q)ˣ => F u.val.val) (fun u => G u.val.val) U f g _
    (fun u => hB _ (stopped_spec hQ _).1) (fun u => hC _ (stopped_spec hQ _).1)

theorem rational_eq_joint (q Q B C U k l : ℕ) [NeZero q] (hQ : 1 ≤ Q)
    (hB : ∀ w ∈ admissibleWords Q, digitCount w B ≤ U) (hC : ∀ w ∈ admissibleWords Q, digitCount w C ≤ U) :
    rational q Q B C k l = joint U k l (fun i j => endsProbability q Q (level Q B i) (level Q C j)) :=
  sum_stopped_pair q Q B C U (weight k) (weight l) hQ hB hC

theorem half_sum {Q : ℕ} (s : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) :
    2*halfMass Q s = ∑ w ∈ s, 2*volume.real (realStoppedCell Q w ∩ Set.Iic (1/2 : ℝ)) := by
  have he : (⋃ w ∈ s, realStoppedCell Q w) ∩ Set.Iic (1/2 : ℝ) =
      ⋃ w ∈ s, (realStoppedCell Q w ∩ Set.Iic (1/2 : ℝ)) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_iUnion]
    aesop
  have hdis : (s : Set (List ℕ)).PairwiseDisjoint
      (fun w => realStoppedCell Q w ∩ Set.Iic (1/2 : ℝ)) := by
    intro w hw v hv hne
    exact (realStoppedCells_disjoint s hs hw hv hne).mono Set.inter_subset_left Set.inter_subset_left
  have hm (w : List ℕ) : MeasurableSet (realStoppedCell Q w ∩ Set.Iic (1/2 : ℝ)) :=
    (measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc))).inter measurableSet_Iic
  have hfinite (w : List ℕ) : volume (realStoppedCell Q w ∩ Set.Iic (1/2 : ℝ)) ≠ ⊤ := by
    apply measure_ne_top_of_subset (Set.inter_subset_left.trans (Set.diff_subset (s := realWordCell w)))
    simp [realWordCell,Real.volume_Ioc]
  rw [SevenFoldedCorrelation.halfMass_eq_volume s hs,he,
    measureReal_biUnion_finset hdis (fun w _ => hm w) (fun w _ => hfinite w),Finset.mul_sum]

theorem sum_by_count (Q B U : ℕ) (f : ℕ → ℝ) (m : List ℕ → ℝ)
    (h : ∀ w ∈ admissibleWords Q, digitCount w B ≤ U) :
    (∑ w ∈ admissibleWords Q, f (digitCount w B)*m w) =
      ∑ i ∈ range (U+1), f i*(∑ w ∈ level Q B i, m w) := by
  unfold level
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w hw
  have hm : digitCount w B<U+1 := Nat.lt_succ_iff.mpr (h w hw)
  simp [mul_ite,hm,mem_range]

theorem cutoff_bounds {α : ℝ} (hα : 0≤α) (ha : α<1/2) (n : ℕ) :
    1 ≤ cutoff α n ∧ cutoff α n ≤ 7^n := by
  have hq : 1≤(7:ℝ)^n := one_le_pow₀ (by norm_num)
  have hlo := Real.one_le_rpow hq hα
  have hhi := Real.rpow_le_rpow_of_exponent_le hq (show α≤1 by linarith)
  rw [Real.rpow_one] at hhi
  refine ⟨Nat.le_floor (by simpa using hlo),?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hq) α)).trans hhi

/-- The same power saving works for every choice of thresholds and orders;
the explicit polynomial records the cost of counting by levels. -/
theorem eventual_mixed_factorial_bound (α : ℝ) (hα : 0 ≤ α) (ha : α < 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ B C k l : ℕ, 2 ≤ B → 2 ≤ C →
      |rational (7^n) (cutoff α n) B C k l -
        continuous (cutoff α n) B k * lowerContinuous (cutoff α n) C l| ≤
      ((3*n : ℝ)+1)^(k+l+2) * (352*((7 : ℝ)^n)^(-η)) := by
  obtain ⟨η,hη,hh⟩ := SevenFoldedCorrelation.eventual_ends_error α hα ha
  refine ⟨η,hη,?_⟩
  filter_upwards [hh] with n hn
  intro B C k l hB hC
  let Q := cutoff α n
  obtain ⟨hQ,hQ'⟩ := cutoff_bounds hα ha n
  have hb (w : List ℕ) (hw : w ∈ admissibleWords Q) : digitCount w B ≤ 3*n := count_le_three_n hQ' hB hw
  have hc (w : List ℕ) (hw : w ∈ admissibleWords Q) : digitCount w C ≤ 3*n := count_le_three_n hQ' hC hw
  have hleft : continuous Q B k = side (3*n) k (fun i => mass Q (level Q B i)) :=
    sum_by_count Q B _ (weight k) (stoppedWordLength Q) hb
  have hright : lowerContinuous Q C l = side (3*n) l (fun j => 2*halfMass Q (level Q C j)) := by
    unfold lowerContinuous
    simp_rw [half_sum _ (level_sub ..)]
    exact sum_by_count Q C _ (weight l) _ hc
  change |rational (7^n) Q B C k l - continuous Q B k * lowerContinuous Q C l| ≤ _
  rw [rational_eq_joint _ _ _ _ (3*n) _ _ hQ hb hc,hleft,hright]
  have hprob (i j : ℕ) : |endsProbability (7^n) Q (level Q B i) (level Q C j) -
      mass Q (level Q B i)*(2*halfMass Q (level Q C j))| ≤ 352*((7:ℝ)^n)^(-η) := by
    rw [SevenStoppedCorrelation.mass_eq_volume _ (level_sub ..),
      SevenFoldedCorrelation.halfMass_eq_volume _ (level_sub ..)]
    exact hn _ _ (level_sub ..) (level_sub ..)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    joint_error (3*n) k l (fun i j => endsProbability (7^n) Q (level Q B i) (level Q C j))
      (fun i => mass Q (level Q B i)) (fun j => 2*halfMass Q (level Q C j))
      (fun i _ j _ => hprob i j)

/-- Transfer of all fixed mixed falling-factorial moments of actual opposite
ends. The thresholds can vary with n and can differ at the two ends. -/
theorem mixed_factorial_transfer {α : ℝ} (hα : 0 ≤ α) (ha : α < 1/2)
    (B C : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 2 ≤ B n) (hC : ∀ᶠ n in atTop, 2 ≤ C n)
    (k l : ℕ) :
    Tendsto (fun n : ℕ => rational (7^n) (cutoff α n) (B n) (C n) k l -
      continuous (cutoff α n) (B n) k * lowerContinuous (cutoff α n) (C n) l) atTop (𝓝 0) := by
  obtain ⟨η,hη,hh⟩ := eventual_mixed_factorial_bound α hα ha
  have hlim := (polynomial_times_power (k+l+2) hη).const_mul 2
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hh,hB,hC] with n hn hb hc
  rw [Real.norm_eq_abs]
  exact (hn _ _ k l hb hc).trans_eq (by ring)

/-- Order (1,1), displayed as the pointwise product of the two ordinary
large-digit counts, averaged over the genuine reduced numerator sample. -/
theorem product_counts_transfer {α : ℝ} (hα : 0 ≤ α) (ha : α < 1/2)
    (B C : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 2 ≤ B n) (hC : ∀ᶠ n in atTop, 2 ≤ C n) :
    Tendsto (fun n : ℕ => let q : ℕ := 7^n
      let Q := cutoff α n
      average q (fun a => (digitCount (stopped Q (digits a q)) (B n) : ℝ) *
        (digitCount (stopped Q (digits a q).reverse) (C n) : ℝ)) -
      continuous Q (B n) 1 * lowerContinuous Q (C n) 1) atTop (𝓝 0) := by
  simpa only [rational,weight,Nat.descFactorial_one] using mixed_factorial_transfer hα ha B C hB hC 1 1

end
end Dedekind.SevenOppositeMoments
