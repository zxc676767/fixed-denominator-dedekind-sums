import Dedekind.SevenStoppedCorrelation
import Dedekind.ReversedUnitWord
import Dedekind.StoppedCounts

/-! # The two ends of the same Euclidean word at seven-power denominators -/

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace Dedekind.SevenFoldedCorrelation

open SevenStoppedCorrelation (hit step mass cutoff)
open PrimePowerCorrelation (mean sample integral)
open AffineWalkVariation (variation gridMask)

noncomputable section

/-- Lebesgue length of the right-hand stopping event restricted to the lower half. -/
def halfMass (Q : ℕ) (t : Finset (List ℕ)) : ℝ :=
  integral (admissibleWords Q) (StoppedStep.coeff Q t)
    (fun w => min (StoppedStep.left w) (1/2)) (fun w => min (StoppedStep.right w) (1/2))

private def box (l r x : ℝ) : ℝ := if l ≤ x ∧ x < r then 1 else 0

private theorem box_eq (l r : ℝ) :
    box l r = (Set.Ico l r).indicator (fun _ : ℝ => (1 : ℝ)) := by
  funext x
  simp [box, Set.indicator, Set.mem_Ico]

private theorem box_integrable (l r : ℝ) : Integrable (box l r) := by
  rw [box_eq]
  exact (integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const (by simp [Real.volume_Ico]))

private theorem box_integral {l r : ℝ} (hlr : l ≤ r) : (∫ x, box l r x) = r-l := by
  rw [box_eq, integral_indicator_const (μ := volume) 1 measurableSet_Ico, smul_eq_mul,
    mul_one, Real.volume_real_Ico_of_le hlr]

private theorem clip_box (l r x : ℝ) :
    box (min l (1/2)) (min r (1/2)) x = if x < 1/2 then box l r x else 0 := by
  by_cases hx : x < 1/2
  · simp only [box, min_le_iff, lt_min_iff, hx, not_le.mpr hx, or_false, and_true, if_true]
  · simp only [box, lt_min_iff, hx, and_false, if_false]

private def lowerValue (Q : ℕ) (t : Finset (List ℕ)) (x : ℝ) : ℝ :=
  if x < 1/2 then StoppedStep.value Q t x else 0

private theorem lowerValue_eq (Q : ℕ) (t : Finset (List ℕ)) (x : ℝ) :
    lowerValue Q t x = ∑ w ∈ admissibleWords Q, StoppedStep.coeff Q t w *
      box (min (StoppedStep.left w) (1/2)) (min (StoppedStep.right w) (1/2)) x := by
  by_cases hx : x < 1/2
  · simp only [lowerValue, clip_box, hx, if_true]
    rfl
  · simp only [lowerValue, clip_box, hx, if_false, mul_zero, sum_const_zero]

/-- The clipped length is the integral of the genuine zero-one real step on the lower half. -/
theorem halfMass_eq_integral (Q : ℕ) (t : Finset (List ℕ)) :
    halfMass Q t = ∫ x : ℝ, if x < 1/2 then StoppedStep.value Q t x else 0 := by
  change _ = ∫ x, lowerValue Q t x
  simp_rw [lowerValue_eq]
  rw [integral_finset_sum _ (fun w _ => (box_integrable _ _).const_mul _)]
  unfold halfMass PrimePowerCorrelation.integral
  apply Finset.sum_congr rfl
  intro w hw
  rw [integral_const_mul, box_integral (min_le_min_right _ (StoppedStep.endpoints_bounds hw).2.1)]

/-- The same number is the Lebesgue measure of the genuine real stopped cells in the lower half. -/
theorem halfMass_eq_volume {Q : ℕ} (t : Finset (List ℕ)) (ht : t ⊆ admissibleWords Q) :
    halfMass Q t = volume.real ((⋃ w ∈ t, realStoppedCell Q w) ∩ Set.Iic (1/2 : ℝ)) := by
  let μ := (volume : Measure ℝ).restrict (Set.Iic (1/2))
  have hfinite (w : List ℕ) : μ (realWordCell w) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (Measure.restrict_le_self (realWordCell w))
    simp [realWordCell,Real.volume_Ioc]
  have cell (w : List ℕ) (hw : w ∈ admissibleWords Q) :
      μ.real (realWordCell w) = min (StoppedStep.right w) (1/2)-min (StoppedStep.left w) (1/2) := by
    change (volume.restrict _).real _ = _
    rw [measureReal_restrict_apply' measurableSet_Iic]
    have he : realWordCell w ∩ Set.Iic (1/2 : ℝ) =
        Set.Ioc (min (StoppedStep.left w) (1/2)) (min (StoppedStep.right w) (1/2)) := by
      ext x
      constructor
      · rintro ⟨⟨hl,hr⟩,hh⟩
        exact ⟨(min_le_left ..).trans_lt hl,le_min hr hh⟩
      · rintro ⟨hl,hr⟩
        have hh := hr.trans (min_le_right ..)
        exact ⟨⟨(min_lt_iff.mp hl).resolve_right (not_lt.mpr hh),hr.trans (min_le_left ..)⟩,hh⟩
    rw [he,Real.volume_real_Ioc_of_le (min_le_min_right _ (StoppedStep.endpoints_bounds hw).2.1)]
  have stopped (w : List ℕ) : μ.real (realStoppedCell Q w) =
      μ.real (realWordCell w) - ∑ v ∈ admissibleChildren Q w, μ.real (realWordCell v) := by
    let ch := admissibleChildren Q w
    have hv (v : List ℕ) (h : v∈ch) : ∀ b∈v, 0<b :=
      (mem_admissibleWords.mp (Finset.mem_filter.mp h).1).1
    have hsub : (⋃ v ∈ ch, realWordCell v) ⊆ realWordCell w := by
      intro x hx
      obtain ⟨v,h⟩ := Set.mem_iUnion.mp hx
      obtain ⟨h,hx⟩ := Set.mem_iUnion.mp h
      obtain ⟨b,hb⟩ := (Finset.mem_filter.mp h).2
      exact realWordCell_subset_of_prefix (hb ▸ List.prefix_append w [b]) (hv v h) hx
    change μ.real (realWordCell w \ ⋃ v ∈ ch, realWordCell v) = _
    rw [measureReal_diff hsub (Finset.measurableSet_biUnion ch fun _ _ => measurableSet_Ioc) (hfinite w),
      measureReal_biUnion_finset (realWordCells_fixed_disjoint ch (admissibleChildren_length Q w) hv)
        (fun _ _ => measurableSet_Ioc) (fun v _ => hfinite v)]
  calc
    _ = ∑ w ∈ admissibleWords Q, StoppedStep.coeff Q t w * μ.real (realWordCell w) := by
      unfold halfMass PrimePowerCorrelation.integral
      exact Finset.sum_congr rfl (fun w hw => by rw [cell w hw])
    _ = _ := StoppedStep.sum_coeff_mul t ht (fun w => μ.real (realWordCell w))
    _ = ∑ w ∈ t, μ.real (realStoppedCell Q w) :=
      Finset.sum_congr rfl (fun w _ => (stopped w).symm)
    _ = μ.real (⋃ w ∈ t, realStoppedCell Q w) :=
      (measureReal_biUnion_finset (realStoppedCells_disjoint t ht)
        (fun _ _ => measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc))
        (fun w _ => measure_ne_top_of_subset (Set.diff_subset (s:=realWordCell w)) (hfinite w))).symm
    _ = _ := measureReal_restrict_apply' measurableSet_Iic

theorem halfMass_bounds {Q : ℕ} (t : Finset (List ℕ)) (ht : t ⊆ admissibleWords Q) :
    halfMass Q t ∈ Set.Icc (0:ℝ) (1/2) := by
  rw [halfMass_eq_volume t ht]
  refine ⟨measureReal_nonneg,?_⟩
  have hsub : ((⋃ w ∈ t, realStoppedCell Q w) ∩ Set.Iic (1/2 : ℝ)) ⊆ Set.Ioc 0 (1/2) := by
    rintro x ⟨hx,hh⟩
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hw,hm⟩ := Set.mem_iUnion.mp hw
    exact ⟨(StoppedStep.endpoints_bounds (ht hw)).1.trans_lt hm.1.1,hh⟩
  simpa using measureReal_mono (μ:=volume) hsub (by simp [Real.volume_Ioc])

private def halfStep (q Q : ℕ) (t : Finset (List ℕ)) (x : ZMod q) : ℝ :=
  lowerValue Q t ((x.val : ℝ)/q)

private theorem halfStep_eq (q Q : ℕ) (t : Finset (List ℕ)) :
    halfStep q Q t = sample q (admissibleWords Q) (StoppedStep.coeff Q t)
      (fun w => min (StoppedStep.left w) (1/2)) (fun w => min (StoppedStep.right w) (1/2)) := by
  funext x
  exact lowerValue_eq Q t _

private def oriented {q : ℕ} (upper : Bool) (x : ZMod q) := if upper then -x else x

private def orientUnit (q : ℕ) (upper : Bool) : (ZMod q)ˣ ≃ (ZMod q)ˣ where
  toFun u := if upper then -u else u
  invFun u := if upper then -u else u
  left_inv u := by cases upper <;> simp
  right_inv u := by cases upper <;> simp

private theorem orientUnit_val {q : ℕ} (upper : Bool) (u : (ZMod q)ˣ) :
    (orientUnit q upper u).val = oriented upper u.val := by cases upper <;> rfl

private theorem oriented_variation {q : ℕ} [NeZero q] (upper : Bool) (f : ZMod q → ℝ) :
    variation (fun x => f (oriented upper x)) = variation f := by
  cases upper with
  | false => rfl
  | true =>
    let e := (Equiv.neg (ZMod q)).trans (Equiv.addRight (-1))
    calc
      _ = ∑ x : ZMod q, |f (e x + 1)-f (e x)| := by
        apply Finset.sum_congr rfl
        intro x _
        change |f (-(x+1))-f (-x)| = |f ((-x + -1)+1)-f (-x + -1)|
        simp [abs_sub_comm, add_comm]
      _ = _ := Equiv.sum_comp e (fun x => |f (x+1)-f x|)

/-- The half-selected stopping event in one of the two orientations of the inverse coordinate. -/
def branchHit (q Q : ℕ) (t : Finset (List ℕ)) (upper : Bool) (y : ZMod q) : ℝ :=
  let b := (oriented upper y).val
  if 2*b < q then hit q Q t b else 0

/-- The two means use exactly the same unit numerator and its negative modular inverse. -/
def branchProbability (q Q : ℕ) [NeZero q] (s t : Finset (List ℕ)) (upper : Bool) : ℝ :=
  mean q (fun x => hit q Q s x.val) (branchHit q Q t upper)

/-- Probability with the right event evaluated at the folded least inverse residue. -/
def foldedProbability (q Q : ℕ) [NeZero q] (s t : Finset (List ℕ)) : ℝ :=
  (∑ u : (ZMod q)ˣ, hit q Q s u.val.val *
    hit q Q t (min (ReversedUnitWord.partner u) (q-ReversedUnitWord.partner u))) / q.totient

private theorem sum_numerators (q : ℕ) [NeZero q] (f : ℕ → ℝ) :
    ∑ u : (ZMod q)ˣ, f u.val.val = ∑ a ∈ units q, f a :=
  ((reducedUnitEquiv q).symm.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ _)

private theorem numerator_error {q Q : ℕ} [NeZero q] (s : Finset (List ℕ))
    (hs : s ⊆ admissibleWords Q) :
    (∑ u : (ZMod q)ˣ, |hit q Q s u.val.val - step q Q s u.val|) ≤
      2*((admissibleWords Q).card : ℝ) := by
  let p := fun a : ℕ => StoppedStep.value Q s ((a : ℝ)/q) ≠ hit q Q s a
  change (∑ u : (ZMod q)ˣ,
    (fun a : ℕ => |hit q Q s a - StoppedStep.value Q s ((a : ℝ)/q)|) u.val.val) ≤ _
  rw [sum_numerators q (fun a => |hit q Q s a-StoppedStep.value Q s ((a : ℝ)/q)|)]
  calc
    _ = ∑ a ∈ units q, if p a then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rcases StoppedStep.value_zero_or_one s hs ((a : ℝ)/q) with h | h <;>
        by_cases ha : a ∈ s.biUnion (stoppedWordSample q Q) <;>
          simp only [p, h, hit, ha, if_true, if_false] <;> norm_num
    _ = (((units q).filter p).card : ℝ) := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := by
      have hn : ((units q).filter p).card ≤ 2*(admissibleWords Q).card :=
        StoppedStep.sample_disagreements_card_le (NeZero.pos q) s hs
      exact_mod_cast hn

private theorem half_lt {q b : ℕ} [NeZero q] : (b : ℝ)/q < 1/2 ↔ 2*b < q := by
  rw [div_lt_div_iff₀ (by exact_mod_cast NeZero.pos q) (by norm_num : (0 : ℝ)<2), one_mul,
    mul_comm]
  exact_mod_cast Iff.rfl

private theorem product_error {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by ring_nf
    _ ≤ |(a-c)*b| + |c*(b-d)| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
        (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem branch_step_error {q Q : ℕ} [NeZero q] (s t : Finset (List ℕ))
    (hs : s ⊆ admissibleWords Q) (ht : t ⊆ admissibleWords Q) (upper : Bool) :
    |branchProbability q Q s t upper -
      mean q (step q Q s) (fun y => halfStep q Q t (oriented upper y))| ≤
        4*((admissibleWords Q).card : ℝ)/q.totient := by
  let E (T : Finset (List ℕ)) (x : ZMod q) := |hit q Q T x.val-step q Q T x|
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hb (y : ZMod q) : |branchHit q Q t upper y| ≤ 1 := by
    simp only [branchHit, hit]
    split_ifs <;> norm_num
  have he (y : ZMod q) :
      |branchHit q Q t upper y-halfStep q Q t (oriented upper y)| ≤ E t (oriented upper y) := by
    simp only [branchHit,halfStep,lowerValue,half_lt]
    split_ifs with h
    · exact le_rfl
    · simpa only [sub_self,abs_zero] using abs_nonneg (hit q Q t (oriented upper y).val -
        step q Q t (oriented upper y))
  have hr : (∑ u : (ZMod q)ˣ, E t (oriented upper (-(u⁻¹).val))) =
      ∑ u : (ZMod q)ˣ, E t u.val := by
    simpa only [Equiv.trans_apply, orientUnit_val, PrimePowerCorrelation.negInvEquiv_val] using
      ((PrimePowerCorrelation.negInvEquiv q).trans (orientUnit q upper)).sum_comp (fun u => E t u.val)
  rw [branchProbability, mean, mean, ← sub_div, abs_div, abs_of_pos hφ]
  apply div_le_div_of_nonneg_right _ hφ.le
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, (E s u.val + E t (oriented upper (-(u⁻¹).val))) := by
      apply Finset.sum_le_sum
      intro u _
      have hx := StoppedStep.value_mem_Icc s hs ((u.val.val : ℝ)/q)
      exact (product_error (hb _) ((abs_of_nonneg hx.1).le.trans hx.2)).trans
        (add_le_add_left (he _) _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, hr]
      linarith only [numerator_error (q:=q) s hs, numerator_error (q:=q) t ht]

private theorem branch_product (D : ℕ) (hD : 0<D) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ (Q : ℕ) (s t : Finset (List ℕ)) (upper : Bool),
      s ⊆ admissibleWords Q → t ⊆ admissibleWords Q →
      ((admissibleWords Q).card : ℝ) ≤ ((7:ℝ)^n)^(1-2/(D:ℝ)) →
      |mean (7^n) (step (7^n) Q s) (fun y => halfStep (7^n) Q t (oriented upper y)) -
        mass Q s * halfMass Q t| ≤ 24*(((7:ℝ)^n)^(-ε)+((7:ℝ)^n)^(-(1/(D:ℝ)))) := by
  obtain ⟨ε,hε,hbound⟩ := PrimePowerCorrelation.eventual_centered_correlation D hD
  refine ⟨ε,hε,?_⟩
  filter_upwards [hbound] with n hn
  intro Q s t upper hs ht hcat
  let M := 7^n
  let l := fun w => min (StoppedStep.left w) (1/2)
  let r := fun w => min (StoppedStep.right w) (1/2)
  let F := step M Q s
  let G := halfStep M Q t
  let G' := fun y => G (oriented upper y)
  let a := mass Q s
  let b := halfMass Q t
  have hF (x : ZMod M) : F x ∈ Set.Icc (0:ℝ) 1 := StoppedStep.value_mem_Icc s hs _
  have hG (x : ZMod M) : G x ∈ Set.Icc (0:ℝ) 1 := by
    change (if (x.val : ℝ)/M < 1/2 then StoppedStep.value Q t ((x.val : ℝ)/M) else 0) ∈ _
    split
    · exact StoppedStep.value_mem_Icc t ht _
    · exact ⟨le_rfl,zero_le_one⟩
  have ha := SevenStoppedCorrelation.mass_mem_Icc s hs
  have hb : halfMass Q t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(halfMass_bounds t ht).1,(halfMass_bounds t ht).2.trans (by norm_num)⟩
  have hcf (x : ZMod M) : |ProjectiveAction.centeredGrid M (admissibleWords Q)
      (StoppedStep.coeff Q s) StoppedStep.left StoppedStep.right x| ≤ 1 := by
    rw [PrimePowerCorrelation.centered_eq, ← SevenStoppedCorrelation.step_eq_sample,
      ← SevenStoppedCorrelation.mass_eq_integral s hs, abs_le]
    exact ⟨by linarith [(hF x).1,ha.2],by linarith [(hF x).2,ha.1]⟩
  have hcg (x : ZMod M) : |ProjectiveAction.centeredGrid M (admissibleWords Q)
      (StoppedStep.coeff Q t) l r x| ≤ 1 := by
    rw [PrimePowerCorrelation.centered_eq, abs_le]
    have he : sample M (admissibleWords Q) (StoppedStep.coeff Q t) l r x = G x :=
      (congrFun (halfStep_eq M Q t) x).symm
    rw [he]
    change -1 ≤ G x-b ∧ G x-b ≤ 1
    exact ⟨by linarith [(hG x).1,hb.2],by linarith [(hG x).2,hb.1]⟩
  have hv : variation G' ≤ 2*((7:ℝ)^n)^(1-2/(D:ℝ)) := by
    change variation (fun y => halfStep M Q t (oriented upper y)) ≤ _
    rw [oriented_variation,halfStep_eq]
    exact (PrimePowerCorrelation.raw_variation ..).trans
      (mul_le_mul_of_nonneg_left ((StoppedStep.sum_abs_coeff_le Q t).trans hcat) (by norm_num))
  have hone : variation (fun _ : ZMod M => (1:ℝ)) ≤ 2*((7:ℝ)^n)^(1-2/(D:ℝ)) := by
    simp only [variation,sub_self,abs_zero,sum_const_zero]
    positivity
  have h₁ := hn (admissibleWords Q) (StoppedStep.coeff Q s) StoppedStep.left StoppedStep.right
    G' (fun _ hw => StoppedStep.endpoints_bounds hw) ((StoppedStep.sum_abs_coeff_le Q s).trans hcat)
    hcf (fun x => (abs_of_nonneg (hG (oriented upper x)).1).le.trans (hG _).2) hv
  have h₂ := hn (admissibleWords Q) (StoppedStep.coeff Q t) l r (fun _ => 1)
    (fun _ hw => ⟨le_min (StoppedStep.endpoints_bounds hw).1 (by norm_num),
      min_le_min_right _ (StoppedStep.endpoints_bounds hw).2.1, (min_le_right ..).trans (by norm_num)⟩)
    ((StoppedStep.sum_abs_coeff_le Q t).trans hcat) hcg (by simp) hone
  have hf' : (fun x => F x-a) = ProjectiveAction.centeredGrid M (admissibleWords Q)
      (StoppedStep.coeff Q s) StoppedStep.left StoppedStep.right := by
    funext x
    rw [PrimePowerCorrelation.centered_eq, ← SevenStoppedCorrelation.step_eq_sample,
      ← SevenStoppedCorrelation.mass_eq_integral s hs]
  have hg' : (fun x => G x-b) = ProjectiveAction.centeredGrid M (admissibleWords Q)
      (StoppedStep.coeff Q t) l r := by
    funext x
    rw [PrimePowerCorrelation.centered_eq]
    exact congrArg (fun z => z-b) (congrFun (halfStep_eq M Q t) x)
  have hr : mean M (fun x => G' x-b) (fun _ => 1) =
      mean M (fun x => G x-b) (fun _ => 1) := by
    simp only [mean,mul_one]
    apply congrArg (fun z : ℝ => z/M.totient)
    simpa only [orientUnit_val] using (orientUnit M upper).sum_comp (fun u => G u.val-b)
  change |mean M F G'-a*b| ≤ _
  rw [PrimePowerCorrelation.mean_sub_product, hr, hf', hg']
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have hab : |a|≤1 := (abs_of_nonneg ha.1).le.trans ha.2
  calc
    _ ≤ _ := add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) hab).trans h₂)
    _ = _ := by ring

private theorem reflected_val {q : ℕ} [NeZero q] (hq : 2 < q) (u : (ZMod q)ˣ) :
    (oriented true (-(u⁻¹).val)).val = q-ReversedUnitWord.partner u := by
  let v : (ZMod q)ˣ := -(u⁻¹)
  have hv : v.val ≠ 0 := by
    intro h
    have hc := ZMod.val_coe_unit_coprime v
    rw [h,ZMod.val_zero,Nat.coprime_zero_left] at hc
    omega
  letI : NeZero v.val := ⟨hv⟩
  exact ZMod.val_neg_of_ne_zero v.val

/-- The lower branch has even Euclidean length, the upper branch odd length.
In the selected branch the right numerator is exactly the folded partner. -/
theorem branchHit_at_partner {q : ℕ} [NeZero q] (hq : 2<q) (Q : ℕ)
    (t : Finset (List ℕ)) (upper : Bool) (u : (ZMod q)ˣ) :
    branchHit q Q t upper (-(u⁻¹).val) =
      if (if upper then Odd (digits u.val.val q).length else Even (digits u.val.val q).length)
      then hit q Q t (min (ReversedUnitWord.partner u) (q-ReversedUnitWord.partner u)) else 0 := by
  let y := ReversedUnitWord.partner u
  have hy : y < q := ZMod.val_lt _
  have hn : 2*y ≠ q := ReversedUnitWord.partner_not_midpoint hq u
  cases upper with
  | false =>
    change (if 2*y < q then hit q Q t y else 0) = if Even (digits u.val.val q).length then _ else _
    simp only [ReversedUnitWord.even_iff_lower_half hq u]
    change (if 2*y < q then _ else _) = if 2*y < q then hit q Q t (min y (q-y)) else 0
    by_cases h : 2*y < q
    · rw [if_pos h,if_pos h,min_eq_left (by omega)]
    · simp only [h,if_false]
  | true =>
    simp only [branchHit,reflected_val hq u,if_true,
      ReversedUnitWord.odd_iff_upper_half hq u]
    change (if 2*(q-y) < q then hit q Q t (q-y) else 0) =
      if q < 2*y then hit q Q t (min y (q-y)) else 0
    by_cases h : q < 2*y
    · rw [if_pos (by omega),if_pos h,min_eq_right (by omega)]
    · rw [if_neg (by omega),if_neg h]

/-- The two disjoint parity branches exhaust the folded event. -/
theorem foldedProbability_eq_sum {q : ℕ} [NeZero q] (hq : 2 < q) (Q : ℕ)
    (s t : Finset (List ℕ)) :
    foldedProbability q Q s t = branchProbability q Q s t false + branchProbability q Q s t true := by
  simp only [foldedProbability,branchProbability,mean,← add_div,← Finset.sum_add_distrib]
  apply congrArg (fun z : ℝ => z/q.totient)
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_add,branchHit_at_partner hq,branchHit_at_partner hq]
  by_cases h : Even (digits u.val.val q).length
  · simp [h,← Nat.not_even_iff_odd]
  · simp [h,← Nat.not_even_iff_odd]

theorem folded_mem {q : ℕ} [NeZero q] (hq : 2 < q) (u : (ZMod q)ˣ) :
    min (ReversedUnitWord.partner u) (q-ReversedUnitWord.partner u) ∈ units q := by
  rcases le_total (ReversedUnitWord.partner u) (q-ReversedUnitWord.partner u) with h | h
  · rw [min_eq_left h]
    exact ((reducedUnitEquiv q).symm (PrimePowerCorrelation.negInvEquiv q u)).property
  · rw [min_eq_right h, ← reflected_val hq u]
    exact ((reducedUnitEquiv q).symm (orientUnit q true (PrimePowerCorrelation.negInvEquiv q u))).property

private theorem hit_eq_wordAt {q Q a : ℕ} (hQ : 1≤Q) (ha : a ∈ units q)
    (t : Finset (List ℕ)) (ht : t ⊆ admissibleWords Q) :
    hit q Q t a = if StoppedCounts.wordAt q Q a ∈ t then 1 else 0 := by
  have he : a ∈ t.biUnion (stoppedWordSample q Q) ↔ StoppedCounts.wordAt q Q a ∈ t := by
    constructor
    · intro h
      obtain ⟨w,hw,ha'⟩ := Finset.mem_biUnion.mp h
      rwa [StoppedCounts.wordAt_eq_of_mem hQ ha (ht hw) ha']
    · intro h
      exact Finset.mem_biUnion.mpr ⟨_,h,(StoppedCounts.wordAt_spec hQ ha).2⟩
  simp only [hit,he]

/-- Exact cardinality, in the original reduced unit sample, of the two stopped-word conditions. -/
theorem foldedProbability_eq_card {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 1≤Q)
    (s t : Finset (List ℕ)) (hs : s ⊆ admissibleWords Q) (ht : t ⊆ admissibleWords Q) :
    foldedProbability q Q s t = (((Finset.univ : Finset (ZMod q)ˣ).filter fun u =>
      StoppedCounts.wordAt q Q u.val.val ∈ s ∧
      StoppedCounts.wordAt q Q (min (ReversedUnitWord.partner u) (q-ReversedUnitWord.partner u)) ∈ t).card
      : ℝ)/q.totient := by
  unfold foldedProbability
  apply congrArg (fun z : ℝ => z/q.totient)
  calc
    _ = ∑ u : (ZMod q)ˣ, if StoppedCounts.wordAt q Q u.val.val ∈ s ∧
        StoppedCounts.wordAt q Q (min (ReversedUnitWord.partner u) (q-ReversedUnitWord.partner u)) ∈ t
        then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      have hu : u.val.val ∈ units q := ((reducedUnitEquiv q).symm u).property
      rw [hit_eq_wordAt hQ hu s hs,hit_eq_wordAt hQ (folded_mem hq u) t ht]
      split_ifs <;> simp_all
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- The folded stopped word belongs to the actual canonicalized reversal of the original word. -/
theorem folded_wordAt_prefix {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 1≤Q) (u : (ZMod q)ˣ) :
    StoppedCounts.wordAt q Q (min (ReversedUnitWord.partner u) (q-ReversedUnitWord.partner u)) <+:
      ReversedUnitWord.canonicalReverse (digits u.val.val q) := by
  rw [← ReversedUnitWord.digits_folded_partner hq.le u]
  exact StoppedCounts.wordAt_is_prefix hQ (folded_mem hq u)

/-- Membership in a family of stopped prefixes, tested directly on a finite Euclidean word. -/
def stoppedIn (Q : ℕ) (s : Finset (List ℕ)) (digitsOfFraction : List ℕ) : Prop :=
  ∃ w ∈ s, w <+: digitsOfFraction ∧ ∀ v ∈ admissibleChildren Q w, ¬v <+: digitsOfFraction

theorem hit_iff_word {q a : ℕ} (ha : a ∈ units q) (Q : ℕ) (s : Finset (List ℕ)) :
    hit q Q s a = if stoppedIn Q s (digits a q) then 1 else 0 := by
  simp [hit,stoppedIn,Finset.mem_biUnion,stoppedWordSample,wordSample,ha]

/-- The original numerator sample with both tests on its single Euclidean word.
The second test uses that word's canonicalized reversal. -/
def sameWordProbability (q Q : ℕ) [NeZero q] (s t : Finset (List ℕ)) : ℝ :=
  (((Finset.univ : Finset (ZMod q)ˣ).filter fun u =>
    stoppedIn Q s (digits u.val.val q) ∧
    stoppedIn Q t (ReversedUnitWord.canonicalReverse (digits u.val.val q))).card : ℝ) / q.totient

/-- Exact finite equality with no modular inverse in the single-word counting expression. -/
theorem foldedProbability_eq_sameWord {q : ℕ} [NeZero q] (hq : 2<q) (Q : ℕ)
    (s t : Finset (List ℕ)) : foldedProbability q Q s t = sameWordProbability q Q s t := by
  unfold foldedProbability sameWordProbability
  apply congrArg (fun z : ℝ => z/q.totient)
  calc
    _ = ∑ u : (ZMod q)ˣ, if stoppedIn Q s (digits u.val.val q) ∧
        stoppedIn Q t (ReversedUnitWord.canonicalReverse (digits u.val.val q)) then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      have hu : u.val.val ∈ units q := ((reducedUnitEquiv q).symm u).property
      rw [hit_iff_word hu,hit_iff_word (folded_mem hq u),ReversedUnitWord.digits_folded_partner hq.le u]
      split_ifs <;> simp_all
    _ = _ := by rw [← Finset.sum_filter]; simp

private theorem prefix_before_snoc {Q b : ℕ} {w v : List ℕ} (hv : v ∈ admissibleWords Q)
    (hbig : Q < Continuant.K (w++[b])) : (v <+: w++[b]) ↔ v <+: w := by
  have hne : v ≠ w++[b] := by
    rintro rfl
    exact (not_lt.mpr (mem_admissibleWords.mp hv).2) hbig
  simp only [List.prefix_concat_iff,hne,false_or]

/-- The terminal merge in the canonicalized reversal cannot change an admissible prefix
when the continuant of the full word exceeds twice the cutoff. -/
theorem prefix_canonicalReverse_iff {Q : ℕ} (w : List ℕ) (hw : ∀ b∈w, 0<b)
    (hQ : 2*Q < Continuant.K w) {v : List ℕ} (hv : v ∈ admissibleWords Q) :
    (v <+: ReversedUnitWord.canonicalReverse w) ↔ v <+: w.reverse := by
  cases w with
  | nil => rfl
  | cons a s =>
    cases s with
    | nil => rfl
    | cons b s =>
      by_cases ha : a=1
      · subst a
        let p := s.reverse
        let z := p++[b]
        have hpos : ∀ c∈z, 0<c := by
          intro c hc
          have hc' : c∈s ∨ c=b := by simpa [z,p] using hc
          exact hw c (by rcases hc' with hs | rfl <;> simp_all)
        have hr : Continuant.K (z++[1]) = Continuant.K (1::b::s) := by
          simpa only [z,p,List.reverse_cons] using Continuant.reverse_K (1::b::s)
        have hm : Continuant.K (p++[b+1]) = Continuant.K (1::b::s) := by
          simpa only [p,Continuant.K,ReversedUnitWord.canonicalReverse,if_true] using
            ReversedUnitWord.canonicalReverse_column (1::b::s) 0
        have hz : Q<Continuant.K z := by
          have hh := K_append_digit_le z 1 hpos
          rw [hr] at hh
          omega
        have hraw := (prefix_before_snoc hv (show Q<Continuant.K (z++[1]) by omega)).trans
          (prefix_before_snoc hv hz)
        have hcanon := prefix_before_snoc hv (show Q<Continuant.K (p++[b+1]) by omega)
        simpa only [ReversedUnitWord.canonicalReverse,if_true,List.reverse_cons,p,z] using
          hcanon.trans hraw.symm
      · simp only [ReversedUnitWord.canonicalReverse,ha,if_false]

theorem stoppedIn_canonicalReverse_iff {Q : ℕ} (t : Finset (List ℕ)) (ht : t ⊆ admissibleWords Q)
    (w : List ℕ) (hw : ∀ b∈w, 0<b) (hQ : 2*Q < Continuant.K w) :
    stoppedIn Q t (ReversedUnitWord.canonicalReverse w) ↔ stoppedIn Q t w.reverse := by
  constructor
  · rintro ⟨v,hv,hp,hn⟩
    refine ⟨v,hv,(prefix_canonicalReverse_iff w hw hQ (ht hv)).mp hp,?_⟩
    intro z hz hpz
    exact hn z hz ((prefix_canonicalReverse_iff w hw hQ (Finset.mem_filter.mp hz).1).mpr hpz)
  · rintro ⟨v,hv,hp,hn⟩
    refine ⟨v,hv,(prefix_canonicalReverse_iff w hw hQ (ht hv)).mpr hp,?_⟩
    intro z hz hpz
    exact hn z hz ((prefix_canonicalReverse_iff w hw hQ (Finset.mem_filter.mp hz).1).mp hpz)

/-- Both stopping events now read the original digital word in opposite directions without any edits. -/
def endsProbability (q Q : ℕ) [NeZero q] (s t : Finset (List ℕ)) : ℝ :=
  (((Finset.univ : Finset (ZMod q)ˣ).filter fun u =>
    stoppedIn Q s (digits u.val.val q) ∧ stoppedIn Q t (digits u.val.val q).reverse).card : ℝ)/q.totient

theorem sameWordProbability_eq_ends {q Q : ℕ} [NeZero q] (hq : 2<q) (hQ : 2*Q<q)
    (s t : Finset (List ℕ)) (ht : t ⊆ admissibleWords Q) :
    sameWordProbability q Q s t = endsProbability q Q s t := by
  unfold sameWordProbability endsProbability
  congr 3
  apply Finset.filter_congr
  intro u _
  apply and_congr_right
  intro _
  have hc := ZMod.val_coe_unit_coprime u
  have hu : 0<u.val.val := by
    by_contra! hh
    have he : u.val.val=0 := by omega
    simp [he] at hc
    omega
  apply stoppedIn_canonicalReverse_iff t ht _ (digits_canonical hu u.val.val_lt).1
  rwa [Continuant.digits_denominator hc]

/-- Each parity branch has the same lower-half Lebesgue main term, uniformly for all
two stopping-event families with the stated cutoff. -/
theorem eventual_branch_error (α : ℝ) (hα : 0≤α) (ha : α<1/2) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ (s t : Finset (List ℕ)) (upper : Bool),
      s ⊆ admissibleWords (cutoff α n) → t ⊆ admissibleWords (cutoff α n) →
      |branchProbability (7^n) (cutoff α n) s t upper - mass (cutoff α n) s * halfMass (cutoff α n) t| ≤
        176*((7:ℝ)^n)^(-η) := by
  have hd : 0 < 1-2*α := by linarith
  obtain ⟨D,hD'⟩ := exists_nat_gt (2/(1-2*α))
  have hD : 0 < (D:ℝ) := lt_trans (div_pos (by norm_num) hd) hD'
  have hδ : 2*α < 1-2/(D:ℝ) := by
    have hh := (div_lt_iff₀ hd).mp hD'
    have hg : 2/(D:ℝ) < 1-2*α :=
      (div_lt_iff₀ hD).mpr (by linarith only [hh,mul_comm (D:ℝ) (1-2*α)])
    linarith
  obtain ⟨ε,hε,hprod⟩ := branch_product D (Nat.cast_pos.mp hD)
  let η := min (1-2*α) (min ε (1/(D:ℝ)))
  refine ⟨η,lt_min hd (lt_min hε (by positivity)),?_⟩
  filter_upwards [hprod,SevenStoppedCorrelation.eventually_catalogue_le hα hδ] with n hn hcat
  intro s t upper hs ht
  let Q := cutoff α n
  let q := (7:ℝ)^n
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hpow (p : ℝ) (hp : η ≤ p) : q^(-p) ≤ q^(-η) :=
    Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hp)
  have hstep := hn Q s t upper hs ht hcat
  have he := (branch_step_error (q:=7^n) s t hs ht upper).trans
    (SevenStoppedCorrelation.endpoint_error_le hα n)
  apply (abs_sub_le _ (mean (7^n) (step (7^n) Q s) (fun y => halfStep (7^n) Q t (oriented upper y))) _).trans
  apply (add_le_add he hstep).trans
  change 128*q^(-(1-2*α))+24*(q^(-ε)+q^(-(1/(D:ℝ)))) ≤ 176*q^(-η)
  linarith only [hpow _ (min_le_left ..),hpow _ ((min_le_right ..).trans (min_le_left ..)),
    hpow _ ((min_le_right ..).trans (min_le_right ..))]

/-- Quantitative factorization for the two ends of the same rational, with the
right factor equal to twice the lower-half length, the law of the folded coordinate. -/
theorem eventual_folded_error (α : ℝ) (hα : 0≤α) (ha : α<1/2) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : Finset (List ℕ),
      s ⊆ admissibleWords (cutoff α n) → t ⊆ admissibleWords (cutoff α n) →
      |foldedProbability (7^n) (cutoff α n) s t - mass (cutoff α n) s * (2*halfMass (cutoff α n) t)| ≤
        352*((7:ℝ)^n)^(-η) := by
  obtain ⟨η,hη,hbound⟩ := eventual_branch_error α hα ha
  refine ⟨η,hη,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with n hn hn₁
  intro s t hs ht
  let Q := cutoff α n
  have hq : 2<(7:ℕ)^n := lt_of_lt_of_le (by decide : 2<7^1)
    (Nat.pow_le_pow_right (by decide) hn₁)
  rw [foldedProbability_eq_sum hq]
  have he : branchProbability (7^n) Q s t false + branchProbability (7^n) Q s t true -
      mass Q s*(2*halfMass Q t) = (branchProbability (7^n) Q s t false-mass Q s*halfMass Q t) +
      (branchProbability (7^n) Q s t true-mass Q s*halfMass Q t) := by ring
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add (hn s t false hs ht) (hn s t true hs ht)).trans (by ring_nf; rfl))

/-- The power-saving joint probability, expressed entirely in terms of the original word and
Lebesgue measures of the two real stopping events. -/
theorem eventual_same_word_error (α : ℝ) (hα : 0≤α) (ha : α<1/2) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : Finset (List ℕ),
      s ⊆ admissibleWords (cutoff α n) → t ⊆ admissibleWords (cutoff α n) →
      |sameWordProbability (7^n) (cutoff α n) s t -
        volume.real (⋃ w ∈ s, realStoppedCell (cutoff α n) w) *
          (2*volume.real ((⋃ w ∈ t, realStoppedCell (cutoff α n) w) ∩ Set.Iic (1/2 : ℝ)))| ≤
        352*((7:ℝ)^n)^(-η) := by
  obtain ⟨η,hη,hbound⟩ := eventual_folded_error α hα ha
  refine ⟨η,hη,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with n hn hn₁
  intro s t hs ht
  have hq : 2<(7:ℕ)^n := lt_of_lt_of_le (by decide : 2<7^1)
    (Nat.pow_le_pow_right (by decide) hn₁)
  rw [← foldedProbability_eq_sameWord hq,← SevenStoppedCorrelation.mass_eq_volume s hs,
    ← halfMass_eq_volume t ht]
  exact hn s t hs ht

/-- Unmodified front and back of the same Euclidean word, with a uniform power saving
and explicit real stopped-cylinder factors. -/
theorem eventual_ends_error (α : ℝ) (hα : 0≤α) (ha : α<1/2) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : Finset (List ℕ),
      s ⊆ admissibleWords (cutoff α n) → t ⊆ admissibleWords (cutoff α n) →
      |endsProbability (7^n) (cutoff α n) s t -
        volume.real (⋃ w ∈ s, realStoppedCell (cutoff α n) w) *
          (2*volume.real ((⋃ w ∈ t, realStoppedCell (cutoff α n) w) ∩ Set.Iic (1/2 : ℝ)))| ≤
        352*((7:ℝ)^n)^(-η) := by
  obtain ⟨η,hη,hbound⟩ := eventual_same_word_error α hα ha
  have hbig : Tendsto (fun n : ℕ => ((7:ℝ)^n)^(1-α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine ⟨η,hη,?_⟩
  filter_upwards [hbound,hbig.eventually_gt_atTop 2,eventually_ge_atTop 1] with n hn hlarge hn₁
  intro s t hs ht
  let q := (7:ℝ)^n
  have hq : 2<(7:ℕ)^n := lt_of_lt_of_le (by decide : 2<7^1)
    (Nat.pow_le_pow_right (by decide) hn₁)
  have hpos : 0<q := by dsimp [q]; positivity
  have hQ : (2:ℝ)*(cutoff α n:ℝ) < q := by
    calc
      _ ≤ 2*q^α := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hpos.le _)) (by norm_num)
      _ < q^(1-α)*q^α := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hpos _)
      _ = _ := by rw [← Real.rpow_add hpos,sub_add_cancel,Real.rpow_one]
  have hQnat : 2*cutoff α n < (7:ℕ)^n := by
    dsimp only [q] at hQ
    exact_mod_cast hQ
  rw [← sameWordProbability_eq_ends hq hQnat s t ht]
  exact hn s t hs ht

end
end Dedekind.SevenFoldedCorrelation
