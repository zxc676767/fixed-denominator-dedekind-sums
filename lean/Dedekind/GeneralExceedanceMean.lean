import Dedekind.GeneralExceedanceGrid
import Dedekind.GeneralExceedanceMoments

/-! # The first moment and same-end second factorial moment for all denominators -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.GeneralExceedance
open FixedDenominator
open GeneralStopped (cutoff)
open GeneralEntire (window)
open SevenOppositeMoments (stopped stopped_spec)
open SevenEntire (count_append count_reverse)
noncomputable section

private theorem prefix_count {w d : List ℕ} (h : w <+: d) (B : ℕ) : digitCount w B≤digitCount d B := by
  obtain ⟨v,rfl⟩ := h
  rw [count_append]
  omega

theorem end_le (back : Bool) {α : ℝ} (hα : 0<α) (ha : α<1/2) (x : ℝ) {q : ℕ} (hq : 2<q) (a : ℕ) :
    endCount back α x q a≤exceed q a x := by
  obtain ⟨hQ,_,_⟩ := GeneralEntire.cutoff_geometry hα ha hq
  cases back with
  | false => exact prefix_count (stopped_spec hQ (digits a q)).2.1 _
  | true => exact (prefix_count (stopped_spec hQ (digits a q).reverse).2.1 _).trans_eq (count_reverse ..)

theorem end_factorial (back : Bool) {α x : ℝ} (hα : 0<α) (ha : α<1/2) (hx : 0<x) (k : ℕ) :
    Tendsto (fun q => average q (fun a => ((endCount back α x q a).descFactorial k:ℝ)))
      atTop (𝓝 ((α*rate x)^k)) := by
  apply factorial_moment_of_atoms id (endCount back α x) (α*rate x) k (end_atoms back hα ha hx)
  obtain ⟨C,hC⟩ := bounded_moments hx (k+1)
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop 2] with q hq
  exact (average_mono (fun a _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (end_le back hα ha x hq a)) _)).trans (hC q hq.le)

theorem both_le {α : ℝ} (hα : 0<α) (ha : α<1/2) (x : ℝ) {q a : ℕ} (hq : 2<q) (hu : a∈units q) :
    endCount false α x q a+endCount true α x q a≤exceed q a x := by
  obtain ⟨ar,hcop⟩ := mem_filter.mp hu
  have ha0 : 0<a := by
    by_contra! hzero
    have he : a=0 := by omega
    rw [he,Nat.coprime_zero_left] at hcop
    omega
  let d := digits a q
  let Q := cutoff α q
  obtain ⟨hQ,hsq,_⟩ := GeneralEntire.cutoff_geometry hα ha hq
  have hl : Q^2<Continuant.K d := by simpa only [Q,d,Continuant.digits_denominator hcop,pow_two] using hsq
  obtain ⟨m,hm,_⟩ := deep_split d (digits_canonical ha0 (mem_range.mp ar)).1 hQ hl
  let B := window x q+1
  change digitCount (stopped Q d) B+digitCount (stopped Q d.reverse) B≤digitCount d B
  conv_rhs => rw [hm,count_append,count_append,count_reverse]
  dsimp only [Q]
  omega

private theorem end_mean {α x : ℝ} (hα : 0<α) (ha : α<1/2) (hx : 0<x) :
    Tendsto (fun q => average q (fun a => (endCount false α x q a:ℝ)+(endCount true α x q a:ℝ)))
      atTop (𝓝 (2*α*rate x)) := by
  have h := (end_factorial false hα ha hx 1).add (end_factorial true hα ha hx 1)
  simpa only [Nat.descFactorial_one,pow_one,←average_add,←two_mul,←mul_assoc] using h

private theorem omission_mean {α : ℝ} (hα : 0<α) (ha : α<1/2) (x : ℝ) {q : ℕ} (hq : 2<q) (R : ℕ) :
    average q (fun a => (exceed q a x:ℝ))≤
    average q (fun a => (endCount false α x q a:ℝ)+(endCount true α x q a:ℝ))+
    average q (fun a => if R≤exceed q a x then (exceed q a x:ℝ)^1 else 0)+R*omittedMassAt q α x := by
  let T := ⌈x*Real.log (q:ℝ)⌉₊
  let Q := cutoff α q
  let O := omittedTail q Q T
  have hmass : average q (fun a => if a∈O then (1:ℝ) else 0)=omittedMassAt q α x := by
    unfold average
    rw [←Finset.sum_filter]
    have hsub : O⊆units q := filter_subset ..
    have he : (units q).filter (·∈O)=O := by ext a; exact mem_filter.trans ⟨And.right,fun h => ⟨hsub h,h⟩⟩
    rw [he]
    simp [O,Q,T,omittedMassAt,cutoff]
  rw [←hmass,←average_mul,←average_add,←average_add]
  apply average_mono
  intro a hu
  by_cases hR : R≤exceed q a x
  · rw [if_pos hR,pow_one]
    have he₁ := Nat.cast_nonneg (α:=ℝ) (endCount false α x q a)
    have he₂ := Nat.cast_nonneg (α:=ℝ) (endCount true α x q a)
    split_ifs <;> simp only [mul_one,mul_zero,add_zero] <;> linarith [Nat.cast_nonneg (α:=ℝ) R]
  · rw [if_neg hR]
    by_cases ho : a∈O
    · rw [if_pos ho,mul_one,add_zero]
      have he : (exceed q a x:ℝ) ≤ R := Nat.cast_le.mpr (by omega)
      linarith [Nat.cast_nonneg (α:=ℝ) (endCount false α x q a),Nat.cast_nonneg (α:=ℝ) (endCount true α x q a)]
    · rw [if_neg ho,mul_zero,add_zero,add_zero]
      obtain ⟨hQ,hlarge,_⟩ := GeneralEntire.cutoff_geometry hα ha hq
      have hT : T≤window x q+1 := Nat.ceil_le.mpr (by simpa only [window,Nat.cast_add_one] using (Nat.lt_floor_add_one (x*Real.log (q:ℝ))).le)
      exact_mod_cast (SevenEntire.count_eq_ends_of_not_omitted hq.le hu hQ hlarge hT ho).le

/-- Mean number of strict exceedances anywhere in the actual word, along all
integer denominators. -/
theorem first_moment {x : ℝ} (hx : 0<x) :
    Tendsto (fun q => average q (fun a => (exceed q a x:ℝ))) atTop (𝓝 (rate x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := uniform_integrability hx 1 (show 0<ε/4 by positivity)
  have hη : 0<ε/(4*((R:ℝ)+1)) := by positivity
  obtain ⟨α₀,h₀,hhi,hom⟩ := omittedMassAt_arbitrarily_small hx hη
  have hc : Continuous (fun α : ℝ=>2*α*rate x) := by fun_prop
  have hnear := Metric.tendsto_nhds.mp (hc.continuousAt (x:=(1/2:ℝ))).tendsto (ε/4) (by positivity)
  have hpart : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α₀<α ∧ dist (2*α*rate x) (2*(1/2)*rate x)<ε/4 :=
    ((lt_mem_nhds hhi).and hnear).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α<1/2 := self_mem_nhdsWithin
  obtain ⟨α,ha,hα₀,hclose⟩ := (hh.and hpart).exists
  have hα := h₀.trans hα₀
  have hlim := Metric.tendsto_nhds.mp (end_mean hα ha hx) (ε/4) (by positivity)
  filter_upwards [eventually_gt_atTop 2,hom α hα₀.le ha,hlim] with q hq hp hn
  let f := fun a => (endCount false α x q a:ℝ)+(endCount true α x q a:ℝ)
  have hlo : average q f≤average q (fun a => (exceed q a x:ℝ)) := average_mono fun a hu => by
    dsimp only [f]
    exact_mod_cast both_le hα ha x hq hu
  have hupper := omission_mean hα ha x hq R
  have hbound := hR q hq.le
  have hr : (R:ℝ)*omittedMassAt q α x < ε/4 := by
    have om : 0≤omittedMassAt q α x := by unfold omittedMassAt; positivity
    have hh := (lt_div_iff₀ (by positivity : 0<4*((R:ℝ)+1))).mp hp
    nlinarith only [hh,om]
  rw [Real.dist_eq] at hn hclose ⊢
  change |average q f-2*α*rate x|<ε/4 at hn
  change average q (fun a => (exceed q a x:ℝ)) ≤ average q f+_+_ at hupper
  obtain ⟨hnl,hnu⟩ := abs_lt.mp hn
  obtain ⟨hcl,hcu⟩ := abs_lt.mp hclose
  exact abs_lt.mpr ⟨by linarith only [hlo,hnl,hcl,hε],by linarith only [hupper,hbound,hr,hnu,hcu,hε]⟩

end
end Dedekind.GeneralExceedance
