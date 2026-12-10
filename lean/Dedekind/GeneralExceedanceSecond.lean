import Dedekind.GeneralExceedanceFactorial
import Dedekind.GeneralExceedanceCross
import Dedekind.PairLower

/-! # A lower bound for the second factorial moment using shallow cross-pairs -/

open Filter
open scoped Topology
namespace Dedekind.GeneralExceedance
open FixedDenominator
open GeneralStopped (cutoff)
open GeneralEntire (window)
open SevenOppositeMoments (stopped stopped_spec)
noncomputable section

private theorem end_mono (back : Bool) {τ α : ℝ} (ht : 0<τ) (hta : τ≤α) (ha : α<1/2)
    (x : ℝ) {q : ℕ} (hq : 2<q) (a : ℕ) : endCount back τ x q a≤endCount back α x q a := by
  let w := if back then (digits a q).reverse else digits a q
  have hQ : cutoff τ q≤cutoff α q := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega)) hta)
  have htQ := (GeneralEntire.cutoff_geometry ht (hta.trans_lt ha) hq).1
  have hαQ := (GeneralEntire.cutoff_geometry (ht.trans_le hta) ha hq).1
  obtain ⟨hl,hp,_⟩ := stopped_spec htQ w
  obtain ⟨hpos,hK⟩ := mem_admissibleWords.mp hl
  obtain ⟨v,hv⟩ := (stopped_spec hαQ w).2.2 _ (mem_admissibleWords.mpr ⟨hpos,hK.trans hQ⟩) hp
  change digitCount (stopped (cutoff τ q) w) _≤digitCount (stopped (cutoff α q) w) _
  rw [←hv,SevenEntire.count_append]
  omega

private theorem pair_mean {τ α : ℝ} (ht : 0<τ) (hta : τ≤α) (ha : α<1/2)
    (x : ℝ) {q : ℕ} (hq : 2<q) :
    average q (fun a => ((endCount false α x q a).descFactorial 2:ℝ))+
    average q (fun a => ((endCount true α x q a).descFactorial 2:ℝ))+
    2*crossMean τ x q≤factorialMean x 2 q := by
  unfold crossMean
  rw [←average_add,←average_mul,←average_add]
  apply average_mono
  intro a hu
  let l := endCount false α x q a
  let r := endCount true α x q a
  let u := endCount false τ x q a
  let v := endCount true τ x q a
  have hprod : u*v≤l*r := Nat.mul_le_mul (end_mono false ht hta ha x hq a) (end_mono true ht hta ha x hq a)
  have hf (m : ℕ) : m.descFactorial 2=fallingTwo m := by
    simp [Nat.descFactorial_succ,fallingTwo,Nat.mul_comm]
  have he : l.descFactorial 2+r.descFactorial 2+2*(l*r)=(l+r).descFactorial 2 := by
    simpa only [hf] using (fallingTwo_add l r).symm
  have hn : l.descFactorial 2+r.descFactorial 2+2*(u*v)≤(exceed q a x).descFactorial 2 :=
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 hprod) _).trans_eq he).trans
      (falling_mono (both_le (ht.trans_le hta) ha x hq hu) 2)
  exact_mod_cast hn

/-- This bound adds the ordered pairs from opposite shallow ends to the disjoint deep same-end pairs. -/
theorem second_factorial_lower {x : ℝ} (hx : 0<x) :
    (65/128:ℝ)*(rate x)^2 ≤ liminf (factorialMean x 2) atTop := by
  obtain ⟨hu,hl⟩ := factorial_bounded hx 2
  apply (le_liminf_iff hu.isCoboundedUnder_ge hl).mpr
  intro z hz
  let F := fun t : ℝ=>2*((t/2)*rate x)^2+2*((t/16)*rate x)^2
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hne : z<F 1 := hz.trans_eq (by dsimp [F]; ring)
  have hh := hc.continuousAt.tendsto.eventually_const_lt hne
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0<t := (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), t<1 := self_mem_nhdsWithin
  obtain ⟨t,ht,h₀,hz'⟩ := (hb.and (hpos.and (hh.filter_mono nhdsWithin_le_nhds))).exists
  let τ := t/16
  let α := t/2
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hα : 0<α := by dsimp [α]; positivity
  have ha : α<1/2 := by dsimp [α]; linarith
  have hs : τ<1/16 := by dsimp [τ]; linarith
  have hta : τ≤α := by dsimp [α,τ]; linarith
  let η := (F t-z)/4
  have hη : 0<η := div_pos (sub_pos.mpr hz') (by norm_num)
  have he := (end_factorial false hα ha hx 2).add (end_factorial true hα ha hx 2)
  have hhL : 2*(α*rate x)^2-η<(α*rate x)^2+(α*rate x)^2 := by linarith
  have hhR : (τ*rate x)^2-η<(τ*rate x)^2 := by linarith
  filter_upwards [eventually_gt_atTop 2,he.eventually_const_lt hhL,shallow_product_lower hτ hs hx hhR]
    with q hq hL hR
  have hm := pair_mean hτ hta ha x hq
  have hid : F t=2*(α*rate x)^2+2*(τ*rate x)^2 := rfl
  change 2*(α*rate x)^2-η <
    average q (fun a => ((endCount false α x q a).descFactorial 2:ℝ))+
    average q (fun a => ((endCount true α x q a).descFactorial 2:ℝ)) at hL
  dsimp only [η] at hL hR
  linarith only [hm,hL,hR,hid,hz']

end
end Dedekind.GeneralExceedance
