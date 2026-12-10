import Dedekind.GeneralExceedanceMean
import Dedekind.SevenParityMarked
import Dedekind.ReversedMaximum
import Dedekind.ReducedGridDigits

/-! # Exact parity imbalance and the mean of every marked amplitude bin -/

open Filter Finset
open scoped Classical Topology
namespace Dedekind.GeneralExceedance
open FixedDenominator
open SevenParity (selected)
open ParityPGF (hits)
noncomputable section

private def imbalance (w : List ℕ) (B : ℕ) : ℝ := ((hits w B).1:ℝ)-(hits w B).2
private def firstHit (w : List ℕ) (B : ℕ) : ℝ := if w.head?=some B then 1 else 0

private theorem two_words (b : ℕ) (w : List ℕ) {B : ℕ} (hB : 2≤B) :
    imbalance (1::b::w) B+imbalance ((b+1)::w) B=firstHit (1::b::w) B+firstHit ((b+1)::w) B := by
  have h1 : ¬B≤1 := by omega
  have hn : 1≠B := by omega
  by_cases hb : B≤b
  · have hbs : B≤b+1 := by omega
    have hne : b+1≠B := by omega
    simp [imbalance,firstHit,hits,h1,hn,hb,hbs,hne]
  · by_cases he : b+1=B
    · simp [imbalance,firstHit,hits,h1,hn,hb,he]
    · have hbs : ¬B≤b+1 := by omega
      simp [imbalance,firstHit,hits,h1,hn,hb,hbs,he]

private theorem mirror {a q B : ℕ} (hq : 2<q) (ha : a∈units q) (hB : 2≤B) :
    imbalance (digits a q) B+imbalance (digits (q-a) q) B =
      firstHit (digits a q) B+firstHit (digits (q-a) q) B := by
  obtain ⟨ha',hc⟩ := mem_filter.mp ha
  have har := mem_range.mp ha'
  have hz : 0<a := by
    by_contra! hzero
    have he : a=0 := by omega
    rw [he,Nat.coprime_zero_left] at hc
    omega
  have hm : q-a≠a := by
    intro h
    have hd : a∣q := ⟨2,by omega⟩
    have he := Nat.dvd_gcd (dvd_refl a) hd
    rw [hc.gcd_eq_one,Nat.dvd_one] at he
    omega
  by_cases h : q-a < a
  · obtain ⟨b,w,hr,hf⟩ := ReversedMaximum.reflect_upper har h
    rw [hr,hf]
    exact two_words b w hB
  · have hrev : q-(q-a)<q-a := by omega
    obtain ⟨b,w,hr,hf⟩ := ReversedMaximum.reflect_upper (y:=q-a) (by omega) hrev
    rw [show q-(q-a)=a by omega] at hf
    rw [hf,hr,add_comm (imbalance _ _),add_comm (firstHit _ _)]
    exact two_words b w hB

private theorem reflect_mean {q : ℕ} (hq : 2<q) (f : ℕ→ℝ) :
    average q (fun a => f (q-a))=average q f := by
  letI : NeZero q := ⟨by omega⟩
  have repr (g : ℕ→ℝ) : ∑ u : (ZMod q)ˣ,g u.val.val=∑ a∈units q,g a :=
    ((reducedUnitEquiv q).symm.sum_comp (fun a => g a.val)).trans (sum_coe_sort _ _)
  unfold average
  rw [←repr (fun a => f (q-a)),←repr f]
  apply congrArg (fun z : ℝ=>z/(units q).card)
  calc
    _ = ∑ u : (ZMod q)ˣ, f ((-u).val.val) := by
      apply sum_congr rfl
      intro u _
      have hn : u.val≠0 := by
        intro hz
        have h := ZMod.val_coe_unit_coprime u
        rw [hz,ZMod.val_zero,Nat.coprime_zero_left] at h
        omega
      change f (q-u.val.val)=f ((-u.val).val)
      letI : NeZero u.val := ⟨hn⟩
      rw [ZMod.val_neg_of_ne_zero u.val]
    _ = _ := Equiv.sum_comp (Equiv.neg ((ZMod q)ˣ)) (fun u => f u.val.val)

private theorem head_mean (q B : ℕ) : average q (fun a => firstHit (digits a q) B)=
    ((firstDigitSample q B).card:ℝ)/(units q).card := by
  unfold average firstHit firstDigitSample
  rw [←sum_filter]
  simp

/-- For every individual denominator, the excess of odd-position counts over
even-position counts equals the exact probability that the first digit is B. -/
theorem parity_imbalance {q B : ℕ} (hq : 2<q) (hB : 2≤B) :
    average q (fun a => (selected true (digits a q) B:ℝ))-
      average q (fun a => (selected false (digits a q) B:ℝ))=((firstDigitSample q B).card:ℝ)/(units q).card := by
  let D := fun a => imbalance (digits a q) B
  let F := fun a => firstHit (digits a q) B
  have hh : average q (fun a => D a+D (q-a))=average q (fun a => F a+F (q-a)) := by
    unfold average
    exact congrArg (fun z : ℝ=>z/(units q).card) (sum_congr rfl (fun a hu => mirror hq hu hB))
  rw [average_add,average_add,reflect_mean hq D,reflect_mean hq F] at hh
  rw [←average_sub,←head_mean]
  change average q D=average q F
  linarith

private theorem hits_sum (w : List ℕ) (B : ℕ) :
    selected true w B+selected false w B=digitCount w B := by
  change (hits w B).1+(hits w B).2=_
  induction w with
  | nil => rfl
  | cons b w ih => simp only [hits,digitCount]; omega

theorem moving_head {B : ℕ→ℕ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun q => ((firstDigitSample q (B q)).card:ℝ)/(units q).card) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact Eventually.of_forall fun q => hz.trans_le (by positivity)
  · intro ε hε
    let δ := min (ε/2) (1/2:ℝ)
    have hd : 0<δ := lt_min (by positivity) (by norm_num)
    have he : δ<ε := (min_le_left ..).trans_lt (half_lt_self hε)
    have hbound := (gridIntervalMass_tendsto (l:=0) (r:=δ) le_rfl hd.le
      ((min_le_right ..).trans (by norm_num : (1/2:ℝ)≤1)))
    rw [sub_zero] at hbound
    have hsmall := (tendsto_natCast_atTop_atTop.comp hB).const_div_atTop (1:ℝ)
    filter_upwards [eventually_ge_atTop 2,hB.eventually_ge_atTop 1,hsmall.eventually_lt_const hd,
      hbound.eventually_lt_const he] with q hq hb hs hh
    apply lt_of_le_of_lt _ hh
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    rw [firstDigitSample_eq hq hb]
    apply card_le_card
    intro a ha
    obtain ⟨hu,hl,hr⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,(show 0≤1/((B q:ℝ)+1) by positivity).trans_lt hl,hr.trans hs.le⟩

theorem marked_tail_mean (odd : Bool) {x : ℝ} (hx : 0<x) :
    Tendsto (fun q => average q (fun a => (markedCount q a ⟨odd,x,none⟩:ℝ))) atTop (𝓝 (rate x/2)) := by
  let B := fun q => GeneralEntire.window x q+1
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono (f:=GeneralEntire.window x)
    (fun q => Nat.le_succ _) (GeneralEntire.window_tendsto hx)
  have ht := first_moment hx
  have hf := moving_head hB
  have hboth (q : ℕ) : average q (fun a => (selected true (digits a q) (B q):ℝ))+
      average q (fun a => (selected false (digits a q) (B q):ℝ))=average q (fun a => (exceed q a x:ℝ)) := by
    rw [←average_add]
    apply congrArg (average q)
    funext a
    exact_mod_cast hits_sum (digits a q) (B q)
  cases odd with
  | true =>
    have h := (ht.add hf).div_const 2
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 2,hB.eventually_ge_atTop 2] with q hq hb
    have hg : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<q by omega))
    simp_rw [SevenParity.marked_tail _ true hx.le hg]
    have hh := parity_imbalance hq hb
    change (_+_)/2=average q (fun a => (selected true (digits a q) (B q):ℝ))
    linarith only [hboth q,hh]
  | false =>
    have h := (ht.sub hf).div_const 2
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 2,hB.eventually_ge_atTop 2] with q hq hb
    have hg : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1<q by omega))
    simp_rw [SevenParity.marked_tail _ false hx.le hg]
    have hh := parity_imbalance hq hb
    change (_-_)/2=average q (fun a => (selected false (digits a q) (B q):ℝ))
    linarith only [hboth q,hh]

/-- For either parity and every valid bounded interval or upper tail, the
full-word sample mean converges along all integer denominators. -/
theorem marked_mean (b : Bin) (hb : b.Valid) :
    Tendsto (fun q => average q (fun a => (markedCount q a b:ℝ))) atTop (𝓝 b.intensity) := by
  obtain ⟨odd,l,u⟩ := b
  obtain ⟨hl,hu⟩ := hb
  cases u with
  | none =>
    convert marked_tail_mean odd hl using 2
    simp [Bin.intensity,rate]
    ring
  | some u =>
    have hlu : l<u := hu u (by simp)
    have h := (marked_tail_mean odd hl).sub (marked_tail_mean odd (hl.trans hlu))
    have he : (Bin.mk odd l (some u)).intensity=rate l/2-rate u/2 := by
      simp [Bin.intensity,rate]
      ring
    rw [he]
    apply h.congr'
    filter_upwards with q
    rw [←average_sub]
    apply congrArg (average q)
    funext a
    have hh := congrArg (fun z : ℕ => (z:ℝ)) (SevenParity.marked_interval q a odd l u hlu.le)
    push_cast at hh
    linarith

end
end Dedekind.GeneralExceedance
