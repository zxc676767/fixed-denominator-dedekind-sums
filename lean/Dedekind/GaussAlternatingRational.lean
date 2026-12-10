import Dedekind.GaussAlternatingCrossing

/-! # Whole-word signed small-jump bound on a fixed rational sample -/

open Finset Filter
open scoped Classical Topology BigOperators

namespace Dedekind.GaussAlternating
open Continuant SevenOppositeMoments
noncomputable section

theorem signed_append (B : ℕ) (u v : List ℕ) :
    signed B (u++v)=signed B u+(-1:ℝ)^u.length*signed B v := by
  induction u with
  | nil => simp [signed]
  | cons b w ih => simp [signed,ih,pow_succ]; ring

theorem signed_reverse (B : ℕ) (w : List ℕ) :
    signed B w.reverse = -(-1:ℝ)^w.length*signed B w := by
  induction w with
  | nil => simp [signed]
  | cons b w ih => simp [List.reverse_cons,signed_append,ih,signed,pow_succ]; ring

theorem signed_triangle (B : ℕ) (u v : List ℕ) :
    |signed B (u++v)| ≤ |signed B u|+|signed B v| := by
  rw [signed_append]
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
    abs_add_le (signed B u) ((-1:ℝ)^u.length*signed B v)

/-- If the whole sum is large, one actual end has an admissible prefix
already crossing the threshold. At most one digit of size at most B is lost. -/
theorem square_cut_crossing {d : List ℕ} (hd : ∀ b∈d,0<b) (B : ℕ)
    {t : ℝ} (ht : 0≤t) (hbad : 2*t+B < |signed B d|) :
    ∃ w∈crossings (K d).sqrt B t, w <+: d ∨ w <+: d.reverse := by
  let Q := (K d).sqrt
  have hQ : 1≤Q := Nat.le_sqrt.mpr (by simpa using K_pos_of_digits d hd)
  let l := stopped Q d
  obtain ⟨hal,hpre,hmax⟩ := stopped_spec hQ d
  have hcase {w : List ℕ} (ha : w∈admissibleWords Q)
      (h : t < |signed B w|) (hp : w <+: d ∨ w <+: d.reverse) :
      ∃ v∈crossings Q B t, v <+: d ∨ v <+: d.reverse := by
    obtain ⟨v,hv,hvw⟩ := first_crossing ha h
    exact ⟨v,hv,hp.imp (fun hg => hvw.trans hg) (fun hg => hvw.trans hg)⟩
  by_cases hL : t < |signed B l|
  · exact hcase hal hL (Or.inl hpre)
  obtain ⟨u,hu⟩ := hpre
  change l++u=d at hu
  cases u with
  | nil =>
    simp only [List.append_nil] at hu
    rw [←hu] at hbad
    exact False.elim (by linarith [Nat.cast_nonneg (α:=ℝ) B,le_of_not_gt hL])
  | cons b s =>
    have hprefix : l++[b] <+: d := ⟨s,by simpa using hu⟩
    have hc : Q < K (l++[b]) := by
      by_contra! he
      have had := mem_admissibleWords.mpr ⟨fun c hc => hd c (hprefix.mem hc),he⟩
      have hh := (hmax _ had hprefix).length_le
      change (l++[b]).length≤l.length at hh
      simp at hh
    have hsmall : K s≤Q := by
      by_contra! h
      have hh := Nat.mul_le_mul hc h
      have hprod : K (l++[b])*K s ≤ K d := by simpa [←hu] using product_le_append (l++[b]) s
      exact (Nat.lt_succ_sqrt (K d)).not_ge (hh.trans hprod)
    have hp : s.reverse <+: d.reverse := by
      rw [←hu,List.reverse_append,List.reverse_cons,List.append_assoc]
      exact List.prefix_append ..
    have has : s.reverse ∈ admissibleWords Q := mem_admissibleWords.mpr
      ⟨fun c hc => hd c (by rw [←hu]; simp [List.mem_reverse.mp hc]),by rwa [reverse_K]⟩
    have hab : |amount B b|≤B := by
      by_cases hb : b≤B <;> simp [amount,hb]
    have hrev : |signed B s.reverse|=|signed B s| := by simp [signed_reverse,abs_mul]
    apply hcase has _ (Or.inr hp)
    rw [hrev]
    have h₁ := signed_triangle B l (b::s)
    have h₂ : |signed B (b::s)|≤|amount B b|+|signed B s| := abs_sub ..
    rw [hu] at h₁
    linarith [le_of_not_gt hL]

private theorem sum_units {q : ℕ} [NeZero q] (f : ℕ → ℕ) :
    ∑ u : (ZMod q)ˣ, f u.val.val = ∑ a∈units q, f a :=
  ((reducedUnitEquiv q).symm.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ _)

private theorem reflected {q : ℕ} [NeZero q] (hq : 2<q) (u : (ZMod q)ˣ) :
    (u⁻¹).val.val=q-ReversedUnitWord.partner u := by
  let v : (ZMod q)ˣ := -(u⁻¹)
  have hn : v.val≠0 := by
    intro h
    have hc := ZMod.val_coe_unit_coprime v
    rw [h,ZMod.val_zero,Nat.coprime_zero_left] at hc
    omega
  letI : NeZero v.val := ⟨hn⟩
  simpa [v,ReversedUnitWord.partner] using ZMod.val_neg_of_ne_zero v.val

/-- Any event forced by a prefix in a finite family, in either orientation,
costs at most three times its forward count on the actual numerator grid. -/
theorem two_end_cover {q Q : ℕ} (hq : 2<q) (h2Q : 2*Q<q) (W : Finset (List ℕ))
    (hW : W⊆admissibleWords Q) (T : ℕ → Prop)
    (hit : ∀ a∈units q, T a → ∃ w∈W, w <+: digits a q ∨ w <+: (digits a q).reverse) :
    ((units q).filter T).card ≤ 3*(W.biUnion (wordSample q)).card := by
  let S := W.biUnion (wordSample q)
  let I := fun a => if a∈S then 1 else 0
  let J := fun a => if T a then 1 else 0
  haveI : NeZero q := ⟨by omega⟩
  let e := PrimePowerCorrelation.negInvEquiv q
  let f := Equiv.inv (ZMod q)ˣ
  have memS (u : (ZMod q)ˣ) {w : List ℕ} (hw : w∈W) (hp : w <+: digits u.val.val q) :
      u.val.val∈S := mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨((reducedUnitEquiv q).symm u).property,hp⟩⟩
  have point (u : (ZMod q)ˣ) : J u.val.val ≤ I u.val.val+I (e u).val.val+I (f u).val.val := by
    by_cases hh : T u.val.val
    · have hc := ZMod.val_coe_unit_coprime u
      have hu : 0<u.val.val := by
        by_contra! hzero
        have hz : u.val.val=0 := by omega
        rw [hz,Nat.coprime_zero_left] at hc
        omega
      let d := digits u.val.val q
      have hd : ∀ b∈d, 0<b := (digits_canonical hu u.val.val_lt).1
      have hden : K d=q := digits_denominator hc
      obtain ⟨w,hw,hp⟩ := hit _ ((reducedUnitEquiv q).symm u).property hh
      dsimp only [J]; rw [if_pos hh]
      rcases hp with hp|hp
      · have hit := memS u hw hp
        simp only [I,if_pos hit]; omega
      · have had : w∈admissibleWords Q := hW hw
        have hp' := (SevenFoldedCorrelation.prefix_canonicalReverse_iff d hd (hden ▸ h2Q) had).mpr hp
        change w <+: ReversedUnitWord.canonicalReverse (digits u.val.val q) at hp'
        rw [← ReversedUnitWord.digits_folded_partner (by omega : 2≤q) u] at hp'
        have hre : (f u).val.val=q-ReversedUnitWord.partner u := reflected (by omega) u
        have hne : (e u).val.val=ReversedUnitWord.partner u := rfl
        rw [←hre,←hne] at hp'
        rcases le_total (e u).val.val (f u).val.val with h|h
        · rw [min_eq_left h] at hp'
          have hit := memS (e u) hw hp'
          simp only [I,if_pos hit]; omega
        · rw [min_eq_right h] at hp'
          have hit := memS (f u) hw hp'
          simp only [I,if_pos hit]; omega
    · simp [J,hh]
  have he := e.sum_comp (fun u : (ZMod q)ˣ => I u.val.val)
  have hf := Equiv.sum_comp f (fun u : (ZMod q)ˣ => I u.val.val)
  have hs := Finset.sum_le_sum (s:=univ) (fun u _ => point u)
  simp only [sum_add_distrib,he,hf,sum_units] at hs
  have sub : S ⊆ units q := by
    intro a ha
    obtain ⟨_,_,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp h).1
  have hc : (units q).filter (fun a => a∈S) = S :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
  have hj : (∑ a∈units q, J a) = ((units q).filter T).card := Finset.sum_boole T _
  have hi : (∑ a∈units q, I a) = S.card :=
    (Finset.sum_boole (R:=ℕ) (fun a => a∈S) (units q)).trans (congrArg Finset.card hc)
  rw [hj,hi] at hs
  change ((units q).filter T).card ≤ 3*S.card
  omega

private theorem whole_card {q : ℕ} (hq : 7≤q) (B : ℕ) {t : ℝ} (ht : 0≤t) :
    ((units q).filter (fun a => 2*t+B < |signed B (digits a q)|)).card ≤
      3*(crossingSample q B t).card := by
  have hcut : 2*q.sqrt<q := by
    have hsq := Nat.sqrt_le q
    have hQ2 : 2≤q.sqrt := Nat.le_sqrt.mpr (by omega)
    by_cases h : q.sqrt=2 <;> nlinarith
  apply two_end_cover (Q:=q.sqrt) (by omega) hcut _ (fun _ h => (mem_filter.mp h).1)
  intro a ha h
  obtain ⟨har,hc⟩ := mem_filter.mp ha
  have hag := mem_range.mp har
  have ha0 : 0<a := by
    by_contra! hz
    have : a=0 := by omega
    simp [this] at hc
    omega
  simpa only [digits_denominator hc] using square_cut_crossing (digits_canonical ha0 hag).1 B ht h

/-- Finite arbitrary-modulus bound with the exact prime-factor loss of the
grid discrepancy. It is uniform on any family with bounded ω(q). -/
theorem rational_tail {q m : ℕ} (hq : 7≤q) (B : ℕ) {t : ℝ} (ht : 0≤t)
    (hlen : ∀ w∈admissibleWords q.sqrt, w.length ≤ m) :
    PricingMedian.sampleMass (units q) (fun a => 2*t+B < |signed B (digits a q)|)*t^2 ≤
      3*(1+6*(4:ℝ)^q.primeFactors.card)*(60000000*(m:ℝ)*B) := by
  have hc := whole_card hq B ht
  have hh : (( (units q).filter (fun a => 2*t+B < |signed B (digits a q)|)).card:ℝ) ≤
      3*((crossingSample q B t).card:ℝ) := by exact_mod_cast hc
  have he : PricingMedian.sampleMass (units q) (fun a => 2*t+B < |signed B (digits a q)|) =
      (((units q).filter (fun a => 2*t+B < |signed B (digits a q)|)).card:ℝ)/(units q).card := by
    unfold PricingMedian.sampleMass
    apply congrArg (fun v : Finset ℕ => (v.card:ℝ)/(units q).card)
    ext a; simp
  rw [he]
  calc
    _ ≤ (3*((crossingSample q B t).card:ℝ)/(units q).card)*t^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = 3*(((crossingSample q B t).card:ℝ)/(units q).card*t^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (crossing_sample_bound (by omega : 2≤q) B ht hlen)
      (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)

/-- In particular, the rank and the moment constant are independent of n
on every seven-power denominator. -/
theorem seven_tail {n : ℕ} (hn : 1≤n) (B : ℕ) {t : ℝ} (ht : 0≤t) :
    PricingMedian.sampleMass (units (7^n)) (fun a => 2*t+B < |signed B (digits a (7^n))|)*t^2 ≤
      4500000000*(6*(n:ℝ)+1)*B := by
  have hq : 7≤7^n := by simpa using Nat.pow_le_pow_right (by decide : 0<7) hn
  have hh := rational_tail (m:=6*n+1) hq B ht (fun w hw =>
    ExceedanceTree.length_seven (mem_admissibleWords.mp hw).1
      ((mem_admissibleWords.mp hw).2.trans (Nat.sqrt_le_self _)))
  rw [Nat.primeFactors_prime_pow (by omega : n≠0) (by decide : Nat.Prime 7)] at hh
  simp only [card_singleton,pow_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh.trans_eq (by ring)

end
end Dedekind.GaussAlternating
