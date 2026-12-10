import Dedekind.ExceedanceSplit

/-! # An exponential upper tail for the entire fixed-denominator digit count -/

open Finset
open scoped Classical BigOperators

namespace Dedekind.SevenCountTail

open Continuant SevenOppositeMoments ExceedanceTree
noncomputable section

private def family (q B m k : ℕ) : Finset (List ℕ) :=
  (hits q B m k).filter (fun w => K w ≤ q.sqrt)

private def sample (q B m k : ℕ) : Finset ℕ :=
  (family q B m k).biUnion (wordSample q)

private theorem sample_sub (q B m k : ℕ) : sample q B m k ⊆ units q := by
  intro a ha
  obtain ⟨_,_,h⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp h).1

private theorem sample_bound {q : ℕ} (hq : 2≤q) (B m k : ℕ) :
    ((sample q B m k).card:ℝ)/(units q).card*(2:ℝ)^k ≤
      (1+6*(4:ℝ)^q.primeFactors.card)*(1+2/((B:ℝ)+1))^m := by
  let F := family q B m k
  let D : ℝ := (units q).card
  let C : ℝ := 1+6*(4:ℝ)^q.primeFactors.card
  have hC : 0≤C := by dsimp [C]; positivity
  have hc : ((sample q B m k).card:ℝ) ≤ ∑ w∈F, ((wordSample q w).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s:=F) (t:=wordSample q)
  have h : ((sample q B m k).card:ℝ)/D ≤ C*∑ w∈hits q B m k,wordMass 0 w := by
    calc
      _ ≤ (∑ w∈F,((wordSample q w).card:ℝ))/D := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
      _ = ∑ w∈F, ((wordSample q w).card:ℝ)/D := Finset.sum_div ..
      _ ≤ ∑ w∈F,C*wordMass 0 w := sum_le_sum fun w hw =>
        cylinder_grid_domination hq (digit_pos (mem_filter.mp hw).1) (mem_filter.mp hw).2
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun w hw _ =>
          mul_nonneg hC (Levy.positive_wordMass (by simp [Gauss.unitInterval]) w (digit_pos hw)))
  calc
    _ ≤ (C*∑ w∈hits q B m k,wordMass 0 w)*(2:ℝ)^k :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mass_le q B m k (by simp [Gauss.unitInterval])) hC

private theorem small_hit {n B k : ℕ} {d : List ℕ} (hQ : 1≤(7^n).sqrt)
    (hd : ∀ b∈d, b≤7^n) (hc : k≤digitCount (stopped (7^n).sqrt d) (B+1)) :
    ∃ w ∈ family (7^n) B (6*n+1) k, w <+: d := by
  let v := stopped (7^n).sqrt d
  obtain ⟨hv,hp,_⟩ := stopped_spec hQ d
  obtain ⟨hpos,hK⟩ := mem_admissibleWords.mp hv
  have hlen : v.length ≤ 6*n+1 := length_seven hpos (hK.trans (Nat.sqrt_le_self _))
  obtain ⟨w,hw,ht⟩ := has_hit_prefix (7^n) B (6*n+1) k v hlen (fun b hb =>
    ⟨hpos b hb,hd b (hp.mem hb)⟩) hc
  exact ⟨w,mem_filter.mpr ⟨hw,(mem_admissibleWords.mp (mem_admissibleWords_of_prefix ht hv)).2⟩,
    ht.trans hp⟩

private theorem sum_units {q : ℕ} [NeZero q] (f : ℕ → ℕ) :
    ∑ u : (ZMod q)ˣ, f u.val.val = ∑ a ∈ units q, f a :=
  ((reducedUnitEquiv q).symm.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ _)

private theorem reflected {q : ℕ} [NeZero q] (hq : 2<q) (u : (ZMod q)ˣ) :
    (u⁻¹).val.val = q-ReversedUnitWord.partner u := by
  let v : (ZMod q)ˣ := -(u⁻¹)
  have hn : v.val ≠ 0 := by
    intro h
    have hc := ZMod.val_coe_unit_coprime v
    rw [h,ZMod.val_zero,Nat.coprime_zero_left] at hc
    omega
  letI : NeZero v.val := ⟨hn⟩
  simpa [v,ReversedUnitWord.partner] using ZMod.val_neg_of_ne_zero v.val

private theorem whole_card {n : ℕ} (hn : 1≤n) (B k : ℕ) :
    (((units (7^n)).filter (fun a => 2*k+2 ≤ digitCount (digits a (7^n)) (B+1))).card) ≤
      3*(sample (7^n) B (6*n+1) k).card := by
  let q := 7^n
  let Q := q.sqrt
  let S := sample q B (6*n+1) k
  let T := fun a => 2*k+2 ≤ digitCount (digits a q) (B+1)
  let I := fun a => if a∈S then 1 else 0
  let J := fun a => if T a then 1 else 0
  have hq : 7≤q := by simpa [q] using Nat.pow_le_pow_right (by decide : 0<7) hn
  have hQ : 1≤Q := Nat.le_sqrt.mpr (by omega)
  have h2Q : 2*Q<q := by
    have hsq := Nat.sqrt_le q
    change Q*Q≤q at hsq
    have hQ2 : 2≤Q := Nat.le_sqrt.mpr (by omega)
    by_cases h : Q=2 <;> nlinarith
  haveI : NeZero q := ⟨by omega⟩
  let e := PrimePowerCorrelation.negInvEquiv q
  let f := Equiv.inv (ZMod q)ˣ
  have point (u : (ZMod q)ˣ) : J u.val.val ≤ I u.val.val + I (e u).val.val + I (f u).val.val := by
    by_cases h : T u.val.val
    · have ha := ((reducedUnitEquiv q).symm u).property
      have hc := ZMod.val_coe_unit_coprime u
      have hu : 0<u.val.val := by
        by_contra! hzero
        have hz : u.val.val=0 := by omega
        rw [hz,Nat.coprime_zero_left] at hc
        omega
      let d := digits u.val.val q
      have hd : ∀ b∈d, 0<b := (digits_canonical hu u.val.val_lt).1
      have hbound : ∀ b∈d, b≤q := (SevenEntire.max_le_iff d q).mp (digitMax_digits_le u.val.val_lt.le)
      have hden : K d=q := digits_denominator hc
      have hsplit := square_cut_count d hd (B+1)
      rw [hden] at hsplit
      change digitCount d (B+1) ≤ digitCount (stopped Q d) (B+1) + digitCount (stopped Q d.reverse) (B+1) + 1 at hsplit
      change 2*k+2≤digitCount d (B+1) at h
      by_cases hL : k≤digitCount (stopped Q d) (B+1)
      · obtain ⟨w,hw,hwpre⟩ := small_hit hQ hbound hL
        have hit : u.val.val∈S := mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨ha,hwpre⟩⟩
        change (if T u.val.val then 1 else 0) ≤ _
        rw [if_pos h]
        simp only [I,if_pos hit]
        omega
      · have hR : k≤digitCount (stopped Q d.reverse) (B+1) := by omega
        obtain ⟨w,hw,hwpre⟩ := small_hit hQ (d:=d.reverse)
            (fun b hb => hbound b (List.mem_reverse.mp hb)) hR
        have haf : w∈admissibleWords Q := mem_admissibleWords.mpr
          ⟨digit_pos (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
        have hp := (SevenFoldedCorrelation.prefix_canonicalReverse_iff d hd (hden ▸ h2Q) haf).mpr hwpre
        change w <+: ReversedUnitWord.canonicalReverse (digits u.val.val q) at hp
        rw [← ReversedUnitWord.digits_folded_partner (by omega : 2≤q) u] at hp
        have hre : (f u).val.val=q-ReversedUnitWord.partner u := reflected (by omega) u
        have hne : (e u).val.val=ReversedUnitWord.partner u := rfl
        rw [← hre, ← hne] at hp
        change (if T u.val.val then 1 else 0) ≤ _
        rw [if_pos h]
        rcases le_total (e u).val.val (f u).val.val with le | le
        · rw [min_eq_left le] at hp
          have hit : (e u).val.val∈S := mem_biUnion.mpr ⟨w,hw,mem_filter.mpr
            ⟨((reducedUnitEquiv q).symm (e u)).property,hp⟩⟩
          simp only [I,if_pos hit]
          omega
        · rw [min_eq_right le] at hp
          have hit : (f u).val.val∈S := mem_biUnion.mpr ⟨w,hw,mem_filter.mpr
            ⟨((reducedUnitEquiv q).symm (f u)).property,hp⟩⟩
          simp only [I,if_pos hit]
          omega
    · simp [J,h]
  have he := e.sum_comp (fun u : (ZMod q)ˣ => I u.val.val)
  have hf := Equiv.sum_comp f (fun u : (ZMod q)ˣ => I u.val.val)
  have hs := Finset.sum_le_sum (s:=univ) (fun u _ => point u)
  simp only [sum_add_distrib,he,hf,sum_units] at hs
  have hc : (units q).filter (fun a => a ∈ S) = S :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (sample_sub ..))
  have hj : (∑ a ∈ units q, J a) = ((units q).filter T).card := by
    exact Finset.sum_boole (R:=ℕ) T (units q)
  have hi : (∑ a ∈ units q, I a) = S.card := by
    exact (Finset.sum_boole (R:=ℕ) (fun a => a∈S) (units q)).trans (congrArg Finset.card hc)
  rw [hj,hi] at hs
  change ((units q).filter T).card ≤ 3*S.card
  omega

theorem tail_bound {n : ℕ} (hn : 1≤n) (B k : ℕ) :
    PricingMedian.sampleMass (units (7^n)) (fun a => 2*k+2≤digitCount (digits a (7^n)) (B+1)) *
      (2:ℝ)^k ≤ 75*(1+2/((B:ℝ)+1))^(6*n+1) := by
  have hq : 2≤7^n := (by decide : 2≤7).trans (by simpa using Nat.pow_le_pow_right (by decide : 0<7) hn)
  have hc := whole_card hn B k
  have hr : (( (units (7^n)).filter (fun a => 2*k+2≤digitCount (digits a (7^n)) (B+1))).card:ℝ) ≤
      3*((sample (7^n) B (6*n+1) k).card:ℝ) := by exact_mod_cast hc
  have ht := sample_bound hq B (6*n+1) k
  rw [Nat.primeFactors_prime_pow (by omega : n≠0) (by decide : Nat.Prime 7)] at ht
  simp only [card_singleton,pow_one] at ht
  have he : PricingMedian.sampleMass (units (7^n)) (fun a => 2*k+2 ≤ digitCount (digits a (7^n)) (B+1)) =
      (((units (7^n)).filter (fun a => 2*k+2 ≤ digitCount (digits a (7^n)) (B+1))).card:ℝ)/(units (7^n)).card := by
    unfold PricingMedian.sampleMass
    apply congrArg (fun V : Finset ℕ => (V.card:ℝ)/(units (7^n)).card)
    ext a
    simp
  rw [he]
  calc
    _ ≤ (3*((sample (7^n) B (6*n+1) k).card:ℝ)/(units (7^n)).card)*(2:ℝ)^k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)) (by positivity)
    _ = 3*(((sample (7^n) B (6*n+1) k).card:ℝ)/(units (7^n)).card*(2:ℝ)^k) := by ring
    _ ≤ 3*((1+6*4)*(1+2/((B:ℝ)+1))^(6*n+1)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = 75*(1+2/((B:ℝ)+1))^(6*n+1) := by ring

end
end Dedekind.SevenCountTail
