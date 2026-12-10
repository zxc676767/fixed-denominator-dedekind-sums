import Dedekind.GeneralExceedanceMiddle
import Dedekind.GeneralExceedanceScale
import Dedekind.GaussAlternatingRational

/-! # A first-hit bound for entire rational words of arbitrary denominator -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.GeneralExceedance
open Continuant SevenOppositeMoments ExceedanceTree
noncomputable section

def family (q B k : ℕ) := (hits q B (clock q) k).filter (fun w => K w≤depth q)
def sample (q B k : ℕ) := (family q B k).biUnion (wordSample q)

theorem sample_bound {q : ℕ} (hq : 2≤q) (hs : 0<size q) (hl : 2≤Real.log (size q)) (B k : ℕ) :
    ((sample q B k).card:ℝ)/(units q).card*(2:ℝ)^k ≤ 36*(1+2/((B:ℝ)+1))^(clock q) := by
  let F := family q B k
  let D : ℝ := (units q).card
  have hcard : ((sample q B k).card:ℝ)≤ ∑ w∈F,((wordSample q w).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s:=F) (t:=wordSample q)
  have h : ((sample q B k).card:ℝ)/D≤36*∑ w∈hits q B (clock q) k,wordMass 0 w := by
    calc
      _ ≤ (∑ w∈F,((wordSample q w).card:ℝ))/D := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
      _ = ∑ w∈F,((wordSample q w).card:ℝ)/D := Finset.sum_div ..
      _ ≤ ∑ w∈F,36*wordMass 0 w := sum_le_sum fun w hw =>
        Sifted.cylinder_uniform hq hs (Nat.le_ceil _) hl (digit_pos (mem_filter.mp hw).1)
          ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_filter.mp hw).2 2)).trans (depth_square q))
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun w hw _ =>
          mul_nonneg (by norm_num) (Levy.positive_wordMass (by simp [Gauss.unitInterval]) w (digit_pos hw)))
  calc
    _ ≤ (36*∑ w∈hits q B (clock q) k,wordMass 0 w)*(2:ℝ)^k := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mass_le q B (clock q) k (by simp [Gauss.unitInterval])) (by norm_num)

private theorem small_hit {q B k : ℕ} {d : List ℕ} (hQ : 1≤depth q) (hle : depth q≤q)
    (hd : ∀ b∈d,b≤q) (hc : k≤digitCount (stopped (depth q) d) (B+1)) :
    ∃ w∈family q B k, w <+: d := by
  let v := stopped (depth q) d
  obtain ⟨hv,hp,_⟩ := stopped_spec hQ d
  obtain ⟨hpos,hK⟩ := mem_admissibleWords.mp hv
  obtain ⟨w,hw,ht⟩ := has_hit_prefix q B (clock q) k v (length_le_clock hpos (hK.trans hle))
    (fun b hb => ⟨hpos b hb,hd b (hp.mem hb)⟩) hc
  exact ⟨w,mem_filter.mpr ⟨hw,(mem_admissibleWords.mp (mem_admissibleWords_of_prefix ht hv)).2⟩,ht.trans hp⟩

theorem whole_card {q B k : ℕ} (hq : 7≤q) (hQ : 1≤depth q) (h2Q : 2*depth q<q)
    (hsize : q<(depth q+1)^2*(B+1)^9) :
    (((units q).filter (fun a => 2*k+12≤digitCount (digits a q) (B+1))).card)≤3*(sample q B k).card := by
  let T := fun a => 2*k+12≤digitCount (digits a q) (B+1)
  have he : (units q).filter (fun a => 2*k+12≤digitCount (digits a q) (B+1)) =
      @Finset.filter ℕ T (fun a => Classical.propDecidable (T a)) (units q) := by
    ext a
    simp [T]
  rw [he]
  refine GaussAlternating.two_end_cover (q:=q) (Q:=depth q) (by omega) h2Q (family q B k) ?_ T ?_
  · intro w hw
    exact mem_admissibleWords.mpr ⟨digit_pos (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  · intro a ha h
    obtain ⟨ha',hcop⟩ := mem_filter.mp ha
    have ha0 : 0<a := by
      by_contra! hzero
      have he : a=0 := by omega
      rw [he,Nat.coprime_zero_left] at hcop
      omega
    let d := digits a q
    have hpos : ∀ b∈d,0<b := (digits_canonical ha0 (mem_range.mp ha')).1
    have hd : ∀ b∈d,b≤q := (SevenEntire.max_le_iff d q).mp (digitMax_digits_le (mem_range.mp ha').le)
    have hden : K d=q := digits_denominator hcop
    have hh := deep_count d hpos hQ (B:=B+1) (k:=9) (by omega) (hden ▸ hsize)
    change 2*k+12≤digitCount d (B+1) at h
    by_cases hL : k≤digitCount (stopped (depth q) d) (B+1)
    · obtain ⟨w,hw,ht⟩ := small_hit hQ (by omega) hd hL
      exact ⟨w,hw,Or.inl ht⟩
    · have hR : k≤digitCount (stopped (depth q) d.reverse) (B+1) := by omega
      obtain ⟨w,hw,ht⟩ := small_hit hQ (by omega) (fun b (hb : b∈d.reverse) => hd b (List.mem_reverse.mp hb)) hR
      exact ⟨w,hw,Or.inr ht⟩

theorem tail_bound {q B : ℕ} (hq : 7≤q) (hs : 0<size q) (hl : 2≤Real.log (size q))
    (hQ : 1≤depth q) (h2Q : 2*depth q<q) (hsize : q<(depth q+1)^2*(B+1)^9) (k : ℕ) :
    PricingMedian.sampleMass (units q) (fun a => 2*k+12≤digitCount (digits a q) (B+1))*(2:ℝ)^k ≤
      108*(1+2/((B:ℝ)+1))^(clock q) := by
  have hc := whole_card (k:=k) hq hQ h2Q hsize
  have hr : ((((units q).filter (fun a => 2*k+12≤digitCount (digits a q) (B+1))).card:ℝ))≤3*(sample q B k).card := by
    exact_mod_cast hc
  have ht := sample_bound (q:=q) (by omega) hs hl B k
  have he : PricingMedian.sampleMass (units q) (fun a => 2*k+12 ≤ digitCount (digits a q) (B+1)) =
      (((units q).filter (fun a => 2*k+12 ≤ digitCount (digits a q) (B+1))).card:ℝ)/(units q).card := by
    unfold PricingMedian.sampleMass
    apply congrArg (fun V : Finset ℕ => (V.card:ℝ)/(units q).card)
    ext a
    simp
  rw [he]
  calc
    _ ≤ (3*((sample q B k).card:ℝ)/(units q).card)*(2:ℝ)^k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)) (by positivity)
    _ = 3*(((sample q B k).card:ℝ)/(units q).card*(2:ℝ)^k) := by ring
    _ ≤ 3*(36*(1+2/((B:ℝ)+1))^(clock q)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = _ := by ring

end
end Dedekind.GeneralExceedance
