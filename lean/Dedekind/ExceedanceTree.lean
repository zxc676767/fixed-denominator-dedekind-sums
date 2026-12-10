import Dedekind.LevyWord

/-! # A uniform upper bound for reaching a prescribed number of large digits

The tree stops at the digit giving the required number of exceedances. Its
leaves can have different lengths and different continuants.
-/

open Finset
open scoped Classical BigOperators

namespace Dedekind.ExceedanceTree

open Gauss Continuant
noncomputable section

/-- Words stopped at the kth digit strictly exceeding B, within m positions
and an arbitrary finite alphabet from 1 through A. -/
def hits (A B : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | 0, _+1 => ∅
  | m+1, k+1 => (range A).biUnion fun n =>
      (hits A B m (if B≤n then k else k+1)).image (List.cons (n+1))

theorem digit_pos {A B m k : ℕ} {w : List ℕ} (hw : w ∈ hits A B m k) :
    ∀ b ∈ w, 0<b := by
  induction m generalizing k w with
  | zero =>
    cases k with
    | zero => have he : w=[] := by simpa [hits] using hw
              simp [he]
    | succ k => simp [hits] at hw
  | succ m ih =>
    cases k with
    | zero => have he : w=[] := by simpa [hits] using hw
              simp [he]
    | succ k =>
      obtain ⟨n,_,v,hv,rfl⟩ := by simpa [hits] using hw
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hh
      · omega
      · exact ih hv b hh

/-- A word with sufficiently many actual marks contains a first-hit prefix. -/
theorem has_hit_prefix (A B m k : ℕ) (d : List ℕ) (hlen : d.length ≤ m)
    (hp : ∀ b ∈ d, 0<b ∧ b≤A) (hc : k ≤ digitCount d (B+1)) :
    ∃ w ∈ hits A B m k, w <+: d := by
  induction m generalizing d k with
  | zero =>
    have hd : d=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst d
    have hk : k=0 := by simpa [digitCount] using hc
    subst k
    exact ⟨[],by simp [hits],List.nil_prefix⟩
  | succ m ih =>
    cases k with
    | zero => exact ⟨[],by simp [hits],List.nil_prefix⟩
    | succ k =>
      cases d with
      | nil => simp [digitCount] at hc
      | cons b d =>
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hp b (by simp)).1.ne'
        have hn : n<A := by have := (hp (n+1) (by simp)).2; omega
        have hcount : (if B≤n then k else k+1) ≤ digitCount d (B+1) := by
          by_cases h : B≤n <;> simp [digitCount,h] at hc ⊢ <;> omega
        obtain ⟨v,hv,ht⟩ := ih (if B≤n then k else k+1) d (by simpa using hlen)
          (fun c hh => hp c (by simp [hh])) hcount
        obtain ⟨s,hs⟩ := ht
        exact ⟨(n+1)::v,mem_biUnion.mpr ⟨n,mem_range.mpr hn,mem_image.mpr ⟨v,hv,rfl⟩⟩,
          ⟨s,by simp [hs]⟩⟩

private theorem weighted_rows (A B : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    ∑ n ∈ range A, weight n x*(if B≤n then (2:ℝ) else 1) ≤ 1+2/((B:ℝ)+1) := by
  let t := tail B x
  have ht : t≤2/((B:ℝ)+1) := by
    apply (div_le_div_iff₀ (den_pos B hx.1) (by positivity : 0<(B:ℝ)+1)).mpr
    dsimp [den]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (sub_nonneg.mpr hx.2),hx.1,hx.2]
  have hpositive (n : ℕ) : 0≤tail n x :=
    div_nonneg (by linarith [hx.1]) (den_pos n hx.1).le
  have hbig : (∑ n ∈ range A, if B≤n then weight n x else 0) ≤ t := by
    by_cases h : A≤B
    · rw [sum_eq_zero (fun n hn => if_neg (by have := mem_range.mp hn; omega))]
      exact hpositive B
    · have hBA : B≤A := by omega
      have he : ∑ n ∈ range A, (if B≤n then weight n x else 0) =
          (∑ n ∈ range A, weight n x) - ∑ n ∈ range B, weight n x := by
        rw [← Finset.sum_filter]
        have he : (range A).filter (fun n => B≤n) = range A \ range B := by
          ext n
          simp
        rw [he]
        exact eq_sub_of_add_eq (Finset.sum_sdiff (Finset.range_mono hBA))
      rw [he,sum_weights A hx.1,sum_weights B hx.1]
      dsimp [t]
      linarith [hpositive A]
  have heq : ∀ n, weight n x*(if B≤n then (2:ℝ) else 1) =
      weight n x + (if B≤n then weight n x else 0) := by
    intro n
    split <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,sum_weights A hx.1]
  linarith [hpositive A]

/-- The total cylinder probability of reaching k marks before time m decays
geometrically in k, uniformly over finite alphabets and initial Gauss states. -/
theorem mass_le (A B m k : ℕ) {x : ℝ} (hx : x ∈ Gauss.unitInterval) :
    (∑ w ∈ hits A B m k, wordMass x w) * (2:ℝ)^k ≤ (1+2/((B:ℝ)+1))^m := by
  let r : ℝ := 1+2/((B:ℝ)+1)
  have hr : 1≤r := le_add_of_nonneg_right (by positivity)
  have hk0 {y : ℝ} (hy : y ∈ Gauss.unitInterval) (j : ℕ) :
      (∑ w ∈ hits A B j 0, wordMass y w)*(2:ℝ)^0 ≤ r^j := by
    have hn : 1+y≠0 := by linarith [hy.1]
    simpa [hits,wordMass,wordEndpoints,hn] using one_le_pow₀ (n:=j) hr
  induction m generalizing k x with
  | zero =>
    cases k with
    | zero => exact hk0 hx _
    | succ k => simp [hits]
  | succ m ih =>
    cases k with
    | zero => exact hk0 hx _
    | succ k =>
      let child := fun n : ℕ => hits A B m (if B≤n then k else k+1)
      have hd : ((range A : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun n => (child n).image (List.cons (n+1))) := by
        intro n _ j _ h
        apply disjoint_left.mpr
        rintro w hw hv
        obtain ⟨v,_,rfl⟩ := mem_image.mp hw
        obtain ⟨u,_,e⟩ := mem_image.mp hv
        exact h (by have := (List.cons.inj e).1; omega)
      change (∑ w ∈ (range A).biUnion (fun n => (child n).image (List.cons (n+1))), wordMass x w) *
        (2:ℝ)^(k+1) ≤ r^(m+1)
      rw [sum_biUnion hd,sum_mul]
      calc
        _ ≤ ∑ n ∈ range A, (weight n x*(if B≤n then (2:ℝ) else 1))*r^m := by
          apply sum_le_sum
          intro n _
          rw [sum_image (fun _ _ _ _ e => (List.cons.inj e).2)]
          have he : (∑ v ∈ child n, wordMass x ((n+1)::v)) =
              weight n x*(∑ v ∈ child n, wordMass (branch n x) v) := by
            rw [mul_sum]
            exact sum_congr rfl (fun v hv => wordMass_cons n v (digit_pos hv) hx)
          rw [he]
          have hb := ih (if B≤n then k else k+1) (branch_mem n hx.1)
          have hn := weight_nonneg n hx.1
          change (∑ v ∈ child n, wordMass (branch n x) v) * _ ≤ r^m at hb
          by_cases h : B≤n
          · simp only [if_pos h] at hb ⊢
            rw [pow_succ]
            nlinarith [mul_le_mul_of_nonneg_left hb hn]
          · simp only [if_neg h,mul_one] at hb ⊢
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left hb hn
        _ = (∑ n ∈ range A, weight n x*(if B≤n then (2:ℝ) else 1))*r^m := (sum_mul ..).symm
        _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (weighted_rows A B hx)
                                  (pow_nonneg (zero_le_one.trans hr) _)

end
end Dedekind.ExceedanceTree
