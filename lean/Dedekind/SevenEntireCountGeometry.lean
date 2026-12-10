import Dedekind.SevenEntireEvents
import Dedekind.SevenOppositeMoments

/-! # Exact additivity of the two stopped exceedance counts outside the omitted tail -/

open Finset
open scoped Classical
namespace Dedekind.SevenEntire
open Continuant SevenOppositeMoments

noncomputable section

theorem count_append (u v : List ℕ) (B : ℕ) : digitCount (u++v) B = digitCount u B + digitCount v B := by
  induction u with
  | nil => simp [digitCount]
  | cons b u ih => simp [digitCount,ih,Nat.add_assoc]

theorem count_reverse (u : List ℕ) (B : ℕ) : digitCount u.reverse B = digitCount u B := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [List.reverse_cons,count_append,digitCount,ih,Nat.add_comm]

private theorem stopped_split {Q : ℕ} (hQ : 1 ≤ Q) (d : List ℕ) (hd : ∀ b∈d, 0<b)
    (hlarge : Q*Q<K d) : ∃ m, d = stopped Q d ++ m ++ (stopped Q d.reverse).reverse := by
  let l := stopped Q d
  let r := stopped Q d.reverse
  obtain ⟨hl,hlp,_⟩ := stopped_spec hQ d
  obtain ⟨hr,hrp,_⟩ := stopped_spec hQ d.reverse
  obtain ⟨tail,ht⟩ := hlp
  obtain ⟨v,hv⟩ := hrp
  have ht' : l++tail=d := ht
  have hd' : v.reverse++r.reverse=d := by simpa only [List.reverse_reverse,List.reverse_append,r] using congrArg List.reverse hv
  rcases List.prefix_or_prefix_of_prefix (show l <+: d from ⟨tail,ht'⟩) (show v.reverse <+: d from ⟨_,hd'⟩) with ⟨mid,hm⟩ | ⟨u,hu⟩
  · exact ⟨mid,by change d=l++mid++r.reverse; rw [hm,hd']⟩
  · cases u with
    | nil => simp only [List.append_nil] at hu; exact ⟨[],by change d=l++[]++r.reverse; simpa [←hu] using hd'.symm⟩
    | cons b u =>
      have he : r.reverse = b::(u++tail) := by
        apply List.append_cancel_left (as:=v.reverse)
        calc
          _ = d := hd'
          _ = l++tail := ht'.symm
          _ = v.reverse++b::(u++tail) := by rw [←hu]; simp
      have hp : v.reverse++[b] <+: l := ⟨u,by simpa using hu⟩
      have hk₁ := (mem_admissibleWords.mp (mem_admissibleWords_of_prefix hp hl)).2
      have hk₂ : K (b::(u++tail)) ≤ Q := by rw [←he,reverse_K]; exact (mem_admissibleWords.mp hr).2
      have hw : v.reverse++b::(u++tail)=d := by rw [←he,hd']
      have hb : 0<b := hd b (by rw [←hw]; simp)
      have h := (shared_digit_bound v.reverse (u++tail) hb).trans (Nat.mul_le_mul hk₁ hk₂)
      exact ((not_le_of_gt hlarge) (hw ▸ h)).elim

private theorem outside_prefix {Q : ℕ} (hQ : 1≤Q) {d : List ℕ} (hd : ∀ b∈d, 0<b)
    (v : List ℕ) (b : ℕ) (hp : stopped Q d++v++[b] <+: d) : Q<K (stopped Q d++v++[b]) := by
  by_contra! h
  have hmem := mem_admissibleWords.mpr ⟨fun c hc => hd c (hp.mem hc),h⟩
  have := ((stopped_spec hQ d).2.2 _ hmem hp).length_le
  simp only [List.length_append,List.length_cons,List.length_nil] at this
  omega

/-- Outside the omitted tail the two stopped words are disjoint, with only
subthreshold digits between them. -/
theorem clean_middle {a q Q B T : ℕ} (hq : 2≤q) (ha : a∈units q)
    (hQ : 1≤Q) (hlarge : Q*Q<q) (hTB : T≤B) (hout : a∉omittedTail q Q T) :
    ∃ m, digits a q = stopped Q (digits a q) ++ m ++ (stopped Q (digits a q).reverse).reverse ∧
      ∀ b∈m, b<B := by
  let d := digits a q
  let l := stopped Q d
  let r := stopped Q d.reverse
  obtain ⟨har,hcop⟩ := mem_filter.mp ha
  have ha₀ : 0<a := by
    by_contra! h
    obtain rfl : a=0 := by omega
    simp at hcop
    omega
  have hpos : ∀ b∈d, 0<b := (digits_canonical ha₀ (mem_range.mp har)).1
  obtain ⟨m,hm⟩ := stopped_split hQ d hpos (by simpa only [d,digits_denominator hcop] using hlarge)
  change d=l++m++r.reverse at hm
  have hall (b : ℕ) (hb : b∈m) : ¬B≤b := by
    intro hB
    obtain ⟨xs,ys,hmid⟩ := List.append_of_mem hb
    have he : d=(l++xs)++b::(ys++r.reverse) := by simpa [hmid,List.append_assoc] using hm
    have hl : l++xs++[b] <+: d := ⟨ys++r.reverse,by simpa using he.symm⟩
    have hrev : d.reverse=(r++ys.reverse)++b::(xs.reverse++l.reverse) := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
        List.singleton_append] using congrArg List.reverse he
    have hr : r++ys.reverse++[b] <+: d.reverse := ⟨xs.reverse++l.reverse,by simpa using hrev.symm⟩
    have hright := outside_prefix hQ (d:=d.reverse) (fun c hc => hpos c (by simpa using hc)) ys.reverse b hr
    have hK : K (b::(ys++r.reverse)) = K (r++ys.reverse++[b]) := by
      rw [← reverse_K (b::(ys++r.reverse))]
      simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse]
    apply hout
    exact mem_filter.mpr ⟨ha,b,l++xs,ys++r.reverse,he,hTB.trans hB,
      outside_prefix hQ hpos xs b hl,hK ▸ hright⟩
  exact ⟨m,hm,fun b hb => lt_of_not_ge (hall b hb)⟩

/-- A reduced sample outside the omitted tail counts every exceedance in
exactly one of its two stopped words. -/
theorem count_eq_ends_of_not_omitted {a q Q B T : ℕ} (hq : 2≤q) (ha : a∈units q)
    (hQ : 1≤Q) (hlarge : Q*Q<q) (hTB : T≤B) (hout : a∉omittedTail q Q T) :
    digitCount (digits a q) B = digitCount (stopped Q (digits a q)) B +
      digitCount (stopped Q (digits a q).reverse) B := by
  let d := digits a q
  let l := stopped Q d
  let r := stopped Q d.reverse
  obtain ⟨m,hm,hs⟩ := clean_middle hq ha hQ hlarge hTB hout
  change d=l++m++r.reverse at hm
  have hall (b : ℕ) (hb : b∈m) : ¬B≤b := not_le.mpr (hs b hb)
  have hz : digitCount m B=0 := by
    clear hm hs
    induction m with
    | nil => rfl
    | cons b w ih => simp only [digitCount,if_neg (hall b (by simp)),Nat.zero_add]; exact ih (fun k hk => hall k (by simp [hk]))
  change digitCount d B = digitCount l B + digitCount r B
  conv_lhs => rw [hm]
  rw [count_append,count_append,hz,count_reverse,Nat.add_zero]

end
end Dedekind.SevenEntire
