import Dedekind.ExceedanceSplit

/-! # Deterministic large-digit loss between two deep continuant cuts -/

open Finset
namespace Dedekind.GeneralExceedance
open Continuant SevenOppositeMoments SevenEntire
noncomputable section

theorem digit_power_le (w : List ℕ) (hw : ∀ b∈w,0<b) (B : ℕ) :
    B^(digitCount w B)≤K w := by
  induction w with
  | nil => simp [digitCount,K,word]
  | cons b w ih =>
    have ht := ih (fun a ha => hw a (by simp [ha]))
    have hb := hw b (by simp)
    have he : K [b]=b := by simp [K,word,step]
    have hl : b*K w≤K (b::w) := by simpa [he] using product_le_append [b] w
    by_cases h : B≤b
    · simpa [digitCount,h,pow_succ',Nat.add_comm] using (Nat.mul_le_mul h ht).trans hl
    · simpa [digitCount,h] using ht.trans ((Nat.le_mul_of_pos_left _ hb).trans hl)

private theorem cross {d : List ℕ} {Q b : ℕ} (hQ : 1≤Q) (hd : ∀ a∈d,0<a)
    (hh : (stopped Q d++[b]) <+: d) : Q<K (stopped Q d++[b]) := by
  by_contra! hk
  have hw := mem_admissibleWords.mpr ⟨fun a ha => hd a (hh.mem ha),hk⟩
  have he := ((stopped_spec hQ d).2.2 _ hw hh).length_le
  simp at he

/-- Split off disjoint stopped words, then bound every digit strictly between
their two crossing digits by a single continuant product. -/
theorem deep_split (d : List ℕ) (hd : ∀ a∈d,0<a) {Q : ℕ} (hQ : 1≤Q) (hlarge : Q^2<K d) :
    ∃ m, d=stopped Q d++m++(stopped Q d.reverse).reverse ∧
      (m.length≤1 ∨ ∃ b v c, m=b::(v++[c]) ∧ (Q+1)^2*K v≤K d) := by
  let l := stopped Q d
  let r := stopped Q d.reverse
  obtain ⟨hl,hlp,_⟩ := stopped_spec hQ d
  obtain ⟨hr,hrp,_⟩ := stopped_spec hQ d.reverse
  obtain ⟨t,ht⟩ := hlp
  obtain ⟨s,hs⟩ := hrp
  change l++t=d at ht
  change r++s=d.reverse at hs
  have hback : s.reverse++r.reverse=d := by simpa using congrArg List.reverse hs
  have hdis : ∃ m, d=l++m++r.reverse := by
    rcases List.prefix_or_prefix_of_prefix (show l <+: d from ⟨t,ht⟩) (show s.reverse <+: d from ⟨_,hback⟩)
      with ⟨m,hm⟩ | ⟨v,hv⟩
    · exact ⟨m,by rw [hm,hback]⟩
    · cases v with
      | nil => exact ⟨[],by simpa [←hv] using hback.symm⟩
      | cons b v =>
        have he : r.reverse=b::(v++t) := by
          apply List.append_cancel_left (as:=s.reverse)
          rw [hback,←ht,←hv]
          simp
        have hp : s.reverse++[b] <+: l := ⟨v,by simpa using hv⟩
        have hk₁ := (mem_admissibleWords.mp (mem_admissibleWords_of_prefix hp hl)).2
        have hk₂ : K (b::(v++t))≤Q := by rw [←he,reverse_K]; exact (mem_admissibleWords.mp hr).2
        have he' : s.reverse++b::(v++t)=d := by rw [←he,hback]
        have hb : 0<b := hd b (by rw [←he']; simp)
        have hh := (shared_digit_bound s.reverse (v++t) hb).trans (Nat.mul_le_mul hk₁ hk₂)
        rw [he',←pow_two] at hh
        exact hlarge.not_ge hh |>.elim
  obtain ⟨m,hm⟩ := hdis
  refine ⟨m,hm,?_⟩
  cases m with
  | nil => exact Or.inl (by simp)
  | cons b w =>
    cases he : w.reverse with
    | nil =>
      have hh : w=[] := by simpa using congrArg List.reverse he
      exact Or.inl (by simp [hh])
    | cons c t =>
      have hh : w=t.reverse++[c] := by simpa using congrArg List.reverse he
      refine Or.inr ⟨b,t.reverse,c,by rw [hh],?_⟩
      have hev : d=(l++[b])++t.reverse++(c::r.reverse) := by simp [hm,hh,List.append_assoc]
      have hrev : d.reverse=(r++[c])++t++([b]++l.reverse) := by rw [hev]; simp [List.append_assoc]
      have hleft := cross hQ hd (b:=b) (show l++[b] <+: d from ⟨t.reverse++(c::r.reverse),by rw [hev]; simp⟩)
      have hright := cross hQ (d:=d.reverse) (b:=c) (fun a ha => hd a (List.mem_reverse.mp ha))
        (show r++[c] <+: d.reverse from ⟨t++([b]++l.reverse),by rw [hrev]; simp⟩)
      have hr' : K (c::r.reverse)=K (r++[c]) := by rw [←reverse_K (c::r.reverse)]; simp
      have hp := middle_product_le (l++[b]) t.reverse (c::r.reverse)
      rw [←hev,hr'] at hp
      have e := (Nat.mul_le_mul (Nat.mul_le_mul_right (K t.reverse) hleft) hright).trans hp
      change (Q+1)*K t.reverse*(Q+1)≤K d at e
      exact (show (Q+1)^2*K t.reverse=(Q+1)*K t.reverse*(Q+1) by ring).trans_le e

/-- Two crossing digits may remain outside the cuts. Each additional hit
forces a factor B in the intervening continuant. -/
theorem deep_count (d : List ℕ) (hd : ∀ a∈d,0<a) {Q B k : ℕ} (hQ : 1≤Q) (hB : 1≤B)
    (hsize : K d < (Q+1)^2*B^k) :
    digitCount d B ≤ digitCount (stopped Q d) B+digitCount (stopped Q d.reverse) B+k+2 := by
  let l := stopped Q d
  let r := stopped Q d.reverse
  obtain ⟨t,ht⟩ := (stopped_spec hQ d).2.1
  obtain ⟨u,hu⟩ := (stopped_spec hQ d.reverse).2.1
  change l++t=d at ht
  change r++u=d.reverse at hu
  have hr : u.reverse++r.reverse=d := by simpa using congrArg List.reverse hu
  change digitCount d B≤digitCount l B+digitCount r B+k+2
  rcases List.prefix_or_prefix_of_prefix (show l <+: d from ⟨t,ht⟩) (show u.reverse <+: d from ⟨_,hr⟩)
    with ⟨m,hm⟩ | ⟨m,hm⟩
  · have hsplit : d=l++m++r.reverse := by rw [hm,hr]
    cases m with
    | nil => rw [hsplit]; simp [count_append,count_reverse]; omega
    | cons b w =>
      cases he : w.reverse with
      | nil =>
        have hh : w=[] := by simpa using congrArg List.reverse he
        rw [hsplit,hh,count_append,count_append,count_reverse]
        simp only [digitCount]; split <;> omega
      | cons c v =>
        have hh : w=v.reverse++[c] := by simpa using congrArg List.reverse he
        have heq : d=(l++[b])++v.reverse++(c::r.reverse) := by simp [hsplit,hh,List.append_assoc]
        have hlpre : l++[b] <+: d := ⟨v.reverse++(c::r.reverse),by rw [heq]; simp⟩
        have hrev : d.reverse=(r++[c])++v++([b]++l.reverse) := by rw [heq]; simp [List.append_assoc]
        have hrpre : r++[c] <+: d.reverse := ⟨v++([b]++l.reverse),by rw [hrev]; simp⟩
        have hlk := cross hQ hd hlpre
        have hrk := cross hQ (d:=d.reverse) (fun a ha => hd a (List.mem_reverse.mp ha)) hrpre
        have hback : K (c::r.reverse)=K (r++[c]) := by rw [←reverse_K (c::r.reverse)]; simp
        have hmid : ∀ a∈v.reverse,0<a := fun a ha => hd a (by simp [heq,ha])
        have hbnd := middle_product_le (l++[b]) v.reverse (c::r.reverse)
        rw [←heq,hback] at hbnd
        have hv : digitCount v.reverse B < k := by
          by_contra! hk
          have x := (Nat.pow_le_pow_right hB hk).trans (digit_power_le _ hmid B)
          have ht := (Nat.mul_le_mul (Nat.mul_le_mul hlk x) hrk).trans hbnd
          change (Q+1)*B^k*(Q+1)≤K d at ht
          have he' : (Q+1)^2*B^k≤K d := (show (Q+1)^2*B^k=(Q+1)*B^k*(Q+1) by ring).trans_le ht
          exact hsize.not_ge he'
        rw [heq]
        simp only [count_append,digitCount,count_reverse] at hv ⊢
        split <;> split <;> omega
  · have hf : l=u.reverse++m := hm.symm
    rw [←hr,hf]
    simp only [count_append,count_reverse]
    omega

end
end Dedekind.GeneralExceedance
