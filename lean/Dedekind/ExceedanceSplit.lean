import Dedekind.SevenEntireCountGeometry
import Dedekind.ExceedanceTree

/-! # A square-root cut for uniform moments of the full Euclidean expansion -/

open Finset
open scoped Classical

namespace Dedekind.ExceedanceTree

open Continuant SevenOppositeMoments SevenEntire
noncomputable section

theorem length_growth (w : List ℕ) (hw : ∀ b∈w, 0<b) : 2^(w.length/2) ≤ K w := by
  match w with
  | [] => simp [K,word]
  | [a] => simpa [K,word,step] using hw a (by simp)
  | a::b::v =>
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    have ht := length_growth v (fun c hc => hw c (by simp [hc]))
    have htwo : 2 ≤ K [a,b] := by
      have h : K [a,b]=a*b+1 := by simp [K,word,step,Matrix.mul_apply,Fin.sum_univ_two]
      rw [h]
      have := Nat.mul_pos ha hb
      omega
    have hlen : (a::b::v).length/2 = v.length/2+1 := by simp; omega
    rw [hlen,pow_succ']
    exact (Nat.mul_le_mul htwo ht).trans (product_le_append [a,b] v)
termination_by w.length

theorem length_seven {w : List ℕ} {n : ℕ} (hw : ∀ b∈w, 0<b) (hk : K w ≤ 7^n) :
    w.length ≤ 6*n+1 := by
  have h := (length_growth w hw).trans (hk.trans (show 7^n ≤ 2^(3*n) by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _))
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  omega

/-- At the square-root scale every digit after the first one crossing the
cut belongs to the reverse stopped prefix. -/
theorem square_cut_count (d : List ℕ) (hd : ∀ b∈d, 0<b) (B : ℕ) :
    let Q := (K d).sqrt
    digitCount d B ≤ digitCount (stopped Q d) B + digitCount (stopped Q d.reverse) B + 1 := by
  let Q := (K d).sqrt
  have hQ : 1≤Q := Nat.le_sqrt.mpr (by simpa using K_pos_of_digits d hd)
  let l := stopped Q d
  let r := stopped Q d.reverse
  obtain ⟨hl,hlp,hmax⟩ := stopped_spec hQ d
  obtain ⟨_,_,hrmax⟩ := stopped_spec hQ d.reverse
  obtain ⟨t,ht⟩ := hlp
  change l++t=d at ht
  change digitCount d B ≤ digitCount l B + digitCount r B + 1
  cases t with
  | nil => simp only [List.append_nil] at ht; rw [← ht]; omega
  | cons b s =>
    have hh : l++[b] <+: d := ⟨s,by simpa using ht⟩
    have hcross : Q<K (l++[b]) := by
      by_contra! he
      have had := mem_admissibleWords.mpr ⟨fun c hc => hd c (hh.mem hc),he⟩
      have hh' := (hmax _ had hh).length_le
      change (l++[b]).length ≤ l.length at hh'
      simp at hh'
    have hsmall : K s≤Q := by
      by_contra! h
      have hbig := Nat.mul_le_mul hcross h
      have hp : K (l++[b])*K s ≤ K d := by simpa [← ht] using product_le_append (l++[b]) s
      exact (Nat.lt_succ_sqrt (K d)).not_ge (hbig.trans hp)
    have hpre : s.reverse <+: d.reverse := by
      rw [←ht,List.reverse_append,List.reverse_cons,List.append_assoc]
      exact List.prefix_append ..
    have had : s.reverse ∈ admissibleWords Q := mem_admissibleWords.mpr
      ⟨fun c hc => hd c (by rw [←ht]; simp [List.mem_reverse.mp hc]), by rwa [reverse_K]⟩
    obtain ⟨v,hv⟩ := hrmax s.reverse had hpre
    change s.reverse++v = r at hv
    have hcount : digitCount s B ≤ digitCount r B := by
      rw [← hv,count_append,count_reverse]; omega
    rw [←ht,count_append]
    simp only [digitCount]
    split <;> omega

/-- A positive cylinder with continuant at most sqrt(q) has a Lebesgue
length large enough to absorb the one-cylinder reduced-grid error. -/
theorem cylinder_grid_domination {q : ℕ} (hq : 2≤q) {w : List ℕ} (hw : ∀ b∈w,0<b)
    (hk : K w ≤ q.sqrt) :
    ((wordSample q w).card:ℝ)/(units q).card ≤
      (1+6*(4:ℝ)^q.primeFactors.card)*wordMass 0 w := by
  have hK : (0:ℝ)<K w := Nat.cast_pos.mpr (K_pos_of_digits w hw)
  have hq' : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hsq : (K w:ℝ)*K w ≤ q := by exact_mod_cast Nat.le_sqrt.mp hk
  have hprev : word w 0 1 ≤ K w := by
    have he : K (w++[1])=K w+word w 0 1 := by
      simp [K,word_append,word,step,Matrix.mul_apply,Fin.sum_univ_two]
    have := K_append_digit_le w 1 hw
    omega
  have hp : (word w 0 1:ℝ)≤K w := by exact_mod_cast hprev
  have hmass : 1/(2*(q:ℝ)) ≤ wordMass 0 w := by
    rw [wordMass_zero,wordEndpoints_length w hw]
    apply one_div_le_one_div_of_le (mul_pos hK (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hp hK.le]
  have h := (le_abs_self _).trans (wordSample_mass_error hq w hw)
  change (wordSample q w).card/(units q).card - wordLengthMass w ≤ _ at h
  have hm : wordLengthMass w=wordMass 0 w := (wordMass_zero w).symm
  rw [hm] at h
  have hx := mul_le_mul_of_nonneg_left hmass (show 0≤6*(4:ℝ)^q.primeFactors.card by positivity)
  have he : 6*(4:ℝ)^q.primeFactors.card * (1/(2*(q:ℝ))) = 3*(4:ℝ)^q.primeFactors.card/q := by ring
  rw [he] at hx
  linarith

end
end Dedekind.ExceedanceTree
