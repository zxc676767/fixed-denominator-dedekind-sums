import Dedekind.Continuant

/-! # Exponential upper tail for the denominators of fixed-length cylinders -/

namespace Dedekind.Gauss
open Dedekind.Continuant

noncomputable section

private def digitMoment (b : ℕ) : ℝ := 1/((b:ℝ)*Real.sqrt b)

private def wordMoment (w : List ℕ) : ℝ := (w.map digitMoment).prod

private theorem digitMoment_nonneg (b : ℕ) : 0≤digitMoment b := by unfold digitMoment; positivity

private theorem digitMoment_difference (n : ℕ) :
    digitMoment (n+2) ≤ 2*(1/Real.sqrt (n+1:ℝ)-1/Real.sqrt (n+2:ℝ)) := by
  let x := Real.sqrt (n+1:ℝ)
  let y := Real.sqrt (n+2:ℝ)
  have hx : 0<x := by dsimp [x]; positivity
  have hy : 0<y := by dsimp [y]; positivity
  have hxy : x≤y := Real.sqrt_le_sqrt (by linarith)
  have hx2 : x^2=(n+1:ℝ) := Real.sq_sqrt (by positivity)
  have hy2 : y^2=(n+2:ℝ) := Real.sq_sqrt (by positivity)
  have hd : 1/x-1/y=1/(x*y*(x+y)) := by
    field_simp
    nlinarith [sq_nonneg x,sq_nonneg y]
  change digitMoment (n+2)≤2*(1/x-1/y)
  rw [hd]
  unfold digitMoment
  push_cast
  change 1/((n+2:ℝ)*y)≤2*(1/(x*y*(x+y)))
  rw [←hy2,mul_one_div]
  apply (div_le_div_iff₀ (by positivity : 0<y^2*y) (by positivity : 0<x*y*(x+y))).mpr
  have hprod : x*(x+y)≤y*(y+y) := mul_le_mul hxy (by linarith) (by positivity) hy.le
  calc
    1*(x*y*(x+y)) = (x*(x+y))*y := by ring
    _ ≤ (y*(y+y))*y := mul_le_mul_of_nonneg_right hprod hy.le
    _ = 2*(y^2*y) := by ring

private theorem partial_digitMoment (n : ℕ) :
    (∑ i∈Finset.range (n+1),digitMoment (i+1)) ≤ 3-2/Real.sqrt (n+1:ℝ) := by
  induction n with
  | zero => norm_num [digitMoment]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hd := digitMoment_difference n
    push_cast
    calc
      _ ≤ (3-2/Real.sqrt (n+1:ℝ))+2*(1/Real.sqrt (n+1:ℝ)-1/Real.sqrt (n+2:ℝ)) := add_le_add ih hd
      _ = _ := by rw [show (n:ℝ)+1+1=n+2 by ring]; ring

private theorem finite_digitMoment (A : Finset ℕ) : (∑ b∈A,digitMoment b) ≤ 3 := by
  let N := A.sup id
  have hsub : A⊆Finset.range (N+1+1) := by
    intro b hb
    have h : b≤N := Finset.le_sup (f:=id) hb
    exact Finset.mem_range.mpr (by omega)
  calc
    _ ≤ ∑ i∈Finset.range (N+1+1),digitMoment i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => digitMoment_nonneg i)
    _ = ∑ i∈Finset.range (N+1),digitMoment (i+1) := by
      rw [Finset.sum_range_succ']
      simp [digitMoment]
    _ ≤ 3-2/Real.sqrt (N+1:ℝ) := partial_digitMoment N
    _ ≤ 3 := sub_le_self _ (by positivity)

private theorem wordMoment_nonneg (w : List ℕ) : 0≤wordMoment w := by
  induction w with
  | nil => simp [wordMoment]
  | cons b w ih => exact mul_nonneg (digitMoment_nonneg b) ih

private theorem finite_wordMoment (m : ℕ) (S : Finset (List ℕ)) (hlen : ∀w∈S,w.length=m) :
    (∑ w∈S,wordMoment w) ≤ 3^m := by
  classical
  induction m generalizing S with
  | zero =>
    have hsub : S⊆{[]} := by
      intro w hw
      simpa only [Finset.mem_singleton] using List.length_eq_zero_iff.mp (hlen w hw)
    calc
      _ ≤ ∑ w∈({[]} : Finset (List ℕ)),wordMoment w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => wordMoment_nonneg w)
      _ = _ := by simp [wordMoment]
  | succ m ih =>
    let B := S.image (fun w => w.headD 0)
    let T := S.image List.tail
    let cons (z : ℕ × List ℕ) := z.1::z.2
    have hcons : Function.Injective cons := by rintro ⟨b,w⟩ ⟨c,t⟩ e; exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
    have hsub : S ⊆ (B.product T).image cons := by
      intro w hw
      cases w with
      | nil => simpa using hlen [] hw
      | cons b w =>
        exact Finset.mem_image.mpr ⟨(b,w),Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨b::w,hw,rfl⟩,Finset.mem_image.mpr ⟨b::w,hw,rfl⟩⟩,rfl⟩
    have hT : ∀w∈T,w.length=m := by
      rintro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      simp only [List.length_tail, hlen v hv, Nat.add_sub_cancel]
    calc
      _ ≤ ∑ w∈(B.product T).image cons,wordMoment w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => wordMoment_nonneg w)
      _ = ∑ z∈B.product T,digitMoment z.1*wordMoment z.2 := by
        rw [Finset.sum_image (fun _ _ _ _ e => hcons e)]
        rfl
      _ = (∑ b∈B,digitMoment b)*(∑ w∈T,wordMoment w) := by
        exact (Finset.sum_product' B T (fun b w => digitMoment b*wordMoment w)).trans
          (Finset.sum_mul_sum B T digitMoment wordMoment).symm
      _ ≤ 3*3^m := mul_le_mul (finite_digitMoment B) (ih T hT)
        (Finset.sum_nonneg (fun w _ => wordMoment_nonneg w)) (by norm_num)
      _ = _ := (pow_succ' _ _).symm

theorem digit_product_le_continuant (w : List ℕ) : w.prod ≤ K w := by
  induction w with
  | nil => simp [K,word]
  | cons b w ih =>
    have he : K [b]=b := by simp [K,word,step]
    have h := product_le_append [b] w
    rw [he] at h
    exact (Nat.mul_le_mul_left b ih).trans h

private theorem wordMoment_formula (w : List ℕ) :
    wordMoment w=1/((w.prod:ℝ)*Real.sqrt w.prod) := by
  induction w with
  | nil => simp [wordMoment]
  | cons b w ih =>
    change digitMoment b * wordMoment w = _
    rw [ih, List.prod_cons,Nat.cast_mul,Real.sqrt_mul (by positivity)]
    simp [digitMoment,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

private theorem scaled_cylinder_length (w : List ℕ) (hpos : ∀b∈w,0<b) (Q : ℝ)
    (hQ : 0<Q) (hk : Q<(K w:ℝ)) :
    (1/((K w:ℝ)*((K w:ℝ)+(word w 0 1:ℝ))))*Real.sqrt Q ≤ wordMoment w := by
  have hpN : 0<w.prod := List.prod_pos (fun b hb => hpos b hb)
  have hp : 0<(w.prod:ℝ) := by exact_mod_cast hpN
  have hK : 0<(K w:ℝ) := hQ.trans hk
  have hpK : (w.prod:ℝ)≤K w := by exact_mod_cast digit_product_le_continuant w
  have hprev : 0≤(word w 0 1:ℝ) := by positivity
  rw [wordMoment_formula, mul_comm, mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ Real.sqrt (K w)*(K w*Real.sqrt (K w)) := by
      gcongr
    _ = (K w:ℝ)*(K w:ℝ) := by
      calc
        _ = (K w:ℝ)*(Real.sqrt (K w))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hK.le]
    _ ≤ _ := by nlinarith [mul_nonneg hK.le hprev]

/-- The Lebesgue length of the positive, length-`m` continued-fraction
cylinders with denominator above `Q` is at most `3^m / sqrt Q`.
The finite family may be arbitrary and need not be prefix-complete. -/
theorem continuant_tail (S : Finset (List ℕ)) (m : ℕ) (Q : ℝ) (hQ : 0<Q)
    (hlen : ∀w∈S,w.length=m) (hpos : ∀w∈S,∀b∈w,0<b) (hk : ∀w∈S,Q<(K w:ℝ)) :
    (∑ w∈S, 1/((K w:ℝ)*((K w:ℝ)+(word w 0 1:ℝ)))) ≤ 3^m/Real.sqrt Q := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hQ)).mpr
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun w hw => scaled_cylinder_length w (hpos w hw) Q hQ (hk w hw))).trans
    (finite_wordMoment m S hlen)

abbrev TailWord (m : ℕ) (Q : ℝ) :=
  {w : List ℕ // w.length=m ∧ (∀b∈w,0<b) ∧ Q<(K w:ℝ)}

/-- The entire countable family is summable and inherits the finite bound. -/
theorem continuant_tail_full (m : ℕ) (Q : ℝ) (hQ : 0<Q) :
    let weight (w : TailWord m Q) := 1/((K w.val:ℝ)*((K w.val:ℝ)+(word w.val 0 1:ℝ)))
    Summable weight ∧ (∑' w,weight w) ≤ 3^m/Real.sqrt Q := by
  let weight (w : List ℕ) := 1/((K w:ℝ)*((K w:ℝ)+(word w 0 1:ℝ)))
  let f (w : TailWord m Q) := weight w.val
  have hsum (S : Finset (TailWord m Q)) : (∑ w∈S,f w) ≤ 3^m/Real.sqrt Q := by
    let e : TailWord m Q ↪ List ℕ := Function.Embedding.subtype _
    let A := S.map e
    have ha (w : List ℕ) (hw : w∈A) :
        w.length=m ∧ (∀b∈w,0<b) ∧ Q<(K w:ℝ) := by
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
      exact v.property
    calc
      _ = ∑ w∈A,weight w := (Finset.sum_map S e weight).symm
      _ ≤ _ := continuant_tail A m Q hQ (fun w hw => (ha w hw).1)
        (fun w hw => (ha w hw).2.1) (fun w hw => (ha w hw).2.2)
  have h : Summable f := summable_of_sum_le (fun w => by dsimp [f,weight]; positivity) hsum
  exact ⟨h,h.tsum_le_of_sum_le hsum⟩

end
end Dedekind.Gauss
