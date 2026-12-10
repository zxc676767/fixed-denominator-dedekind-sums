import Dedekind.SiftedInterval

/-! # Elementary orthogonal sieve functions on an interval of integers -/

open Finset
namespace Dedekind.Sifted
noncomputable section

def localValue (p n : ℕ) : ℝ := if p∣n then -1 else atom p
def character (S : Finset ℕ) (n : ℕ) := ∏ p∈S,localValue p n

theorem char_on_unit {q a : ℕ} (ha : a.Coprime q) {S : Finset ℕ} (hS : S⊆q.primeFactors) :
    character S a=gain S := by
  apply prod_congr rfl
  intro p hp
  rw [localValue,if_neg]
  intro h
  have h1 := Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors (hS hp))
  rw [ha.gcd_eq_one] at h1
  exact (Nat.prime_of_mem_primeFactors (hS hp)).ne_one (Nat.dvd_one.mp h1)

private def masked (S : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) : ℝ := if p∈S then f p else 1

private theorem lifted {S U : Finset ℕ} (hs : S⊆U) (f : ℕ → ℝ) :
    (∏ p∈U,masked S f p) = ∏ p∈S,f p := by
  simp [masked,prod_ite_mem,Finset.inter_eq_right.mpr hs]

private theorem triple (U : Finset ℕ) (hU : ∀ p∈U,Nat.Prime p) :
    (∏ _p∈U,(3:ℝ)) ≤ 3*number U := by
  have h : (∏ _p∈U,(3:ℝ)) ≤ ∏ p∈U,((if p=2 then (3:ℝ) else 1)*(p:ℝ)) := by
    apply prod_le_prod (fun _ _ => by norm_num)
    intro p hp
    by_cases h2 : p=2
    · norm_num [h2]
    · rw [if_neg h2,one_mul]
      exact_mod_cast (show 3≤p by have := (hU p hp).two_le; omega)
  rw [prod_mul_distrib,Finset.prod_ite_eq',←Nat.cast_prod] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  split <;> norm_num

theorem number_union_le (S T : Finset ℕ) (hS : ∀ p∈S,Nat.Prime p) :
    number (S∪T)≤number S*number T := by
  have h := Finset.prod_union_inter (s₁:=S) (s₂:=T) (f:=fun b : ℕ => b)
  have hp := num_pos (P:=S∩T) (fun _ h => hS _ (mem_inter.mp h).1)
  exact (Nat.le_mul_of_pos_right _ hp).trans_eq h

theorem orthogonal_interval (A H : ℕ) (S T : Finset ℕ) (hU : ∀ p∈S∪T,Nat.Prime p) :
    |(∑ n∈Ioc A (A+H),character S n*character T n)-
      (H:ℝ)*(if S=T then gain S else 0)| ≤ 6*(number S:ℝ)*number T := by
  let U := S∪T
  let u (p : ℕ) := masked S atom p*masked T atom p
  let v (p : ℕ) := masked S (fun _ => -1) p*masked T (fun _ => -1) p
  let b (p : ℕ) := v p-u p
  have hp₁ (p : ℕ) (hp : p∈U) : (1:ℝ)<p := by exact_mod_cast (hU p hp).one_lt
  have hm (n : ℕ) : (∏ p∈U,(u p+b p*divisible p n))=character S n*character T n := by
    unfold character
    rw [←lifted (U:=U) (S:=S) subset_union_left (fun p => localValue p n),
      ←lifted (U:=U) (S:=T) subset_union_right (fun p => localValue p n),←prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    by_cases hs : p∈S <;> by_cases ht : p∈T <;> by_cases hn : p∣n <;>
      simp [u,b,v,masked,divisible,localValue,hs,ht,hn]
  have hc (p : ℕ) (hp : p∈U) : atom p+(-1-atom p)/p=0 ∧
      atom p*atom p+(1-atom p*atom p)/p=atom p := by
    have h := hp₁ p hp
    constructor <;> unfold atom <;> field_simp [(sub_pos.mpr h).ne',(zero_lt_one.trans h).ne'] <;> ring
  have hmean : (∏ p∈U,(u p+b p/p))=(if S=T then gain S else 0) := by
    by_cases he : S=T
    · subst T
      rw [if_pos rfl]
      have hUS : U=S := union_idempotent _
      rw [hUS]
      apply prod_congr rfl
      intro p hp
      simpa [u,b,v,masked,hp] using (hc p (hUS.symm ▸ hp)).2
    · rw [if_neg he]
      have hn : ∃ p, (p∈S ∧ p∉T) ∨ (p∈T ∧ p∉S) := by
        by_contra! hf
        exact he (Finset.ext fun p => ⟨(hf p).1,(hf p).2⟩)
      obtain ⟨p,hp⟩ := hn
      rcases hp with ⟨hs,ht⟩ | ⟨ht,hs⟩
      · have hu : p∈U := mem_union_left _ hs
        apply prod_eq_zero hu
        simpa [u,b,v,masked,hs,ht] using (hc p hu).1
      · have hu : p∈U := mem_union_right _ ht
        apply prod_eq_zero hu
        simpa [u,b,v,masked,hs,ht] using (hc p hu).1
  have ht (p : ℕ) (hp : p∈U) : |u p|+|b p|≤3 := by
    have ha : atom p∈Set.Icc (0:ℝ) 1 := by
      have h : (2:ℝ)≤p := by exact_mod_cast (hU p hp).two_le
      exact ⟨div_nonneg zero_le_one (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
    have hmask (C : Finset ℕ) : masked C atom p∈Set.Icc (0:ℝ) 1 := by
      by_cases hh : p∈C <;> simp_all [masked]
    have hu : |u p|≤1 := by
      rw [abs_of_nonneg (mul_nonneg (hmask S).1 (hmask T).1)]
      exact (mul_le_of_le_one_right (hmask S).1 (hmask T).2).trans (hmask S).2
    have hv : |v p|≤1 := by
      by_cases hs : p∈S <;> by_cases ht : p∈T <;> norm_num [v,masked,hs,ht]
    have he : |b p|≤|v p|+|u p| := abs_sub ..
    linarith
  have hbound := interval_product A H U hU u b
  simp_rw [hm,hmean] at hbound
  have hprod := prod_le_prod (fun p _ => add_nonneg (abs_nonneg (u p)) (abs_nonneg (b p))) ht
  have hnum : (number U:ℝ)≤(number S:ℝ)*number T := by
    exact_mod_cast number_union_le S T (fun p hp => hU p (mem_union_left _ hp))
  calc
    _ ≤ _ := hbound
    _ ≤ 2*(3*number U) := mul_le_mul_of_nonneg_left (hprod.trans (triple U hU)) (by norm_num)
    _ ≤ _ := by linarith

end
end Dedekind.Sifted
