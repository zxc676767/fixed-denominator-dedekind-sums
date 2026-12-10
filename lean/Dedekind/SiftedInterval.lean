import Dedekind.SiftedEuler

/-! # Uniform interval averages of products of local divisibility tests -/
open Finset
namespace Dedekind.Sifted
noncomputable section

def divisible (d n : ℕ) : ℝ := if d∣n then 1 else 0

private theorem prefix_count (d x : ℕ) :
    (∑ n∈Ioc 0 x,divisible d n)=((x/d:ℕ):ℝ) := by
  simp [divisible,Nat.Ioc_filter_dvd_card_eq_div]

theorem interval_divisible (A H d : ℕ) (hd : 0<d) :
    |(∑ n∈Ioc A (A+H),divisible d n)-(H:ℝ)/d|≤2 := by
  have hdis : Disjoint (Ioc 0 A) (Ioc A (A+H)) := by
    apply disjoint_left.mpr
    exact fun _ ha hb => (not_lt.mpr (mem_Ioc.mp ha).2) (mem_Ioc.mp hb).1
  have h := sum_union (f:=divisible d) hdis
  rw [Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _),prefix_count,prefix_count] at h
  have he (x : ℕ) : (x/d:ℕ)≤(x:ℝ)/d ∧ (x:ℝ)/d≤(x/d:ℕ)+1 := by
    have hp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
    constructor
    · apply (le_div_iff₀ hp).mpr
      exact_mod_cast Nat.div_mul_le_self x d
    · apply (div_le_iff₀ hp).mpr
      exact_mod_cast (Nat.lt_mul_div_succ x hd).le.trans_eq (Nat.mul_comm _ _)
  have htotal := he (A+H)
  rw [Nat.cast_add,add_div] at htotal
  exact abs_le.mpr ⟨by linarith [(he A).1],by linarith [(he A).2]⟩

private theorem divisible_prod (S : Finset ℕ) (hS : ∀ p∈S,Nat.Prime p) (n : ℕ) :
    (∏ p∈S,divisible p n)=divisible (number S) n := by
  by_cases h : number S∣n
  · have ht := (number_dvd_iff hS n).mp h
    simp [divisible,h,prod_eq_one (fun p hp => if_pos (ht p hp))]
  · have he : ¬∀ p∈S, p∣n := fun hh => h ((number_dvd_iff hS n).2 hh)
    push_neg at he
    obtain ⟨p,hp,hpn⟩ := he
    change (∏ p∈S,divisible p n)=(if number S∣n then 1 else 0)
    rw [if_neg h]
    exact prod_eq_zero hp (if_neg hpn)

def coeff (P : Finset ℕ) (u v : ℕ → ℝ) (S : Finset ℕ) :=
  (∏ p∈S,v p)*∏ p∈P\S,u p

private theorem expand (P : Finset ℕ) (hP : ∀ p∈P,Nat.Prime p) (u v : ℕ → ℝ) (n : ℕ) :
    (∏ p∈P,(u p+v p*divisible p n)) =
      ∑ S∈P.powerset,coeff P u v S*divisible (number S) n := by
  rw [show (∏ p∈P,(u p+v p*divisible p n)) =
    ∏ p∈P,(v p*divisible p n+u p) from prod_congr rfl (fun _ _ => add_comm ..),prod_add]
  apply sum_congr rfl
  intro S hS
  rw [prod_mul_distrib,divisible_prod S (fun p hp => hP p (mem_powerset.mp hS hp))]
  unfold coeff
  ring

private theorem expand_mean (P : Finset ℕ) (u v : ℕ → ℝ) :
    (∏ p∈P,(u p+v p/p))=∑ S∈P.powerset,coeff P u v S/(number S:ℝ) := by
  rw [show (∏ p∈P,(u p+v p/p)) =∏ p∈P,(v p/p+u p) from prod_congr rfl (fun _ _ => add_comm ..),prod_add]
  apply sum_congr rfl
  intro S _
  rw [coeff,prod_div_distrib,number,Nat.cast_prod]
  ring

theorem interval_product (A H : ℕ) (P : Finset ℕ) (hP : ∀ p∈P,Nat.Prime p) (u v : ℕ → ℝ) :
    |(∑ n∈Ioc A (A+H), ∏ p∈P,(u p+v p*divisible p n))-
        (H:ℝ)*(∏ p∈P,(u p+v p/p))| ≤ 2*∏ p∈P,(|u p|+|v p|) := by
  simp_rw [expand P hP u v]
  rw [sum_comm,expand_mean,mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ S∈P.powerset,|((∑ n∈Ioc A (A+H),coeff P u v S*divisible (number S) n))-
        H*(coeff P u v S/number S)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ S∈P.powerset,2*|coeff P u v S| := by
      apply sum_le_sum
      intro S hS
      rw [←mul_sum,show (H:ℝ)*(coeff P u v S/number S)=coeff P u v S*(H/number S) by ring,
        ←mul_sub,abs_mul,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (interval_divisible _ _ _ (num_pos (fun p hp => hP p (mem_powerset.mp hS hp)))) (abs_nonneg _)
    _ = _ := by
      rw [←mul_sum]
      congr 1
      rw [show (∏ p∈P,(|u p|+|v p|))=∏ p∈P,(|v p|+|u p|) from prod_congr rfl (fun _ _ => add_comm ..),prod_add]
      apply sum_congr rfl
      intro S _
      simp [coeff,abs_mul,Finset.abs_prod]

end
end Dedekind.Sifted
