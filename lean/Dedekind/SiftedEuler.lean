import Dedekind.ReducedGrid

/-! # A truncated Euler product for every modulus, using elementary divisor counts -/
open Finset Filter
open scoped BigOperators Topology
namespace Dedekind.Sifted
noncomputable section

def number (S : Finset ℕ) : ℕ := ∏ p∈S,p
def atom (p : ℕ) : ℝ := 1/((p:ℝ)-1)
def gain (S : Finset ℕ) : ℝ := ∏ p∈S,atom p
def full (P : Finset ℕ) : ℝ := ∑ S∈P.powerset,gain S
def family (P : Finset ℕ) (D : ℕ) := P.powerset.filter (fun S => number S≤D)
def denom (P : Finset ℕ) (D : ℕ) : ℝ := ∑ S∈family P D,gain S

theorem num_pos {P : Finset ℕ} (hp : ∀ p∈P, Nat.Prime p) : 0<number P :=
  prod_pos fun p h => (hp p h).pos

theorem gain_nonneg {P : Finset ℕ} (hp : ∀ p∈P, Nat.Prime p) : 0≤gain P := by
  apply prod_nonneg
  intro p h
  have hp' : (1:ℝ)<p := by exact_mod_cast (hp p h).one_lt
  exact div_nonneg zero_le_one (by linarith)

theorem number_dvd_iff {P : Finset ℕ} (hp : ∀ p∈P, Nat.Prime p) (n : ℕ) :
    number P∣n ↔ ∀ p∈P,p∣n := by
  constructor
  · exact fun h p ht => (Finset.dvd_prod_of_mem (fun b : ℕ => b) ht).trans h
  · intro h
    induction P using Finset.induction_on with
    | empty => simp [number]
    | @insert p S hps ih =>
      have hS : ∀ b∈S, Nat.Prime b := fun b hb => hp b (mem_insert_of_mem hb)
      have h' := ih hS (fun b hb => h b (mem_insert_of_mem hb))
      have hcop : Nat.Coprime p (number S) := by
        apply (hp p (by simp)).coprime_iff_not_dvd.mpr
        intro hd
        obtain ⟨b,hb,hpb⟩ := ((hp p (by simp)).prime.dvd_finset_prod_iff (fun b : ℕ => b)).mp hd
        exact hps (((Nat.dvd_prime (hS b hb)).mp hpb).resolve_left (hp p (by simp)).ne_one ▸ hb)
      simpa [number,hps] using hcop.mul_dvd_of_dvd_of_dvd (h p (by simp)) h'

theorem sum_log_primes_le {q : ℕ} (hq : 0<q) {S : Finset ℕ} (hs : S⊆q.primeFactors) :
    (∑ p∈S,Real.log p)≤Real.log q := by
  have h := sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => Real.log_natCast_nonneg p)
  apply h.trans
  rw [←Real.log_prod _ _ (fun p hp => Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'),←Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr (num_pos (fun _ hp => Nat.prime_of_mem_primeFactors hp)))
    (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd _)))

/-- Rounding `X/p` down costs at most `log q` across the prime divisors of q.
The remaining logarithms can each be charged to one of the integers 1,…,X. -/
theorem prime_log_mean (q X : ℕ) (hq : 0<q) (hX : 0<X) :
    (∑ p∈q.primeFactors,Real.log p/p) ≤ Real.log X+Real.log q/X := by
  let C (p : ℕ) := (X/p:ℕ)
  have hround (p : ℕ) (hp : p∈q.primeFactors) :
      (X:ℝ)/p*Real.log p ≤ (C p:ℝ)*Real.log p+Real.log p := by
    have hpp := Nat.pos_of_mem_primeFactors hp
    have hx : (X:ℝ)/p≤(C p:ℝ)+1 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hpp)]
      exact_mod_cast (Nat.lt_mul_div_succ X hpp).le.trans_eq (Nat.mul_comm _ _)
    linarith only [mul_le_mul_of_nonneg_right hx (Real.log_natCast_nonneg p)]
  have hcnt (p : ℕ) : (∑ a∈Ioc 0 X,if p∣a then Real.log p else 0)=(C p:ℝ)*Real.log p := by
    rw [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
  have hsmall : (∑ p∈q.primeFactors,(C p:ℝ)*Real.log p) ≤ (X:ℝ)*Real.log X := by
    simp_rw [←hcnt]
    rw [sum_comm]
    calc
      _ ≤ ∑ a∈Ioc 0 X,Real.log a := by
        apply sum_le_sum
        intro a ha
        rw [←sum_filter]
        apply sum_log_primes_le (mem_Ioc.mp ha).1
        intro p hp
        obtain ⟨hpq,hpa⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpq,hpa,(mem_Ioc.mp ha).1.ne'⟩
      _ ≤ ∑ _a∈Ioc 0 X,Real.log X := sum_le_sum (fun a ha => Real.log_le_log
        (Nat.cast_pos.mpr (mem_Ioc.mp ha).1) (Nat.cast_le.mpr (mem_Ioc.mp ha).2))
      _ = _ := by simp
  have ha := sum_le_sum hround
  rw [sum_add_distrib] at ha
  have he : (X:ℝ)*(∑ p∈q.primeFactors,Real.log p/p)=∑ p∈q.primeFactors,(X:ℝ)/p*Real.log p := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have hpos : 0<(X:ℝ) := Nat.cast_pos.mpr hX
  rw [←mul_le_mul_iff_right₀ hpos,he,mul_add,mul_div_cancel₀ _ hpos.ne']
  exact ha.trans (add_le_add hsmall (sum_log_primes_le hq Subset.rfl))

theorem full_prod (P : Finset ℕ) : full P=∏ p∈P,(1+atom p) := (prod_one_add P).symm

theorem full_totient {q : ℕ} (hq : 0<q) : full q.primeFactors=(q:ℝ)/q.totient := by
  have hφ : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hcast : (q.totient:ℝ)*(∏ p∈q.primeFactors,(p:ℝ))=
      (q:ℝ)*∏ p∈q.primeFactors,((p-1:ℕ):ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) (Nat.totient_mul_prod_primeFactors q)
  have hden : (∏ p∈q.primeFactors,((p-1:ℕ):ℝ))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro p hp
    exact Nat.cast_ne_zero.mpr (by have := (Nat.prime_of_mem_primeFactors hp).one_lt; omega)
  rw [full_prod]
  have he : (∏ p∈q.primeFactors,(1+atom p))=
      (∏ p∈q.primeFactors,(p:ℝ))/(∏ p∈q.primeFactors,((p-1:ℕ):ℝ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hlt : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp),Nat.cast_one,atom]
    field_simp [(sub_pos.mpr hlt).ne']
    ring
  rw [he,div_eq_div_iff hden hφ.ne']
  linarith only [hcast]

end
end Dedekind.Sifted
