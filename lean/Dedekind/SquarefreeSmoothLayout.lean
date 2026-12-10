import Dedekind.SquarefreePowerBlocks
import Dedekind.DeepLiftCRT

/-! # Decomposing an actual smooth modulus into shallow blocks and one deep coarse factor -/

open Finset
open scoped Classical

namespace Dedekind.SmoothLayout

noncomputable section

def deepSet (L q : ℕ) := q.primeFactors.filter (fun p => 8*L≤q.factorization p)
def shallowSet (L q : ℕ) := q.primeFactors.filter (fun p => ¬8*L≤q.factorization p)
abbrev DeepPrime (L q : ℕ) := ↥(deepSet L q)
abbrev base {L q : ℕ} (i : DeepPrime L q) : ℕ := i.val
abbrev exponent {L q : ℕ} (i : DeepPrime L q) := q.factorization i.val
abbrev full (L q : ℕ) := DeepLift.modulus (base (L:=L) (q:=q)) exponent
abbrev coarse (L q : ℕ) := DeepLift.modulus (base (L:=L) (q:=q)) (fun i => exponent i/L)
def shallow (L q : ℕ) := ∏ p∈shallowSet L q,p^q.factorization p

theorem prime_base {L q : ℕ} (i : DeepPrime L q) : (base i).Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp i.property).1

theorem deep_exponent {L q : ℕ} (i : DeepPrime L q) : 8*L≤exponent i := (mem_filter.mp i.property).2

theorem full_pos (L q : ℕ) : 0<full L q := prod_pos (fun i _ => pow_pos (prime_base i).pos _)

theorem coarse_pos (L q : ℕ) : 0<coarse L q := prod_pos (fun i _ => pow_pos (prime_base i).pos _)

theorem shallow_pos (L q : ℕ) : 0<shallow L q := prod_pos (fun _ h => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos _)

theorem split_eq {q : ℕ} (L : ℕ) (hq : 0<q) : shallow L q*full L q=q := by
  have hqf := Nat.factorization_prod_pow_eq_self hq.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hqf
  rw [mul_comm]
  calc
    _ = (∏ p∈deepSet L q,p^q.factorization p)*(∏ p∈shallowSet L q,p^q.factorization p) := by
      simp [full,DeepLift.modulus,base,exponent,shallow]
    _ = _ := (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => 8*L≤q.factorization p) _).trans hqf

theorem shallow_coprime (L q : ℕ) : (shallow L q).Coprime (full L q) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  apply Nat.coprime_pow_primes _ _ hp' (prime_base i)
  rintro rfl
  exact (mem_filter.mp hp).2 (deep_exponent i)

theorem shallow_bounded (L q : ℕ) : SquarefreeBlocks.bounded (8*L) (shallow L q) := by
  intro p
  rw [shallow,Nat.factorization_prod_apply (S:=shallowSet L q) (g:=fun t => t^q.factorization t)
    (fun t ht => (pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).pos _).ne')]
  calc
    _ = ∑ t∈shallowSet L q,if t=p then q.factorization p else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1).factorization_pow,Finsupp.single_apply]
      split_ifs with h <;> simp_all
    _ = (if p∈shallowSet L q then q.factorization p else 0) := by simp
    _ ≤ _ := by split_ifs with hp <;> first | exact (not_le.mp (mem_filter.mp hp).2).le | exact Nat.zero_le _

theorem coarse_dvd (L q : ℕ) : coarse L q∣full L q :=
  DeepLift.modulus_dvd _ (fun _ => Nat.div_le_self ..)

theorem coarse_fourth {L q H : ℕ} (hL : 0<L) (hq : 0<q) (hsize : q^4≤H^L) : (coarse L q)^4≤H := by
  have hp : (coarse L q)^L≤full L q := by
    rw [coarse,DeepLift.modulus,←prod_pow]
    exact prod_le_prod' (fun i _ => by rw [←pow_mul]; exact Nat.pow_le_pow_right (prime_base i).pos (Nat.div_mul_le_self ..))
  have hf : full L q≤q := (Nat.le_mul_of_pos_left (full L q) (shallow_pos L q)).trans_eq (split_eq L hq)
  apply (Nat.pow_le_pow_iff_left hL.ne').mp
  rw [←pow_mul,Nat.mul_comm 4 L,pow_mul]
  exact (Nat.pow_le_pow_left (hp.trans hf) 4).trans hsize

/-- Every integer denominator obeying the stated inequalities admits the blocks.
The only discarded shallow factors divide powers of two and three, whereas the
deep factors retain their full exponents before passing to the coarse modulus. -/
theorem actual {q H L : ℕ} (hq : 0<q) (hL : 0<L) (hsize : q^4≤H^L)
    (hsmall : ∀ p∈q.primeFactors,p^(32*L)≤H) :
    ∃ D : Fin L→ℕ, (∀ i,0<D i) ∧ (Pairwise fun i j => (D i).Coprime (D j)) ∧
      ((∏ i,D i)*full L q∣q) ∧ q≤6^(8*L)*((∏ i,D i)*full L q) ∧
      ((∏ i,D i).Coprime (full L q)) ∧ (∀ i,SquarefreeBlocks.bounded (8*L) (D i)) ∧
      (∀ i,Nat.Coprime 2 (D i)) ∧ (∀ i,Nat.Coprime 3 (D i)) ∧
      (∀ i j,D i*D j≤H) ∧ (∀ i,D i*coarse L q≤H) ∧ coarse L q≤H := by
  have hs := shallow_pos L q
  have hf := full_pos L q
  have he := split_eq L hq
  obtain ⟨s,hsd,h6,hbudget⟩ := SquarefreeBlocks.clean_factor hs (by decide : 0<6) (shallow_bounded L q)
  have hsdq : s∣q := he ▸ hsd.trans (dvd_mul_right _ _)
  have hsp := Nat.pos_of_dvd_of_pos hsd hs
  have hb := SquarefreeBlocks.bounded_of_dvd hs.ne' hsd (shallow_bounded L q)
  have hsm (p : ℕ) (hp : p∈s.primeFactors) : (p^s.factorization p)^4≤H := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by have hh := hb p; omega : s.factorization p*4≤32*L)).trans
      (hsmall p (Nat.primeFactors_mono hsdq hq.ne' hp))
  obtain ⟨D,hDp,hcop,hprod,hpair,hd⟩ := SquarefreeBlocks.split_prime_powers s H L hsp hL
    ((Nat.pow_le_pow_left (Nat.le_of_dvd hq hsdq) 4).trans hsize) hsm
  have hX4 := coarse_fourth hL hq hsize
  have hXp := coarse_pos L q
  have hX2 : (coarse L q)^2≤H := (Nat.pow_le_pow_right hXp (by decide : 2≤4)).trans hX4
  have hX : coarse L q≤H := by simpa only [pow_one] using (Nat.pow_le_pow_right hXp (by decide : 1≤4)).trans hX4
  refine ⟨D,hDp,hcop,?_,?_,?_,fun i => SquarefreeBlocks.bounded_of_dvd hsp.ne' (hd i) hb,
    fun i => (h6.symm.coprime_dvd_left (by decide : 2∣6)).coprime_dvd_right (hd i),
    fun i => (h6.symm.coprime_dvd_left (by decide : 3∣6)).coprime_dvd_right (hd i),hpair,?_,hX⟩
  · rw [hprod]; exact (Nat.mul_dvd_mul_right hsd (full L q)).trans he.dvd
  · rw [hprod]
    calc
      q = shallow L q*full L q := he.symm
      _ ≤ (s*6^(8*L))*full L q := Nat.mul_le_mul_right _ hbudget
      _ = _ := by ring
  · rw [hprod]; exact (shallow_coprime L q).coprime_dvd_left hsd
  · intro i
    rcases le_total (D i) (coarse L q) with h|h
    · exact (Nat.mul_le_mul_right _ h).trans (by simpa [pow_two] using hX2)
    · exact (Nat.mul_le_mul_left _ h).trans (hpair i i)

end
end Dedekind.SmoothLayout
