import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Packing the prime divisors of a smooth squarefree modulus -/

open Finset
open scoped Classical

namespace Dedekind.SquarefreeBlocks
noncomputable section

/-- The product of the factors placed in slot `i`, with value one in an empty slot. -/
def load {r : ℕ} (s : Finset ℕ) (color : ℕ → Fin r) (i : Fin r) : ℕ :=
  ∏ p ∈ s, if color p=i then p else 1

theorem load_eq_filter {r : ℕ} (s : Finset ℕ) (color : ℕ → Fin r) (i : Fin r) :
    load s color i=∏ p ∈ s.filter (fun p => color p=i),p :=
  (Finset.prod_filter ..).symm

theorem prod_load {r : ℕ} (s : Finset ℕ) (color : ℕ → Fin r) :
    ∏ i,load s color i=∏ p∈s,p := by
  simp_rw [load_eq_filter]
  exact Finset.prod_fiberwise s color id

/-- Adding the next factor to a least-loaded slot keeps every load below
the geometric mean times the largest allowed factor. The power form is exact. -/
theorem greedy {r P : ℕ} (hr : 0<r) (hP : 0<P) (s : Finset ℕ) :
    (∀ p∈s, 0<p ∧ p≤P) → ∃ color : ℕ → Fin r,
      ∀ i,(load s color i)^r≤(∏ p∈s,p)*P^r := by
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => ⟨0,hr⟩,fun _ => ?_⟩
    simpa [load] using (pow_pos hP r : 0<P^r)
  | @insert p s hp ih =>
    intro h
    obtain ⟨f,hf⟩ := ih (fun u hu => h u (mem_insert_of_mem hu))
    have hpx := h p (mem_insert_self ..)
    obtain ⟨i,_,hi⟩ := univ.exists_min_image (load s f) univ_nonempty
    have hmin : (load s f i)^r≤∏ u∈s,u := by
      calc
        _ = ∏ _j : Fin r,load s f i := by simp
        _ ≤ ∏ j,load s f j := prod_le_prod' (fun j _ => hi j (mem_univ j))
        _ = _ := prod_load s f
    let g := Function.update f p i
    have hold (j : Fin r) : load s g j=load s f j := by
      apply prod_congr rfl
      intro u hu
      have hup : u≠p := fun he => hp (he ▸ hu)
      simp [g,Function.update_of_ne hup]
    have hadd (j : Fin r) :
        load (insert p s) g j=(if i=j then p else 1)*load s f j := by
      rw [←hold j]
      simp [load,g,hp]
    have hmono : (∏ u∈s,u)*P^r≤(∏ u∈insert p s,u)*P^r := by
      rw [prod_insert hp]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hpx.1)
    refine ⟨g,fun j => ?_⟩
    rw [hadd]
    apply le_trans _ hmono
    by_cases hij : i=j
    · subst j
      simp only [mul_pow]
      calc
        _ ≤ P^r*(∏ u∈s,u) := Nat.mul_le_mul (Nat.pow_le_pow_left hpx.2 _) hmin
        _ = _ := mul_comm ..
    · simpa [hij] using hf j

theorem coprime_load {r : ℕ} (s : Finset ℕ)
    (hc : ∀ p∈s,∀ u∈s,p≠u → p.Coprime u)
    (color : ℕ→Fin r) : Pairwise fun i j => (load s color i).Coprime (load s color j) := by
  intro i j hij
  simp only [load_eq_filter,Nat.coprime_prod_left_iff,Nat.coprime_prod_right_iff]
  intro p hp' u hu'
  obtain ⟨hps,hpi⟩ := mem_filter.mp hp'
  obtain ⟨hus,huj⟩ := mem_filter.mp hu'
  apply hc u hus p hps
  rintro rfl
  exact hij (huj.symm.trans hpi)

/-- The same packing works on complete prime powers, or on any given
factorization into distinct, pairwise coprime positive atoms. -/
theorem split_atoms (q H r : ℕ) (s : Finset ℕ)
    (hp : ∀ p∈s,0<p) (hc : ∀ p∈s,∀ u∈s,p≠u → p.Coprime u)
    (hprodAtoms : (∏ p∈s,p)=q) (hr : 0<r) (hsize : q^4≤H^r)
    (hsmooth : ∀ p∈s,p^4≤H) :
    ∃ D : Fin r→ℕ, (∀ i,0<D i) ∧ (Pairwise fun i j => (D i).Coprime (D j)) ∧
      (∏ i,D i)=q ∧ (∀ i j,D i*D j≤H) ∧ (∀ i,D i∣q) := by
  have hqpos : 0<q := hprodAtoms ▸ prod_pos hp
  have hH : 0<H := by
    by_contra! h
    have he : H=0 := by omega
    rw [he,zero_pow hr.ne'] at hsize
    exact (not_lt_of_ge hsize) (pow_pos hqpos 4)
  let t := insert 1 s
  have ht : t.Nonempty := insert_nonempty ..
  let P := t.max' ht
  have hP : 0<P := t.le_max' 1 (mem_insert_self ..)
  have hpP (p : ℕ) (h : p∈s) : p≤P := t.le_max' p (mem_insert_of_mem h)
  have hP4 : P^4≤H := by
    have hmem := t.max'_mem ht
    change P∈insert 1 s at hmem
    rcases mem_insert.mp hmem with h|h
    · simpa [h] using hH
    · exact hsmooth P h
  obtain ⟨f,hf⟩ := greedy hr hP s (fun p h => ⟨hp p h,hpP p h⟩)
  let D := load s f
  have hprod : (∏ i,D i)=q := (prod_load s f).trans hprodAtoms
  have hd (i : Fin r) : (D i)^r≤q*P^r := by
    simpa only [D,hprodAtoms] using hf i
  have hsquare (i : Fin r) : (D i)^2≤H := by
    apply (Nat.pow_le_pow_iff_left (show 2*r≠0 by positivity)).mp
    calc
      ((D i)^2)^(2*r) = ((D i)^r)^4 := by rw [←pow_mul,←pow_mul]; congr 1; omega
      _ ≤ (q*P^r)^4 := Nat.pow_le_pow_left (hd i) _
      _ = q^4*(P^4)^r := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm r 4]
      _ ≤ H^r*H^r := Nat.mul_le_mul hsize (Nat.pow_le_pow_left hP4 _)
      _ = H^(2*r) := by rw [←pow_add]; congr 1; omega
  refine ⟨D,?_,coprime_load s hc f,hprod,?_,?_⟩
  · intro i
    change 0<load s f i
    rw [load_eq_filter]
    exact prod_pos fun p h => hp p (mem_filter.mp h).1
  · intro i j
    rcases le_total (D i) (D j) with h|h
    · exact (Nat.mul_le_mul_right _ h).trans (by simpa [pow_two] using hsquare j)
    · exact (Nat.mul_le_mul_left _ h).trans (by simpa [pow_two] using hsquare i)
  · intro i
    rw [←hprod]
    exact dvd_prod_of_mem D (mem_univ i)

/-- If the global size and every prime are small enough for a fixed
number of slots, all pairs of their squarefree CRT moduli fit in the interval. -/
theorem split (q H r : ℕ) (hq : Squarefree q) (hr : 0<r) (hsize : q^4≤H^r)
    (hsmooth : ∀ p∈q.primeFactors,p^4≤H) :
    ∃ D : Fin r→ℕ, (∀ i,0<D i) ∧ (Pairwise fun i j => (D i).Coprime (D j)) ∧
      (∏ i,D i)=q ∧ (∀ i j,D i*D j≤H) ∧ (∀ i,D i∣q) :=
  split_atoms q H r q.primeFactors (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
    (fun _ hp _ hu h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hu)).mpr h)
    (Nat.prod_primeFactors_of_squarefree hq) hr hsize hsmooth

end
end Dedekind.SquarefreeBlocks
