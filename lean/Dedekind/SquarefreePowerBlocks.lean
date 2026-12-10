import Dedekind.SquarefreeBlockPartition
import Mathlib.Data.Nat.Factorization.Basic

/-! # Removing contaminated prime powers and packing complete primary factors -/

open Finset
open scoped Classical

namespace Dedekind.SquarefreeBlocks

/-- A uniform upper bound on the exponents in the factorization. -/
def bounded (E q : ℕ) : Prop := ∀ p, q.factorization p ≤ E

theorem bounded_of_dvd {E q d : ℕ} (hq : q≠0) (hd : d∣q) (hb : bounded E q) : bounded E d := by
  have hd0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq)).ne'
  exact fun p => ((Nat.factorization_le_iff_dvd hd0 hq).mpr hd p).trans (hb p)

/-- This deletes *whole* primary factors supported on `b`. The divisor that
is lost is at most `b^E`, even if several rows share contaminated primes. -/
theorem clean_factor {E m b : ℕ} (hm : 0<m) (hb : 0<b) (hE : bounded E m) :
    ∃ d : ℕ, d∣m ∧ d.Coprime b ∧ m≤d*b^E := by
  let u := m.gcd (b^E)
  let d := m/u
  have huv : u∣m := Nat.gcd_dvd_left ..
  have hd : d∣m := Nat.div_dvd_of_dvd huv
  refine ⟨d,hd,?_,?_⟩
  · by_contra hn
    obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hv : 0<d.factorization p := hp.factorization_pos_of_dvd (Nat.pos_of_dvd_of_pos hd hm).ne' hpd
    have hvb : 0<b.factorization p := hp.factorization_pos_of_dvd hb.ne' hpb
    have hmle : m.factorization p≤E*b.factorization p := (hE p).trans (Nat.le_mul_of_pos_right E hvb)
    change 0<(m/u).factorization p at hv
    rw [Nat.factorization_div huv,Nat.factorization_gcd hm.ne' (pow_ne_zero _ hb.ne'),Nat.factorization_pow] at hv
    simp [Finsupp.inf_apply,min_eq_left hmle,Finsupp.smul_apply,smul_eq_mul] at hv
  · calc
      m = d*u := (Nat.div_mul_cancel huv).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (pow_pos hb E) (Nat.gcd_dvd_right ..))

/-- Partition a modulus by complete prime powers. No primitivity is lost at
the boundary between two blocks. -/
theorem split_prime_powers (q H r : ℕ) (hq : 0<q) (hr : 0<r) (hsize : q^4≤H^r)
    (hsmooth : ∀ p∈q.primeFactors,(p^q.factorization p)^4≤H) :
    ∃ D : Fin r→ℕ, (∀ i,0<D i) ∧ (Pairwise fun i j => (D i).Coprime (D j)) ∧
      (∏ i,D i)=q ∧ (∀ i j,D i*D j≤H) ∧ (∀ i,D i∣q) := by
  let a (p : ℕ) := p^q.factorization p
  have ha (p : ℕ) (h : p∈q.primeFactors) : 0<a p := pow_pos (Nat.prime_of_mem_primeFactors h).pos _
  have hs (p : ℕ) (h : p∈q.primeFactors) : 1<a p :=
    one_lt_pow₀ (Nat.prime_of_mem_primeFactors h).one_lt
      ((Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hq.ne' (Nat.dvd_of_mem_primeFactors h)).ne'
  have hc (p : ℕ) (hp : p∈q.primeFactors) (v : ℕ) (hv : v∈q.primeFactors) (hne : p≠v) : (a p).Coprime (a v) :=
    (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hv)).mpr hne).pow_left _).pow_right _
  have hinj : Set.InjOn a q.primeFactors := by
    intro p hp v hv h; by_contra hne
    have hh := hc p hp v hv hne
    rw [←h,Nat.coprime_self] at hh
    exact (hs p hp).ne' hh
  have hprod : (∏ z ∈ q.primeFactors.image a,z)=q := by
    rw [Finset.prod_image (fun x hx y hy h => hinj hx hy h)]
    have hh := Nat.factorization_prod_pow_eq_self hq.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hh
    exact hh
  apply split_atoms q H r (q.primeFactors.image a) _ _ hprod hr hsize
  · intro z hz; obtain ⟨p,hp,rfl⟩ := mem_image.mp hz; exact hsmooth p hp
  · intro z hz; obtain ⟨p,hp,rfl⟩ := mem_image.mp hz; exact ha p hp
  · intro z hz w hw hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact hc p hp v hv fun h => hne (congrArg a h)

end Dedekind.SquarefreeBlocks
