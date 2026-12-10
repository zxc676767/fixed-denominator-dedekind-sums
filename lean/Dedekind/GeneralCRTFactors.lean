import Dedekind.SquarefreePowerBlocks

/-! # Separation and total multiplicity of the large prime factors of an actual modulus -/

open Finset
open scoped Classical

namespace Dedekind.GeneralCRT

noncomputable section

def smallPrimes (q H L : ℕ) := q.primeFactors.filter (fun p => p^(32*L)≤H)
def largePrimes (q H L : ℕ) := q.primeFactors.filter (fun p => ¬p^(32*L)≤H)
def part (s : Finset ℕ) (e : ℕ→ℕ) := ∏ p∈s,p^e p
def smallMod (q H L : ℕ) := part (smallPrimes q H L) q.factorization
def factorLimit (L : ℕ) := 8*L*L

theorem split {q : ℕ} (hq : 0<q) (H L : ℕ) : smallMod q H L*part (largePrimes q H L) q.factorization=q := by
  have h := Nat.factorization_prod_pow_eq_self hq.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  exact (Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p^(32*L)≤H) _).trans h

theorem prime_of_part {s : Finset ℕ} {e : ℕ→ℕ} (hs : ∀ l∈s,l.Prime) {p : ℕ}
    (hp : p.Prime) (h : p∣part s e) : p∈s := by
  by_contra hn
  have hc : p.Coprime (part s e) := Nat.coprime_prod_right_iff.mpr fun l hl =>
    ((Nat.coprime_primes hp (hs l hl)).mpr (fun he => hn (he ▸ hl))).pow_right _
  exact (hp.coprime_iff_not_dvd.mp hc) h

theorem prime_small {q H L p : ℕ} (hp : p∈(smallMod q H L).primeFactors) : p∈smallPrimes q H L :=
  prime_of_part (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

private theorem exponent_count {q H L n : ℕ} (hq : 1<q) (hsize : q^4≤H^L) (hn : H^n≤q^(32*L)) :
    n≤factorLimit L := by
  have he : q^(4*n)≤q^((32*L)*L) := calc
    _ = (q^4)^n := pow_mul ..
    _ ≤ (H^L)^n := Nat.pow_le_pow_left hsize _
    _ = (H^n)^L := by rw [←pow_mul,←pow_mul,Nat.mul_comm L n]
    _ ≤ _ := (Nat.pow_le_pow_left hn L).trans_eq (pow_mul q _ _).symm
  have hx := (Nat.pow_le_pow_iff_right hq).mp he
  dsimp [factorLimit]
  rw [show 32*L*L=4*(8*L*L) by ring] at hx
  omega

/-- The number of large primes and each local depth are bounded using only
the translation-length exponent. -/
theorem large_bounds {q H L : ℕ} (hq : 1<q) (hsize : q^4≤H^L) :
    (largePrimes q H L).card≤factorLimit L ∧
    ∀ p∈largePrimes q H L, q.factorization p≤factorLimit L ∧ q≤p^(factorLimit L) := by
  let s := largePrimes q H L
  have hqf := split (show 0<q by omega) H L
  have hpart : part s q.factorization∣q := (dvd_mul_left _ _).trans hqf.dvd
  have hsmall (p : ℕ) (h : p∈s) : H≤p^(32*L) := (not_le.mp (mem_filter.mp h).2).le
  have hloc (p : ℕ) (h : p∈s) : p^q.factorization p≤q :=
    Nat.le_of_dvd (by omega) ((dvd_prod_of_mem (fun v => v^q.factorization v) h).trans hpart)
  refine ⟨exponent_count hq hsize ?_,?_⟩
  · calc
      _ = ∏ _p∈s,H := by simp [s]
      _ ≤ ∏ p∈s,p^(32*L) := prod_le_prod' (fun p h => hsmall p h)
      _ = (∏ p∈s,p)^(32*L) := Finset.prod_pow ..
      _ ≤ _ := Nat.pow_le_pow_left (le_trans (b:=part s q.factorization) (prod_le_prod' (fun p h =>
        Nat.le_of_dvd (pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos _)
          (dvd_pow_self p (Finsupp.mem_support_iff.mp (mem_filter.mp h).1)))) (Nat.le_of_dvd (by omega) hpart)) _
  · intro p hp
    constructor
    · apply exponent_count hq hsize
      calc
        _ ≤ (p^(32*L))^q.factorization p := Nat.pow_le_pow_left (hsmall p hp) _
        _ = (p^q.factorization p)^(32*L) := by rw [←pow_mul,←pow_mul,Nat.mul_comm (32*L)]
        _ ≤ _ := Nat.pow_le_pow_left (hloc p hp) _
    · apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
      apply hsize.trans
      calc
        _ ≤ (p^(32*L))^L := Nat.pow_le_pow_left (hsmall p hp) _
        _ = _ := by simp only [←pow_mul,factorLimit]; congr 1; ring

theorem small_le_large {q H L l p : ℕ} (hl : l∈(smallMod q H L).primeFactors) (hp : p∈largePrimes q H L) : l<p := by
  by_contra! h
  exact (mem_filter.mp hp).2 ((Nat.pow_le_pow_left h (32*L)).trans (mem_filter.mp (prime_small hl)).2)

end
end Dedekind.GeneralCRT
