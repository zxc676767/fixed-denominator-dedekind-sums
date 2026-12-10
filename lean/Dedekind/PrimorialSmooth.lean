import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # An explicit smooth squarefree family: all primorials -/

open Finset Filter
open scoped Topology
namespace Dedekind.Primorial

theorem primeFactors_eq (n : ℕ) : (primorial n).primeFactors = (range (n+1)).filter Nat.Prime :=
  Nat.primeFactors_prod fun _ hp => (mem_filter.mp hp).2

theorem squarefree (n : ℕ) : Squarefree (primorial n) := by
  unfold primorial
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq)
  · intro p hp
    exact (mem_filter.mp hp).2.squarefree

/-- Bertrand's postulate in disjoint dyadic intervals above floor(sqrt(n)) gives
a lower bound for the primorial by any fixed power of n. -/
theorem eventually_power_le (k : ℕ) : ∀ᶠ n : ℕ in atTop, n^k≤primorial n := by
  classical
  filter_upwards [eventually_ge_atTop ((2^(2*k))^2)] with n hn
  let m := n.sqrt
  have hm : 2^(2*k)≤m := Nat.le_sqrt'.mpr hn
  have hm0 : 0<m := (pow_pos (by decide : 0<2) (2*k)).trans_le hm
  have hh (i : ℕ) : ∃ p : ℕ, p.Prime ∧ 2^i*m<p ∧ p≤2^(i+1)*m := by
    obtain ⟨p,hp,hl,hr⟩ := Nat.bertrand (2^i*m) (by positivity)
    exact ⟨p,hp,hl,by simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hr⟩
  choose p hp hl hr using hh
  have hi : StrictMono p := by
    intro i j hij
    exact ((hr i).trans (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0<2) hij))).trans_lt (hl j)
  let S := (range (2*k)).image p
  have hsub : S⊆(range (n+1)).filter Nat.Prime := by
    intro t ht
    obtain ⟨i,hi, rfl⟩ := mem_image.mp ht
    have hej : 2^(i+1)≤m := (Nat.pow_le_pow_right (by decide : 0<2) (mem_range.mp hi)).trans hm
    have hb := ((hr i).trans (Nat.mul_le_mul_right m hej)).trans (Nat.sqrt_le n)
    exact mem_filter.mpr ⟨mem_range_succ_iff.mpr hb,hp i⟩
  have hprod : (m+1)^(2*k)≤∏ i ∈ range (2*k), p i := by
    calc
      _ = ∏ _i ∈ range (2*k), (m+1) := by simp
      _ ≤ _ := Finset.prod_le_prod' fun i _ =>
        Nat.succ_le_of_lt ((Nat.le_mul_of_pos_left m (pow_pos (by decide : 0<2) _)).trans_lt (hl i))
  calc
    _ ≤ ((m+1)^2)^k := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' n).le _
    _ = (m+1)^(2*k) := (pow_mul ..).symm
    _ ≤ _ := hprod
    _ = ∏ t ∈ S, t := by rw [show S=(range (2*k)).image p from rfl,Finset.prod_image hi.injective.injOn]
    _ ≤ primorial n := Nat.le_of_dvd (primorial_pos n) (Finset.prod_dvd_prod_of_subset _ _ id hsub)

theorem tendsto_primorial : Tendsto primorial atTop atTop :=
  tendsto_atTop_mono' atTop (by filter_upwards [eventually_power_le 1] with n hn; simpa using hn) tendsto_id

theorem prime_factors_subpower {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ (primorial n).primeFactors, (p:ℝ)≤(primorial n:ℝ)^δ := by
  obtain ⟨k,hk⟩ := exists_nat_ge (1/δ)
  have he : 1≤(k:ℝ)*δ := (div_le_iff₀ hδ).mp hk
  filter_upwards [eventually_power_le k,eventually_ge_atTop 1] with n hn hnp
  intro p hp
  have hp' := (mem_filter.mp ((primeFactors_eq n) ▸ hp)).1
  have h1 : (1:ℝ)≤n := by exact_mod_cast hnp
  have hpow : (n:ℝ)^k≤(primorial n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ) := by exact_mod_cast (mem_range_succ_iff.mp hp')
    _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (n:ℝ)^((k:ℝ)*δ) := Real.rpow_le_rpow_of_exponent_le h1 he
    _ = ((n:ℝ)^k)^δ := Real.rpow_natCast_mul (Nat.cast_nonneg n) k δ
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow hδ.le

end Dedekind.Primorial
