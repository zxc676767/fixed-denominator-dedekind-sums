import Dedekind.SevenCountTail
import Dedekind.PoissonMomentTransfer

/-! # Uniform integrability of every power of the true seven-power digit count -/

open Finset Filter
open scoped Classical BigOperators Topology

namespace Dedekind.SevenCountTail
open FixedDenominator PricingMedian

noncomputable section

/-- Exponential tail uniform in the exponent n at the requested logarithmic scale. -/
theorem log_tail {x : ℝ} (hx : 0<x) {n : ℕ} (hn : 1≤n) (j : ℕ) :
    sampleMass (units (7^n)) (fun a => 2*j+2≤exceed (7^n) a x) ≤
      (75*Real.exp (14/(x*Real.log 7)))/(2:ℝ)^j := by
  let q := (7:ℕ)^n
  let B := ⌊x*Real.log (q:ℝ)⌋₊
  let d : ℝ := x*Real.log 7
  have hd : 0<d := mul_pos hx (Real.log_pos (by norm_num))
  have hlen : x*Real.log (q:ℝ)=(n:ℝ)*d := by
    simp only [q,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,d]; ring
  have hB : (n:ℝ)*d < (B:ℝ)+1 := hlen ▸ Nat.lt_floor_add_one (x*Real.log (q:ℝ))
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  let u : ℝ := 2/((B:ℝ)+1)
  have hu : 0≤u := by dsimp [u]; positivity
  have hscale : ((6*n+1:ℕ):ℝ)*u ≤ 14/d := by
    dsimp [u]
    rw [mul_div_assoc']
    apply (div_le_div_iff₀ (by positivity) hd).mpr
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hd.le]
  have hpow : (1+u)^(6*n+1) ≤ Real.exp (14/d) := by
    calc
      _ ≤ (Real.exp u)^(6*n+1) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _
      _ = Real.exp (((6*n+1:ℕ):ℝ)*u) := (Real.exp_nat_mul u _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hscale
  apply (le_div_iff₀ (by positivity)).mpr
  exact (tail_bound hn B j).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))

def major (h j : ℕ) : ℝ := (2*(j:ℝ)+3)^h/(2:ℝ)^j

private theorem major_summable (h : ℕ) : Summable (major h) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one h (r:=(1/2:ℝ)) (by norm_num)
  have hshift := ((summable_nat_add_iff 1).mpr hs).mul_left (2*3^h)
  apply Summable.of_nonneg_of_le (fun j => by unfold major; positivity) _ hshift
  intro j
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  change (2*(j:ℝ)+3)^h/(2:ℝ)^j ≤ _
  have hpoly : (2*(j:ℝ)+3)^h ≤ 3^h*((j:ℝ)+1)^h := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  rw [one_div_pow]
  calc
    _ ≤ (3^h*((j:ℝ)+1)^h)/(2:ℝ)^j := div_le_div_of_nonneg_right hpoly (by positivity)
    _ = _ := by ring

private theorem pointwise (h v U : ℕ) (hv : v≤U) :
    (v:ℝ)^h ≤ 1+∑ j ∈ range (U+1), if 2*j+2≤v then (2*(j:ℝ)+3)^h else 0 := by
  let P := fun j : ℕ => if 2*j+2≤v then (2*(j:ℝ)+3)^h else 0
  have hP (j : ℕ) : 0≤P j := by dsimp [P]; split <;> positivity
  change _ ≤ 1+∑ j ∈ range (U+1),P j
  by_cases hs : v≤1
  · have hl : (v:ℝ)^h ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast hs)
    exact hl.trans (le_add_of_nonneg_right (sum_nonneg (fun j _ => hP j)))
  · let j := (v-2)/2
    have hj : j ∈ range (U+1) := mem_range.mpr (by dsimp [j]; omega)
    have he : 2*j+2≤v := by dsimp [j]; omega
    have hle : (v:ℝ)≤2*(j:ℝ)+3 := by exact_mod_cast (show v≤2*j+3 by dsimp [j]; omega)
    have hh : (v:ℝ)^h≤P j := by simpa [P,he] using pow_le_pow_left₀ (by positivity) hle h
    exact hh.trans ((single_le_sum (fun i _ => hP i) hj).trans (by linarith))

/-- A finite-sample layer estimate converts the geometric tail into all moments. -/
theorem mean_le {q : ℕ} (hD : (units q).Nonempty) (v : ℕ → ℕ) (h : ℕ) {C : ℝ}
    (hC : 0≤C) (ht : ∀ j : ℕ, sampleMass (units q) (fun a => 2*j+2≤v a) ≤ C/(2:ℝ)^j) :
    average q (fun a => (v a:ℝ)^h) ≤ 1+C*∑' j, major h j := by
  let S := units q
  let U := S.sup v
  let J := range (U+1)
  let D : ℝ := S.card
  let W := fun j : ℕ => (2*(j:ℝ)+3)^h
  have hD' : 0<D := Nat.cast_pos.mpr (card_pos.mpr hD)
  have hh : ∀ a∈S, (v a:ℝ)^h ≤ 1+∑ j∈J, if 2*j+2≤v a then W j else 0 :=
    fun a ha => pointwise h (v a) U (le_sup (f:=v) ha)
  have hf (j : ℕ) : (∑ a∈S, if 2*j+2≤v a then W j else 0) =
      W j*((S.filter (fun a => 2*j+2≤v a)).card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  change (∑ a∈S, (v a:ℝ)^h)/D ≤ _
  calc
    _ ≤ (∑ a∈S, (1+∑ j∈J, if 2*j+2≤v a then W j else 0))/D :=
      div_le_div_of_nonneg_right (sum_le_sum hh) hD'.le
    _ = 1+∑ j∈J,W j*sampleMass S (fun a => 2*j+2≤v a) := by
      rw [sum_add_distrib, sum_comm (s:=S) (t:=J), add_div]
      simp only [hf,sum_const,nsmul_eq_mul,mul_one]
      change D/D + _ = 1+_
      rw [div_self hD'.ne',sum_div]
      apply congrArg (1+·)
      apply sum_congr rfl
      intro j _
      unfold sampleMass
      dsimp only [D]
      rw [mul_div_assoc]
      congr 2
      apply congrArg (fun V : Finset ℕ => (V.card:ℝ))
      ext a
      simp
    _ ≤ 1+C*∑ j∈J, major h j := by
      rw [mul_sum]
      apply add_le_add_left
      exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (ht j) (show 0≤W j by dsimp [W]; positivity)).trans_eq
        (by unfold W major; ring)
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      ((major_summable h).sum_le_tsum J (fun j _ => by unfold major; positivity)) hC) _

/-- For fixed x>0 every positive integer moment is bounded uniformly in n≥1. -/
theorem bounded_moments {x : ℝ} (hx : 0<x) (h : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1≤n → average (7^n) (fun a => (exceed (7^n) a x:ℝ)^h) ≤ C := by
  let A := 75*Real.exp (14/(x*Real.log 7))
  refine ⟨1+A*∑' j,major h j,fun n hn => ?_⟩
  have hD : (units (7^n)).Nonempty := by
    apply card_pos.mp
    rw [units_card_eq_totient]
    exact Nat.totient_pos.mpr (by positivity)
  exact mean_le hD _ h (by dsimp [A]; positivity) (log_tail hx hn)

end
end Dedekind.SevenCountTail
