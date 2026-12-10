import Dedekind.SiftedOrthogonal
import Dedekind.SiftedConcentration

/-! # A uniform upper sieve for reduced residues in an arbitrary translated interval -/

open Finset Filter
open scoped Topology
namespace Dedekind.Sifted
noncomputable section

def coprimes (A H q : ℕ) := (Ioc A (A+H)).filter (fun n => n.Coprime q)

private theorem family_card {P : Finset ℕ} (hp : ∀ p∈P,Nat.Prime p) (D : ℕ) :
    (family P D).card≤D := by
  have hi {S : Finset ℕ} (hs : S∈family P D) : ∀ p∈S,Nat.Prime p :=
    fun p hh => hp p (mem_powerset.mp (mem_filter.mp hs).1 hh)
  have hn : (family P D).card≤(Icc 1 D).card := by
    apply Finset.card_le_card_of_injOn number
    · intro S hS
      exact mem_Icc.mpr ⟨num_pos (hi hS),(mem_filter.mp hS).2⟩
    · intro S hS T hT he
      have hs := Nat.primeFactors_prod (hi hS)
      have ht := Nat.primeFactors_prod (hi hT)
      exact hs.symm.trans ((congrArg Nat.primeFactors he).trans ht)
  simpa using hn

private theorem one_le_denom {P : Finset ℕ} (hp : ∀ p∈P,Nat.Prime p) {D : ℕ} (hD : 1≤D) :
    1≤denom P D := by
  have he : ∅∈family P D := by simp [family,number,hD]
  have hh := single_le_sum (f:=gain) (s:=family P D)
    (fun S hS => gain_nonneg (fun p hh => hp p (mem_powerset.mp (mem_filter.mp hS).1 hh))) he
  simpa [gain] using hh

theorem square_bound (A H q D : ℕ) (hD : 1≤D) :
    ((coprimes A H q).card:ℝ)*denom q.primeFactors D≤H+6*(D:ℝ)^4 := by
  let P := q.primeFactors
  let F := family P D
  let G := denom P D
  let v (n : ℕ) := ∑ S∈F,character S n
  let C : ℝ := (coprimes A H q).card
  have hP (p : ℕ) (hp : p∈P) : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp {S : Finset ℕ} (hS : S∈F) : S⊆P := mem_powerset.mp (mem_filter.mp hS).1
  have hG : 1≤G := one_le_denom hP hD
  have hc : C*G^2 ≤ ∑ n∈Ioc A (A+H),(v n)^2 := by
    calc
      _ = ∑ _n∈coprimes A H q,G^2 := by simp [C]
      _ = ∑ n∈coprimes A H q,(v n)^2 := by
        apply sum_congr rfl
        intro n hn
        have he : v n=G := sum_congr rfl fun S hS => char_on_unit (mem_filter.mp hn).2 (hp hS)
        rw [he]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have hexp : (∑ n∈Ioc A (A+H),(v n)^2)=
      ∑ S∈F,∑ T∈F,∑ n∈Ioc A (A+H),character S n*character T n := by
    simp only [v,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..
  have pair (S : Finset ℕ) (hS : S∈F) (T : Finset ℕ) (hT : T∈F) :
      (∑ n∈Ioc A (A+H),character S n*character T n) ≤ H*(if S=T then gain S else 0)+6*(D:ℝ)^2 := by
    have ho := (le_abs_self _).trans (orthogonal_interval A H S T (fun p hh => hP p ((union_subset (hp hS) (hp hT)) hh)))
    have hS' : (number S:ℝ)≤D := Nat.cast_le.mpr (mem_filter.mp hS).2
    have hT' : (number T:ℝ)≤D := Nat.cast_le.mpr (mem_filter.mp hT).2
    have he := mul_le_mul hS' hT' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [ho,he]
  have hsum := hc.trans (hexp.le.trans (sum_le_sum (fun S hS => sum_le_sum (pair S hS))))
  have heq : (∑ S∈F,∑ T∈F,((H:ℝ)*(if S=T then gain S else 0)+6*(D:ℝ)^2)) =
      H*G+(F.card:ℝ)^2*(6*(D:ℝ)^2) := by
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    have he (S : Finset ℕ) (hS : S∈F) :
        (∑ T∈F,if S=T then gain S else 0)=gain S := by simp [hS]
    rw [sum_congr rfl (fun S hS => he S hS)]
    change _=H*(∑ S∈F,gain S)+_
    ring
  rw [heq] at hsum
  have hcard : (F.card:ℝ)≤D := Nat.cast_le.mpr (family_card hP D)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg F.card) hcard 2
  have hcoef : (F.card:ℝ)^2*(6*(D:ℝ)^2)≤6*(D:ℝ)^4 :=
    (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq (by ring)
  have hpos : 0<G := zero_lt_one.trans_le hG
  change C*G≤_
  apply (le_of_mul_le_mul_right _ hpos)
  have ht := mul_le_mul_of_nonneg_left hG (show 0≤6*(D:ℝ)^4 by positivity)
  nlinarith only [hsum,hcoef,ht]

/-- The estimate is uniform in the origin A, so interval placement and
the prime-power exponents in q do not affect its constant. -/
theorem interval_bound (A H : ℕ) {q X : ℕ} (hq : 0<q) (hX : 0<X)
    (hlog : Real.log q≤X) (hlarge : 2≤Real.log X) :
    ((coprimes A H q).card:ℝ) ≤ 4*(H+6*(X:ℝ)^8)*q.totient/q := by
  let G := denom q.primeFactors (X^2)
  let C : ℝ := (coprimes A H q).card
  have hc : 0≤C := Nat.cast_nonneg _
  have h := square_bound A H q (X^2) (Nat.one_le_pow _ _ hX)
  have hs : C*G≤H+6*(X:ℝ)^8 := by
    convert h using 1
    push_cast
    ring
  have hf : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hq' : (q:ℝ)≤4*G*q.totient := (div_le_iff₀ hf).mp (denominator_lower hq hX hlog hlarge)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr
  change C*q≤_
  calc
    _ ≤ C*(4*G*q.totient) := mul_le_mul_of_nonneg_left hq' hc
    _ = 4*(C*G)*(q.totient:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hf.le

end
end Dedekind.Sifted
