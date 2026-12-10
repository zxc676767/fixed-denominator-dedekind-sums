import Dedekind.GeneralKloostermanFourier
import Dedekind.ReducedGridDivisors

/-! # A normalized arithmetic estimate for completing inverse-graph interval tests -/

open Finset Filter
open scoped Classical BigOperators Topology

namespace Dedekind.GeneralKloosterman

noncomputable section

variable {q : ℕ} [NeZero q]

theorem modulus_le_tau_totient (q : ℕ) [NeZero q] : q ≤ q.divisors.card*q.totient := by
  calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := Finset.sum_le_sum fun _ hd =>
      Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos q)) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp

/-- A linear gcd weight suffices for the harmonic sums arising upon Fourier completion. -/
def scale (q : ℕ) : ℝ := 2*(q.divisors.card:ℝ)^2/(q:ℝ)^(1/4:ℝ)

theorem normalized_bound (χ : AddChar (ZMod q) ℂ) (hχ : χ.IsPrimitive) (a b : ZMod q) :
    ‖ksum χ a b‖/(q.totient:ℝ) ≤ scale q*(q.gcd a.val:ℝ) := by
  let Q := (q:ℝ)
  let T := (q.divisors.card:ℝ)
  let P := (q.totient:ℝ)
  let G := (q.gcd a.val:ℝ)
  let X := ‖ksum χ a b‖
  have hQ : 0<Q := Nat.cast_pos.mpr (NeZero.pos q)
  have hP : 0<P := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hT : 1≤T := by
    dsimp only [T]
    have h : 1≤q.divisors.card := Finset.card_pos.mpr ⟨q,Nat.mem_divisors.mpr ⟨dvd_rfl,NeZero.ne q⟩⟩
    exact_mod_cast h
  have hG : 1≤G := by
    dsimp only [G]
    have h : 1≤q.gcd a.val := Nat.gcd_pos_of_pos_left a.val (NeZero.pos q)
    exact_mod_cast h
  have hX : 0≤X := norm_nonneg _
  have hτ : Q≤T*P := by dsimp only [Q,T,P]; exact_mod_cast modulus_le_tau_totient q
  have hfour : P*X^4 ≤ 2*Q^4*T^2*G := ksum_fourth_le χ hχ a b
  have hQ4 := pow_le_pow_left₀ hQ.le hτ 4
  have hS : Q*X^4 ≤ 2*T^7*G*P^4 := by
    calc
      _ = (Q/P)*(P*X^4) := by field_simp
      _ ≤ T*(2*Q^4*T^2*G) := mul_le_mul ((div_le_iff₀ hP).mpr hτ) hfour (by positivity) (by linarith)
      _ ≤ T*(2*(T*P)^4*T^2*G) := by gcongr
      _ = _ := by ring
  have hR : (Q^(1/4:ℝ))^4 = Q := by
    rw [←Real.rpow_mul_natCast hQ.le]
    norm_num
  have hlast : Q^(1/4:ℝ)*X ≤ (2*T^2*G)*P := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4≠0)).mp
    rw [mul_pow,hR]
    apply hS.trans
    have hTs : T^7≤T^8 := pow_le_pow_right₀ hT (by decide)
    have hGs : G≤G^4 := by simpa using pow_le_pow_right₀ hG (show 1≤4 by decide)
    calc
      _ ≤ 16*T^8*G^4*P^4 := by gcongr; norm_num
      _ = _ := by ring
  change X/P ≤ (2*T^2/Q^(1/4:ℝ))*G
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hP (Real.rpow_pos_of_pos hQ _)]
  linarith only [hlast,mul_comm (Q^(1/4:ℝ)) X]

theorem scale_nonneg (q : ℕ) : 0≤scale q := by unfold scale; positivity

/-- For every small fixed loss the normalized coefficient has a uniform common power saving. -/
theorem scale_le_subpower {δ : ℝ} (hδ : 0<δ) :
    ∃ C:ℝ, 0<C ∧ ∀ q:ℕ, 0<q → scale q ≤ C*(q:ℝ)^(δ-1/4) := by
  obtain ⟨C,hC,hτ⟩ := divisors_card_subpower (show 0<δ/2 by linarith)
  refine ⟨2*C^2,by positivity,?_⟩
  intro q hq
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  unfold scale
  calc
    _ ≤ 2*(C*(q:ℝ)^(δ/2))^2/(q:ℝ)^(1/4:ℝ) := by gcongr; exact hτ q hq
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hqR.le,Real.rpow_sub hqR]
      norm_num
      ring_nf

end
end Dedekind.GeneralKloosterman
