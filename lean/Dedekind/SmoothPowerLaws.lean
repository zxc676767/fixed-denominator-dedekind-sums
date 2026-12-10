import Dedekind.SmoothSquarefreeLaws

/-! # Full laws for smooth denominators with bounded prime multiplicities -/

open Filter Real
open scoped Topology
namespace Dedekind.SmoothPowers
open FixedDenominator

theorem dimension_decay {Q : ℕ→ℕ} (E : ℕ) (ht : Tendsto Q atTop atTop)
    (he : ∀ᶠ n in atTop, SquarefreeBlocks.bounded E (Q n)) (hp : SmoothSquarefree.Smooth Q) :
    FullModulus.DimensionDecayAlong Q := by
  intro κ hκ θ hθ
  let δ := κ/(4*((E:ℝ)+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨ε,hε,hs⟩ := BlockGrowth.eventual_dimension_short_power.{0} E κ θ hκ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht.eventually hs,ht.eventually_ge_atTop 1,he,hp δ hδ] with n hn hq hb hsmall
  intro _
  apply hn hb
  intro p hmem
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hle : 1≤(p:ℝ) := by exact_mod_cast hprime.one_lt.le
  have hQ : (0:ℝ)<Q n := Nat.cast_pos.mpr hq
  push_cast
  calc
    _ ≤ (p:ℝ)^(E+1) := pow_le_pow_right₀ hle ((hb p).trans (Nat.le_succ _))
    _ ≤ ((Q n:ℝ)^δ)^(E+1) := pow_le_pow_left₀ (Nat.cast_nonneg _) (hsmall p hmem) _
    _ = _ := by rw [←Real.rpow_mul_natCast hQ.le]; congr 1; dsimp [δ]; push_cast; field_simp

theorem limit_laws_along {Q : ℕ→ℕ} (E : ℕ) (ht : Tendsto Q atTop atTop)
    (he : ∀ᶠ n in atTop, SquarefreeBlocks.bounded E (Q n)) (hp : SmoothSquarefree.Smooth Q) :
    LimitLawsAlong Q := FullModulus.laws_of_dimension ht (dimension_decay E ht he hp)

end Dedekind.SmoothPowers
