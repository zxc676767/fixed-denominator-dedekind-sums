import Dedekind.SquarefreeSmoothSpectrum

/-! # Simultaneous scale choices for large-prime and whole-group inequalities -/

open Filter
open scoped Topology
namespace Dedekind.GeneralCRT
open BlockGrowth (blockCost cost_at_scale)

def primeExpense (D : ℕ) := 1+798800*96+12480*D

theorem choose_scale (ζ a : ℝ) (hζ : 0<ζ) (ha : 0<a) (J B : ℕ) :
    ∃ δ : ℝ,0<δ ∧ δ*(J:ℝ)≤ζ ∧ δ*(B:ℝ)≤a := by
  let δ := min (ζ/((J:ℝ)+1)) (a/((B:ℝ)+1))
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hJ : δ*((J:ℝ)+1)≤ζ := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have hB : δ*((B:ℝ)+1)≤a := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  exact ⟨δ,hδ,by linarith only [hJ,hδ],by linarith only [hB,hδ]⟩

/-- Both polynomial costs are strictly below the true available scale
when the common power of `z` is at most the smaller of the two moduli. -/
theorem prime_costs (q H p D : ℕ) (c z : ℝ) (h64 : 64≤z) (h₈ : (8:ℝ)^16<z) (hc : c<z)
    (hτ : (q.divisors.card:ℝ)≤z) (hω : (8:ℝ)^q.primeFactors.card≤z)
    (hcut : z^(primeExpense D) ≤ min (H:ℝ) (p:ℝ)) :
    7≤p ∧ (8:ℝ)^16*(blockCost q (z^12480))^96<p ∧ c*(z^12480)^D < min (H:ℝ) (p:ℝ) := by
  have hz : 0<z := by linarith only [h64]
  have h1 : 1≤z := by linarith only [h64]
  have bound {j : ℕ} (hj : j≤primeExpense D) : z^j ≤ min (H:ℝ) (p:ℝ) :=
    (pow_le_pow_right₀ h1 hj).trans hcut
  have h7p : (7:ℝ)≤p := calc
    _ ≤ z^1 := by rw [pow_one]; linarith only [h64]
    _ ≤ _ := (bound (by dsimp [primeExpense]; omega : 1≤primeExpense D)).trans (min_le_right ..)
  have hB := cost_at_scale (q:=q) h64 hτ hω
  have hcost : (8:ℝ)^16*(blockCost q (z^12480))^96 < min (H:ℝ) (p:ℝ) := calc
    _ ≤ (8:ℝ)^16*(z^798800)^96 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by dsimp [blockCost]; positivity) hB 96) (by positivity)
    _ < z*(z^798800)^96 := mul_lt_mul_of_pos_right h₈ (by positivity)
    _ = z^(1+798800*96) := by rw [pow_add,pow_one,pow_mul]
    _ ≤ _ := bound (by dsimp [primeExpense]; omega)
  refine ⟨by exact_mod_cast h7p,hcost.trans_le (min_le_right ..),?_⟩
  calc
    _ < z*(z^12480)^D := mul_lt_mul_of_pos_right hc (by positivity)
    _ = z^(1+12480*D) := by rw [pow_add,pow_one,pow_mul]
    _ ≤ _ := bound (by dsimp [primeExpense]; omega)

end Dedekind.GeneralCRT
