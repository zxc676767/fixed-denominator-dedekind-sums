import Dedekind.FullModulusTransfer
import Dedekind.MixedWalkProjection

/-! # Transfer of uniform short-interval flattening to a subpower cofactor -/

open Filter
open scoped Classical Topology

namespace Dedekind.IntervalFlattening

open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)

noncomputable section

/-- Counting-norm flattening for every interval at least a fixed power of
the modulus, with the doubling index chosen independently of the interval. -/
def Along (Q : ℕ→ℕ) : Prop :=
  ∀ κ : ℝ, 0<κ → ∀ ζ : ℝ, 0<ζ →
    ∃ k : ℕ, ∀ᶠ i : ℕ in atTop, ∀ [NeZero (Q i)] (H : ℕ) [NeZero H],
      (Q i:ℝ)^κ≤(H:ℝ) →
      l2 (doubles (empirical (shortWalk H (Q i))) k)≤(Q i:ℝ)^(-(3/2:ℝ)+ζ)

/-- Multiplication by a sufficiently small cofactor consumes half the
available flattening exponent. -/
theorem lift_bound {a d ζ : ℝ} (ha : 1≤a) (hd : 0<d) (hζ : 0<ζ)
    (hsmall : a≤d^(ζ/3)) :
    d^(-(3/2:ℝ)+ζ/2)≤(a*d)^(-(3/2:ℝ)+ζ) := by
  have ha' : 0<a := zero_lt_one.trans_le ha
  have hq : 0<a*d := mul_pos ha' hd
  have hfactor : a^(3/2:ℝ)≤d^(ζ/2) := by
    apply (Real.rpow_le_rpow ha'.le hsmall (by norm_num : (0:ℝ)≤3/2)).trans_eq
    rw [←Real.rpow_mul hd.le]; congr 1; ring
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hq (3/2:ℝ))).mp
  calc
    _ = a^(3/2:ℝ)*d^(ζ/2) := by
      rw [Real.mul_rpow ha'.le hd.le,mul_assoc,←Real.rpow_add hd]
      congr 2
      ring
    _ ≤ d^(ζ/2)*d^(ζ/2) := mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hd.le _)
    _ = d^ζ := by rw [←Real.rpow_add hd]; congr 1; ring
    _ ≤ (a*d)^ζ := Real.rpow_le_rpow hd.le (by simpa using mul_le_mul_of_nonneg_right ha hd.le) hζ.le
    _ = _ := by rw [←Real.rpow_add hq]; congr 1; ring

/-- The same real translation interval projects to the divisor walk at each
doubling depth. The modulus and its cofactor may share arbitrary prime factors. -/
theorem Along.cofactor {D a : ℕ→ℕ} (hD : Along D)
    (ha : ∀ ρ : ℝ, 0<ρ → ∀ᶠ i : ℕ in atTop, (a i:ℝ)≤(D i:ℝ)^ρ) :
    Along (fun i => a i * D i) := by
  intro κ hκ ζ hζ
  obtain ⟨k,hk⟩ := hD κ hκ (ζ/2) (by positivity)
  refine ⟨k,?_⟩
  filter_upwards [hk,ha (ζ/3) (by positivity)] with i hi hsmall
  intro _ H _ hH
  have hdiv : D i∣a i*D i := dvd_mul_left _ _
  have hq : 0<a i*D i := NeZero.pos _
  have hd := Nat.pos_of_dvd_of_pos hdiv hq
  have hapos := Nat.pos_of_dvd_of_pos (dvd_mul_right (a i) (D i)) hq
  letI : NeZero (D i) := ⟨hd.ne'⟩
  have hin : (D i:ℝ)^κ≤(H:ℝ) := (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hdiv)) hκ.le).trans hH
  apply (MixedWalk.l2_lift hdiv H k).trans ((hi H hin).trans ?_)
  simpa only [Nat.cast_mul] using lift_bound (by exact_mod_cast hapos : (1:ℝ)≤a i)
    (Nat.cast_pos.mpr hd) hζ hsmall

/-- Every high-dimensional irreducible contracts at the exact interval
from zero through the integer part of the requested power. -/
theorem Along.dimension {Q : ℕ→ℕ} (h : Along Q) : FullModulus.DimensionDecayAlong Q := by
  intro κ hκ θ hθ
  obtain ⟨k,hk⟩ := h κ hκ (θ/4) (by positivity)
  let ε := (θ/4)/((2^(k+1):ℕ):ℝ)
  refine ⟨ε,by dsimp [ε]; positivity,?_⟩
  filter_upwards [hk] with i hi
  intro _ E _ _ _ _ ρ hu hir hdim
  let H := ⌊(Q i:ℝ)^κ⌋₊+1
  have hH : (Q i:ℝ)^κ≤(H:ℝ) := by dsimp [H]; push_cast; exact (Nat.lt_floor_add_one _).le
  simpa only [ε,neg_div] using SpectralShortWalk.norm_of_counting_bound (hi H hH) ρ hu hir hdim

end
end Dedekind.IntervalFlattening
