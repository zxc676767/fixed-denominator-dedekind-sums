import Dedekind.PrimeTorusShears
import Dedekind.DenseGroup
import Mathlib.Combinatorics.Additive.ApproximateSubgroup

/-! # Full prime-field coverage from two short shear directions -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.PrimeTorus

open Nonsplit (SL upperElement)
open Conductor (lowerElement)
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p
local notation "G" => SL p

/-- A finite density alternative for the actual approximate subgroup after
the two shear directions have been found in its square. -/
theorem approximate_size {C : ℝ} {A : Finset G} (hA : IsApproximateSubgroup C (A:Set G))
    (hp7 : 7≤p) {u v : F} (hu : u≠0) (hv : v≠0) (hU : upperElement p u∈A^2) (hV : lowerElement p v∈A^2) :
    (A.card:ℝ)≤839808*C^54 ∨ (p:ℝ)^3≤13122000*C^57*A.card := by
  have h₁ : 1∈A := hA.one_mem
  have hi : A⁻¹=A := Finset.coe_injective (by simpa using hA.inv_eq_self)
  let a : ℝ := A.card
  have ha : 0<a := Nat.cast_pos.mpr (card_pos.mpr ⟨1,h₁⟩)
  have hC := hA.one_le
  have hC₀ : 0≤C := zero_le_one.trans hC
  have h28 : ((A^28).card:ℝ)≤C^27*a := hA.card_pow_le (n:=28)
  have h2 : ((A^2).card:ℝ)≤C*a := by
    simpa only [show (2:ℕ)-1=1 by decide,pow_one] using hA.card_pow_le (n:=2)
  have h28sq : ((A^28).card:ℝ)^2≤C^54*a^2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h28 2).trans_eq (by ring)
  have h2cu : ((A^2).card:ℝ)^3≤C^3*a^3 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3).trans_eq (by ring)
  rcases unipotent_growth h₁ hi hp7 hu hv hU hV with h|h
  · left
    have hs : a^3≤839808*((A^28).card:ℝ)^2 := by dsimp only [a]; exact_mod_cast h
    apply (mul_le_mul_iff_left₀ (pow_pos ha 2)).mp
    change a*a^2≤839808*C^54*a^2
    calc
      _ = a^3 := by ring
      _ ≤ _ := hs
      _ ≤ 839808*(C^54*a^2) := mul_le_mul_of_nonneg_left h28sq (by norm_num)
      _ = _ := by ring
  · right
    let R := (13122000:ℝ)*C^57
    have hR : 1≤R := (show (1:ℝ)≤13122000 by norm_num).trans
      (by simpa [R] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=57) hC) (by norm_num : 0≤(13122000:ℝ)))
    have hR₀ : 0≤R := zero_le_one.trans hR
    have hb : (p:ℝ)^6*a^3≤13122000*((A^28).card:ℝ)^2*((A^2).card:ℝ)^3 := by
      dsimp only [a]; exact_mod_cast h
    have hd : ((p:ℝ)^3)^2≤R*a^2 := by
      apply (mul_le_mul_iff_left₀ (pow_pos ha 3)).mp
      calc
        _ = (p:ℝ)^6*a^3 := by ring
        _ ≤ _ := hb
        _ ≤ (13122000*(C^54*a^2))*(C^3*a^3) := mul_le_mul
          (mul_le_mul_of_nonneg_left h28sq (by norm_num)) h2cu (by positivity) (by positivity)
        _ = _ := by dsimp [R]; ring
    change (p:ℝ)^3≤R*a
    apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hR₀ ha.le) (by decide : (2:ℕ)≠0)).mp
    apply hd.trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
    nlinarith only [mul_le_mul_of_nonneg_right hR hR₀]

private theorem cover_of_density {A : Finset G} (hne : A.Nonempty) (hi : A⁻¹=A)
    {R : ℝ} (hdensity : (p:ℝ)^3≤R*A.card) (hl : R^32*8^16<(p:ℝ)) (g : G) :
    g∈(A:Set G)^2688 := by
  obtain ⟨k,hk,hindex,hcover⟩ := DenseGroup.dense_symmetric_kernel A hne hi
  have hω : p.primeFactors.card=1 := by rw [Nat.Prime.primeFactors hp.out]; simp
  have hnat : k*A.card^32≤(Nat.card G)^32*8^16 := by
    rw [Nat.card_eq_fintype_card]; simpa only [hω,pow_one] using hindex
  have hi' : (k:ℝ)*(A.card:ℝ)^32≤(Nat.card G:ℝ)^32*8^16 := by exact_mod_cast hnat
  have hsl : (Nat.card G:ℝ)≤(p:ℝ)^3 := by exact_mod_cast SLCardinality.sl_card_upper p hp.out.pos
  have hh : (k:ℝ)≤R^32*8^16 := by
    apply (mul_le_mul_iff_left₀ (pow_pos (Nat.cast_pos.mpr hne.card_pos : 0<(A.card:ℝ)) 32)).mp
    calc
      _ ≤ _ := hi'
      _ ≤ (R*(A.card:ℝ))^32*8^16 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hsl.trans hdensity) 32) (by norm_num)
      _ = _ := by rw [mul_pow]; ring
  have hklt : k<p := by exact_mod_cast hh.trans_lt hl
  have he := ((Nat.dvd_prime hp.out).mp hk).resolve_right hklt.ne
  subst k
  apply hcover
  change DenseGroup.reduction hk g = 1
  apply Subtype.ext
  ext i j
  exact Subsingleton.elim _ _

/-- The exponent is independent of both the approximate-group parameter and the prime. -/
def coverExponent : ℕ := 1824

def coverConstant : ℝ := (13122000:ℝ)^32*8^16

theorem coverConstant_pos : 0<coverConstant := by unfold coverConstant; positivity

/-- Every special-linear matrix belongs to the indicated power of the
original set. The two displayed thresholds use the same absolute constants. -/
theorem cover_of_shears (hp7 : 7≤p) (A : Finset G) {C : ℝ}
    (hA : IsApproximateSubgroup C (A:Set G)) {u v : F} (hu : u≠0) (hv : v≠0)
    (hU : upperElement p u∈A^2) (hV : lowerElement p v∈A^2)
    (hbig : coverConstant*C^coverExponent<(A.card:ℝ))
    (hmod : coverConstant*C^coverExponent<(p:ℝ)) (g : G) :
    g∈(A:Set G)^2688 := by
  have hC := hA.one_le
  have hC₀ := zero_le_one.trans hC
  have hl : 839808*C^54≤coverConstant*C^coverExponent := mul_le_mul
    (by norm_num [coverConstant]) (pow_le_pow_right₀ hC (by decide : 54≤coverExponent))
    (pow_nonneg hC₀ _) coverConstant_pos.le
  have hd := (approximate_size hA hp7 hu hv hU hV).resolve_left (not_le_of_gt (hl.trans_lt hbig))
  have hi : A⁻¹=A := Finset.coe_injective (by simpa using hA.inv_eq_self)
  apply cover_of_density ⟨1,hA.one_mem⟩ hi (R:=13122000*C^57) hd _ g
  apply lt_of_eq_of_lt _ hmod
  rw [mul_pow,←pow_mul]
  dsimp only [coverConstant,coverExponent]
  ring

end
end Dedekind.PrimeTorus
