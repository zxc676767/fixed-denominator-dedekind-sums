import Dedekind.GeneralCRTKernel
import Dedekind.PrimeWalkShears
import Dedekind.PrimeTorusCover

/-! # The prime-field input for the actual walk on every integer modulus -/

open Finset
open scoped Pointwise Classical
namespace Dedekind.PrimeWalk
open Nonsplit (SL)
open PrimeTorus (coverExponent coverConstant)
noncomputable section

/-- Every sufficiently large residue characteristic has full projection in
2688 letters, uniformly in the modulus, window length and doubling time. -/
theorem field_input : GeneralCRT.PrimeFieldInput 2688 (coverExponent+1) (2*(coverConstant+1)) := by
  intro q H _ _ j A g C hC hA _ hm p hmem hp7 hbig y
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hmem⟩
  let hd := Nat.dvd_of_mem_primeFactors hmem
  let π := DenseGroup.reduction hd
  let P := A.image π
  have hP : IsApproximateSubgroup C (P:Set (SL p)) := by
    simpa only [P,Finset.coe_image] using hA.image π
  have hmass := hm.trans (projected_mass hd H j A g)
  let K := coverConstant*C^coverExponent
  have hb := PrimeTorus.coverConstant_pos
  have hK : 0≤K := mul_nonneg hb.le (pow_nonneg hC.le _)
  have hpow : 1≤C^coverExponent := one_le_pow₀ hA.one_le
  have hscale : 2*C ≤ 2*(coverConstant+1)*C^(coverExponent+1) := by
    rw [pow_succ,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hC.le
    calc (2:ℝ) ≤ 2*(coverConstant+1) := by linarith only [hb]
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
  have hlarge : 2*C*K < min (H:ℝ) (p:ℝ) := by
    apply lt_of_le_of_lt _ hbig
    rw [pow_succ]
    dsimp only [K]
    nlinarith only [mul_nonneg (pow_nonneg hC.le coverExponent) hC.le]
  have hp : K<(p:ℝ) :=
    ((le_mul_of_one_le_left hK (by linarith only [hA.one_le] : 1≤2*C)).trans_lt hlarge).trans_le (min_le_right ..)
  obtain ⟨t,u,v,hu,hv,hsz,hU,hV⟩ := aligned_shears H p j P (π g) hC hP (hscale.trans_lt hbig) hmass
  let e := MulAut.conj t
  let B := P.image e
  have hB : IsApproximateSubgroup C (B:Set (SL p)) := by
    simpa only [B,Finset.coe_image] using hP.image e
  have hc : B.card=P.card := Finset.card_image_of_injective _ e.injective
  have hsize : K<(B.card:ℝ) := by
    rw [hc]; exact (mul_lt_mul_iff_right₀ (by positivity : 0<2*C)).mp (hlarge.trans_le hsz)
  have hcover := PrimeTorus.cover_of_shears hp7 B hB hu hv hU hV hsize hp (e y)
  have hpre : e y∈e '' ((P:Set (SL p))^2688) := by
    rw [Set.image_pow]; simpa only [B,Finset.coe_image] using hcover
  obtain ⟨z,hz,he⟩ := hpre
  obtain rfl := e.injective he
  change z∈π '' ((A:Set (SL q))^2688)
  rw [Set.image_pow]; simpa only [P,Finset.coe_image] using hz

end
end Dedekind.PrimeWalk
