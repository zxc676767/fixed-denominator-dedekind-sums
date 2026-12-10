import Dedekind.GeneralFourierHarmonic
import Dedekind.SevenStepProduct

/-! # Quantitative decorrelation on the inverse graph for every integer denominator -/

open Finset
open scoped BigOperators Classical

namespace Dedekind.GeneralInverseCorrelation

open GeneralFourier (coeff)
open GeneralKloosterman (ksum scale)
open AffineWalkVariation (variation)
open PrimePowerCorrelation (mean)

noncomputable section

variable {q : ℕ} [NeZero q]

/-- The unshifted average of a test on the actual reduced units. -/
def unitAverage (f : ZMod q → ℝ) : ℝ := (∑ u : (ZMod q)ˣ, f u.val)/q.totient

def harmonicFactor (q : ℕ) : ℝ := 2*(q.divisors.card:ℝ)*(harmonic q:ℝ)

theorem harmonicFactor_nonneg (q : ℕ) [NeZero q] : 0≤harmonicFactor q := by
  have h : (0:ℝ)<(harmonic q:ℝ) := by exact_mod_cast harmonic_pos (NeZero.ne q)
  unfold harmonicFactor
  positivity

private def graph (F G : ZMod q → ℂ) : ℂ :=
  (∑ u : (ZMod q)ˣ, F u.val * G (-(u⁻¹).val))/(q.totient:ℂ)

private theorem graph_fourier (F G : ZMod q → ℂ) :
    graph F G = ∑ a : ZMod q, ∑ b : ZMod q,
      (coeff F a*coeff G b)*(ksum ZMod.stdAddChar a (-b)/(q.totient:ℂ)) := by
  let C := fun (a b : ZMod q) (u : (ZMod q)ˣ) =>
    (coeff F a*coeff G b)*ZMod.stdAddChar (a*u.val+(-b)*(u⁻¹).val)
  have row (u : (ZMod q)ˣ) : F u.val*G (-(u⁻¹).val) = ∑ a : ZMod q, ∑ b : ZMod q, C a b u := by
    rw [GeneralFourier.inversion F u.val,GeneralFourier.inversion G (-(u⁻¹).val),Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [C,AddChar.map_add_eq_mul,mul_neg,neg_mul]
    ring
  have swap : (∑ u : (ZMod q)ˣ, ∑ a : ZMod q, ∑ b : ZMod q, C a b u) =
      ∑ a : ZMod q, ∑ b : ZMod q, ∑ u : (ZMod q)ˣ, C a b u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  unfold graph
  simp_rw [row]
  rw [swap,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  simp only [C,ksum,←Finset.mul_sum,mul_div_assoc]

/-- Finite completion estimate with explicit Fourier norms. The zero-frequency condition
is on the complete residue grid. -/
theorem completion (F G : ZMod q → ℂ) (hF : coeff F 0=0) :
    ‖(∑ u : (ZMod q)ˣ, F u.val*G (-(u⁻¹).val))/(q.totient:ℂ)‖ ≤
      scale q*(∑ a ∈ (univ : Finset (ZMod q)).erase 0, ‖coeff F a‖*(q.gcd a.val:ℝ)) *
        ∑ b : ZMod q, ‖coeff G b‖ := by
  change ‖graph F G‖≤_
  rw [graph_fourier]
  let Freq := (univ : Finset (ZMod q)).erase 0
  let K := fun a b : ZMod q => ksum ZMod.stdAddChar a (-b)/(q.totient:ℂ)
  let A := fun a : ZMod q => ‖coeff F a‖*(q.gcd a.val:ℝ)
  let B := fun b : ZMod q => ‖coeff G b‖
  have he :
      (∑ a : ZMod q, ∑ b : ZMod q, (coeff F a*coeff G b)*K a b) =
      ∑ a ∈ Freq, ∑ b : ZMod q, (coeff F a*coeff G b)*K a b := by
    rw [← Finset.add_sum_erase (s:=univ) (a:=(0:ZMod q))
      (f:=fun a => ∑ b : ZMod q,(coeff F a*coeff G b)*K a b) (Finset.mem_univ _)]
    simp only [hF,zero_mul,Finset.sum_const_zero,zero_add,Freq]
  rw [he]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ a ∈ Freq, ∑ b : ZMod q, (scale q*A a)*B b := by
      apply Finset.sum_le_sum
      intro a _
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro b _
      have h : ‖K a b‖ ≤ scale q*(q.gcd a.val:ℝ) := by
        simpa only [K,norm_div,Complex.norm_natCast] using
          GeneralKloosterman.normalized_bound ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar q) a (-b)
      rw [norm_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp [A,B]; ring)
    _ = _ := by simp only [←Finset.mul_sum,←Finset.sum_mul,Freq,A,B]

private theorem coeff_zero_le (g : ZMod q → ℝ) (hg : ∀ x, |g x|≤1) :
    ‖coeff (fun x => (g x:ℂ)) 0‖ ≤ 1 := by
  rw [GeneralFourier.coeff_zero,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q) : (0:ℝ)<_)).mpr
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _x : ZMod q, (1:ℝ) := Finset.sum_le_sum (fun x _ => by simpa using hg x)
    _ = _ := by simp

private theorem sum_coeff (g : ZMod q → ℝ) (hg : ∀ x, |g x|≤1) :
    (∑ b : ZMod q, ‖coeff (fun x => (g x:ℂ)) b‖) ≤ 1+variation g*harmonicFactor q := by
  rw [← Finset.add_sum_erase (s:=univ) (a:=(0:ZMod q))
    (f:=fun b => ‖coeff (fun x => (g x:ℂ)) b‖) (Finset.mem_univ _)]
  apply add_le_add (coeff_zero_le g hg)
  apply le_trans _ (GeneralFourier.weighted_coeff_sum g)
  apply Finset.sum_le_sum
  intro b _
  have h : 1≤(q.gcd b.val:ℝ) := by
    have hn : 1≤q.gcd b.val := Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
    exact_mod_cast hn
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg (coeff (fun x => (g x:ℂ)) b))

theorem centered (f g : ZMod q → ℝ) (hf : (∑ x : ZMod q,f x)=0) (hg : ∀ x, |g x|≤1) :
    |mean q f g| ≤ scale q*(variation f*harmonicFactor q)*(1+variation g*harmonicFactor q) := by
  let F := fun x => (f x:ℂ)
  let G := fun x => (g x:ℂ)
  have hc : coeff F 0=0 := by
    rw [GeneralFourier.coeff_zero]
    simp only [F,←Complex.ofReal_sum,hf,Complex.ofReal_zero,zero_div]
  have hbound := completion F G hc
  have hreal : |mean q f g|=‖(∑ u : (ZMod q)ˣ, F u.val*G (-(u⁻¹).val))/(q.totient:ℂ)‖ := by
    simp only [F,G,←Complex.ofReal_mul,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_div,
      Complex.norm_real,Real.norm_eq_abs,mean]
  rw [hreal]
  apply hbound.trans
  apply mul_le_mul _ (sum_coeff g hg) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) _
  · exact mul_le_mul_of_nonneg_left (GeneralFourier.weighted_coeff_sum f) (GeneralKloosterman.scale_nonneg _)
  · exact mul_nonneg (GeneralKloosterman.scale_nonneg _)
      (mul_nonneg (AffineWalkVariation.variation_nonneg _) (harmonicFactor_nonneg _))

theorem unitAverage_mem (g : ZMod q → ℝ) (hg : ∀ x, g x∈Set.Icc (0:ℝ) 1) :
    unitAverage g ∈ Set.Icc (0:ℝ) 1 := by
  unfold unitAverage
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => (hg _).1)) (Nat.cast_nonneg _),?_⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)) : (0:ℝ)<_)).mpr
  calc
    _ ≤ ∑ _u : (ZMod q)ˣ, (1:ℝ) := Finset.sum_le_sum (fun _ _ => (hg _).2)
    _ = _ := by simp [ZMod.card_units_eq_totient]

/-- A finite covariance bound for any modulus, in the actual reduced-unit sample.
Only the right-hand test needs to take values between zero and one. -/
theorem covariance (f g : ZMod q → ℝ) (hg : ∀ x, g x∈Set.Icc (0:ℝ) 1) :
    |mean q f g - unitAverage f * unitAverage g| ≤
      scale q*(variation f*harmonicFactor q)*(1+variation g*harmonicFactor q) := by
  let c := (∑ x : ZMod q, f x)/(q:ℝ)
  let d := unitAverage g
  have hq : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hφ : (q.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hf : (∑ x : ZMod q, (f x-c))=0 := by
    simp only [c,Finset.sum_sub_distrib,Finset.sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    field_simp
    ring
  have hgp (x : ZMod q) : |g x-d|≤1 := by
    rw [abs_le]
    exact ⟨by linarith [(unitAverage_mem g hg).2,(hg x).1],
      by linarith [(unitAverage_mem g hg).1,(hg x).2]⟩
  have hp : (∑ u : (ZMod q)ˣ, g (-(u⁻¹).val)) = ∑ u : (ZMod q)ˣ, g u.val :=
    Equiv.sum_comp (PrimePowerCorrelation.negInvEquiv q) (fun u => g u.val)
  have he : mean q (fun x => f x-c) (fun x => g x-d) =
      mean q f g-unitAverage f*unitAverage g := by
    simp only [mean,unitAverage,d,sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
      hp,Finset.sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    field_simp
    ring
  rw [← he]
  simpa only [AffineWalkVariation.variation_sub_const] using centered (fun x => f x-c) (fun x => g x-d) hf hgp

end
end Dedekind.GeneralInverseCorrelation
