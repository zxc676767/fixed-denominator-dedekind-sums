import Dedekind.GeneralFourierVariation
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Harmonic summation of the nonprimitive frequencies at an arbitrary modulus -/

open Finset
open scoped BigOperators Classical

namespace Dedekind.GeneralFourier

noncomputable section

private theorem harmonic_sum (m : ℕ) :
    ∑ k ∈ Ioc 0 m, (k:ℝ)⁻¹ = (harmonic m:ℝ) := by
  have h : Ioc 0 m=Icc 1 m := by ext k; simp; omega
  simp [h,harmonic_eq_sum_Icc]

private theorem multiples_weight (m d : ℕ) (hd : 0<d) :
    (∑ k ∈ Ioc 0 m, if d∣k then (d:ℝ)/k else 0) ≤ (harmonic m:ℝ) := by
  let S := (Ioc 0 m).filter fun k => d∣k
  let f := fun k : ℕ => k/d
  have hsub : S.image f ⊆ Ioc 0 m := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hk,hm⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk₁ hm) hd,(Nat.div_le_self ..).trans hk₂⟩
  have hinj : Set.InjOn f S := by
    intro k hk l hl hkl
    change k/d=l/d at hkl
    have hk' := Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
    have hl' := Nat.div_mul_cancel (Finset.mem_filter.mp hl).2
    exact hk'.symm.trans ((congrArg (fun n => n*d) hkl).trans hl')
  rw [← Finset.sum_filter]
  change (∑ k ∈ S, (d:ℝ)/k) ≤ _
  calc
    _ = ∑ k ∈ S, (f k:ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hprod := Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
      have hdR : (0:ℝ)<d := Nat.cast_pos.mpr hd
      have he : (f k:ℝ)*d=k := by dsimp only [f]; exact_mod_cast hprod
      rw [← he,mul_comm (f k:ℝ),div_mul_eq_div_div,div_self hdR.ne',one_div]
    _ = ∑ j ∈ S.image f, (j:ℝ)⁻¹ := (Finset.sum_image (f:=fun j : ℕ => (j:ℝ)⁻¹) hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 m, (j:ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = _ := harmonic_sum m

theorem gcd_harmonic_sum {q : ℕ} (hq : 0<q) (m : ℕ) :
    (∑ k ∈ Ioc 0 m, (q.gcd k:ℝ)/k) ≤ (q.divisors.card:ℝ)*harmonic m := by
  calc
    _ ≤ ∑ k ∈ Ioc 0 m, ∑ d ∈ q.divisors, if d∣k then (d:ℝ)/k else 0 := by
      apply Finset.sum_le_sum
      intro k _
      have hg : q.gcd k ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
      have hh := Finset.single_le_sum (s:=q.divisors) (f:=fun d => if d∣k then (d:ℝ)/k else 0)
        (fun d _ => by dsimp only; split_ifs <;> positivity) hg
      simpa only [if_pos (Nat.gcd_dvd_right ..)] using hh
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (harmonic m:ℝ) := Finset.sum_le_sum fun d hd =>
      multiples_weight m d (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hq)
    _ = _ := by simp

variable {q : ℕ} [NeZero q]

private theorem gcd_neg (a : ZMod q) : q.gcd (-a).val=q.gcd a.val := by
  by_cases h : a=0
  · simp [h]
  letI : NeZero a := ⟨h⟩
  rw [ZMod.val_neg_of_ne_zero a]
  have hs := Nat.sub_add_cancel a.val_lt.le
  calc
    _ = ((q-a.val)+a.val).gcd (q-a.val) := congrArg (fun n => n.gcd (q-a.val)) hs.symm
    _ = a.val.gcd (q-a.val) := by simp
    _ = _ := (Nat.gcd_sub_self_right a.val_lt.le).trans (Nat.gcd_comm ..)

private theorem cyclic_weight_val :
    (∑ a : ZMod q, (q.gcd a.val:ℝ)/a.val) ≤ (q.divisors.card:ℝ)*harmonic q := by
  have he : (∑ a : ZMod q, (q.gcd a.val:ℝ)/a.val) =
      ∑ j ∈ range q, (q.gcd j:ℝ)/j := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ((m+1).gcd j:ℝ)/j) (m+1)
  rw [he]
  apply le_trans _ (gcd_harmonic_sum (NeZero.pos q) q)
  have hh : (range q).erase 0 ⊆ Ioc 0 q := by
    intro k hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hne,(Finset.mem_range.mp hk).le⟩
  calc
    _ = ∑ k ∈ (range q).erase 0, (q.gcd k:ℝ)/k := by
      rw [← Finset.add_sum_erase (s:=range q) (a:=0) (f:=fun k => (q.gcd k:ℝ)/k) (Finset.mem_range.mpr (NeZero.pos q))]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hh (by intros; positivity)

theorem cyclic_harmonic (q : ℕ) [NeZero q] :
    (∑ a : ZMod q, (q.gcd a.val:ℝ)/(radius a:ℝ)) ≤ 2*(q.divisors.card:ℝ)*(harmonic q:ℝ) := by
  let f := fun a : ZMod q => (q.gcd a.val:ℝ)/a.val
  have hp (a : ZMod q) : (q.gcd a.val:ℝ)/(radius a:ℝ) ≤ f a+f (-a) := by
    rcases le_total a.val (-a).val with h | h
    · rw [radius,min_eq_left h]
      exact le_add_of_nonneg_right (by dsimp [f]; positivity)
    · rw [radius,min_eq_right h]
      have he : (q.gcd a.val:ℝ)/(-a).val=f (-a) := by simp only [f,gcd_neg]
      rw [he]
      exact le_add_of_nonneg_left (by dsimp [f]; positivity)
  have hr : (∑ a : ZMod q, f (-a)) = ∑ a : ZMod q, f a := Equiv.sum_comp (Equiv.neg (ZMod q)) f
  apply (Finset.sum_le_sum (fun a _ => hp a)).trans
  rw [Finset.sum_add_distrib,hr]
  have h := cyclic_weight_val (q:=q)
  change (∑ a : ZMod q, f a) ≤ _ at h
  linarith

theorem weighted_coeff_sum (f : ZMod q → ℝ) :
    (∑ a ∈ (univ : Finset (ZMod q)).erase 0, ‖coeff (fun x => (f x:ℂ)) a‖*(q.gcd a.val:ℝ)) ≤
      AffineWalkVariation.variation f * (2*(q.divisors.card:ℝ)*(harmonic q:ℝ)) := by
  let V := AffineWalkVariation.variation f
  have hV := AffineWalkVariation.variation_nonneg f
  calc
    _ ≤ ∑ a ∈ (univ : Finset (ZMod q)).erase 0, V*((q.gcd a.val:ℝ)/(radius a:ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      have hne := (Finset.mem_erase.mp ha).1
      have hr : 0 < radius a := lt_min
        (Nat.pos_of_ne_zero (fun h => hne ((ZMod.val_eq_zero a).mp h)))
        (Nat.pos_of_ne_zero (fun h => hne (neg_eq_zero.mp ((ZMod.val_eq_zero (-a)).mp h))))
      have h := variation_coeff f a
      have h' : ‖coeff (fun x => (f x:ℂ)) a‖*(radius a:ℝ) ≤ V := by
        nlinarith only [h,mul_nonneg (Nat.cast_nonneg (radius a) : (0:ℝ)≤_) (norm_nonneg (coeff (fun x => (f x:ℂ)) a))]
      have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ)<_)).mpr h')
        (Nat.cast_nonneg (q.gcd a.val) : (0:ℝ)≤_)
      exact hh.trans_eq (by ring)
    _ = V*∑ a ∈ (univ : Finset (ZMod q)).erase 0, (q.gcd a.val:ℝ)/(radius a:ℝ) := (Finset.mul_sum ..).symm
    _ ≤ V*∑ a : ZMod q, (q.gcd a.val:ℝ)/(radius a:ℝ) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) hV
    _ ≤ _ := mul_le_mul_of_nonneg_left (cyclic_harmonic q) hV

end
end Dedekind.GeneralFourier
