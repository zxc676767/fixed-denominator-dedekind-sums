import Dedekind.DenseRingFourier

/-! # Passing a bilinear character to its exact conductor -/

namespace Dedekind.DenseRing

variable {M : ℕ} [NeZero M]

local instance (r : ZMod M) : NeZero (addOrderOf r) := ⟨(addOrderOf_pos r).ne'⟩

theorem conductor_dvd (r : ZMod M) : addOrderOf r ∣ M := by
  simpa only [ZMod.card] using (addOrderOf_dvd_card (x := r))

noncomputable def conductorLift (r : ZMod M) : ZMod (addOrderOf r) →+ ZMod M :=
  ZMod.lift (addOrderOf r) ⟨zmultiplesHom (ZMod M) r, by
    change (addOrderOf r : ℤ) • r = 0
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp dvd_rfl⟩

omit [NeZero M] in
theorem conductorLift_injective (r : ZMod M) : Function.Injective (conductorLift r) := by
  apply (ZMod.lift_injective (addOrderOf r)).mpr
  intro j h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (addOrderOf_dvd_iff_zsmul_eq_zero.mpr h)

noncomputable def conductorChar (r : ZMod M) : AddChar (ZMod (addOrderOf r)) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (conductorLift r)

theorem conductorChar_primitive (r : ZMod M) : (conductorChar r).IsPrimitive := by
  have inj : Function.Injective (conductorChar r) :=
    ZMod.injective_stdAddChar.comp (conductorLift_injective r)
  intro a ha hbad
  apply ha
  apply inj
  have h := DFunLike.congr_fun hbad 1
  simpa [AddChar.mulShift_apply] using h

noncomputable def reduceMod {k : ℕ} (h : k ∣ M) : ZMod M →+* ZMod k :=
  ZMod.castHom h (ZMod k)

theorem conductorLift_reduce (r x : ZMod M) : conductorLift r (reduceMod (conductor_dvd r) x) = r*x := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, conductorLift, ZMod.lift_coe]
  simp [zmultiplesHom_apply, zsmul_eq_mul, mul_comm]

theorem conductorChar_reduce (r x : ZMod M) :
    conductorChar r (reduceMod (conductor_dvd r) x) = ZMod.stdAddChar (r*x) :=
  congrArg ZMod.stdAddChar (conductorLift_reduce r x)

noncomputable def empirical {ι β : Type*} [DecidableEq β] (S : Finset ι) (f : ι → β) (y : β) : ℝ :=
  ((S.filter (fun i => f i = y)).card : ℝ) / S.card

theorem empirical_nonneg {ι β : Type*} [DecidableEq β] (S : Finset ι) (f : ι → β) (y : β) :
    0 ≤ empirical S f y := by unfold empirical; positivity

theorem empirical_total {ι β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset ι) (hs : S.Nonempty) (f : ι → β) : ∑ y, empirical S f y = 1 := by
  have count : (∑ y : β, (S.filter (fun i => f i = y)).card) = S.card := by
    simpa using Finset.sum_fiberwise S f (fun _ => (1 : ℕ))
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  unfold empirical
  rw [← Finset.sum_div, ← Nat.cast_sum, count, div_self hn]

theorem empirical_integral {ι β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset ι) (f : ι → β) (g : β → ℂ) :
    (∑ y : β, (empirical S f y : ℂ)*g y) = (S.card : ℂ)⁻¹ * ∑ i ∈ S, g (f i) := by
  rw [← Finset.sum_fiberwise S f (fun i => g (f i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have eqS : (∑ i ∈ S.filter (fun i => f i = y), g (f i)) =
      ∑ _i ∈ S.filter (fun i => f i = y), g y := Finset.sum_congr rfl (fun i hi =>
    congrArg g (Finset.mem_filter.mp hi).2)
  simp only [eqS, Finset.sum_const, nsmul_eq_mul, empirical]
  push_cast
  ring

private theorem empirical_fourth {ι : Type*} {k : ℕ} [NeZero k]
    (S : Finset ι) (hs : S.Nonempty) (f : ι → ZMod k) (z : ZMod k)
    (hm : k^3 * (S.filter (fun i => f i = z)).card^4 ≤ S.card^4) :
    (k : ℝ)^3 * (empirical S f z)^4 ≤ 1 := by
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [empirical, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hp _), one_mul]
  exact_mod_cast hm

/-- The law of the product of two independent uniform finite samples. -/
noncomputable def productMass {ι γ : Type*} (S : Finset ι) (T : Finset γ)
    (X : ι → ZMod M) (Y : γ → ZMod M) : ZMod M → ℝ :=
  empirical (S.product T) (fun i => X i.1 * Y i.2)

theorem productMass_transform {ι γ : Type*} (S : Finset ι) (T : Finset γ)
    (X : ι → ZMod M) (Y : γ → ZMod M) (r : ZMod M) :
    transform ZMod.stdAddChar (fun z => (productMass S T X Y z : ℂ)) r =
      bilinear (conductorChar r) (empirical S (fun i => reduceMod (conductor_dvd r) (X i)))
        (empirical T (fun i => reduceMod (conductor_dvd r) (Y i))) := by
  let π := reduceMod (conductor_dvd r)
  let χ := conductorChar r
  have inner (x : ZMod (addOrderOf r)) :
      transform χ (fun y => (empirical T (fun i => π (Y i)) y : ℂ)) x =
        (T.card : ℂ)⁻¹ * ∑ j ∈ T, χ (x * π (Y j)) := by
    simp only [transform]
    simpa only [mul_comm (χ _)] using empirical_integral T (fun i => π (Y i)) (fun y => χ (x*y))
  have outer := empirical_integral S (fun i => π (X i))
    (fun x => transform χ (fun y => (empirical T (fun i => π (Y i)) y : ℂ)) x)
  have left := empirical_integral (S.product T) (fun i => X i.1 * Y i.2)
    (fun z => (ZMod.stdAddChar (r*z) : ℂ))
  unfold transform productMass bilinear
  rw [show (∑ z : ZMod M, ZMod.stdAddChar (r*z) * (empirical (S.product T) (fun i => X i.1 * Y i.2) z : ℂ)) = _
    from (by simpa only [mul_comm (ZMod.stdAddChar _)] using left), outer]
  have comp (x y : ZMod M) : χ (π x * π y) = ZMod.stdAddChar (r*(x*y)) := by
    rw [← map_mul]; exact conductorChar_reduce r (x*y)
  simp_rw [inner, comp]
  have hc : (S.product T).card = S.card*T.card := Finset.card_product _ _
  have hsum : (∑ i ∈ S.product T, ZMod.stdAddChar (r*(X i.1*Y i.2))) =
      ∑ i ∈ S, ∑ j ∈ T, ZMod.stdAddChar (r*(X i*Y j)) := Finset.sum_product _ _ _
  rw [hc, Nat.cast_mul, mul_inv_rev, hsum, ← Finset.mul_sum]
  ring

/-- For every exact conductor of the actual Fourier frequency, the two
projected finite-sample counts alone bound the sixteenth power of the coefficient. -/
theorem productMass_frequency_bound {ι γ : Type*} (S : Finset ι) (T : Finset γ)
    (hS : S.Nonempty) (hT : T.Nonempty) (X : ι → ZMod M) (Y : γ → ZMod M) (r : ZMod M)
    (hX : ∀ z, (addOrderOf r)^3 * (S.filter (fun i => reduceMod (conductor_dvd r) (X i) = z)).card^4 ≤ S.card^4)
    (hY : ∀ z, (addOrderOf r)^3 * (T.filter (fun i => reduceMod (conductor_dvd r) (Y i) = z)).card^4 ≤ T.card^4) :
    ((addOrderOf r : ℕ) : ℝ)^4 * ‖transform ZMod.stdAddChar (fun z => (productMass S T X Y z : ℂ)) r‖^16 ≤ 1 := by
  rw [productMass_transform]
  exact bilinear_pow_sixteen_le _ (conductorChar_primitive r) _ _ (empirical_nonneg _ _)
    (empirical_nonneg _ _) (empirical_total _ hS _) (empirical_total _ hT _)
    (fun z => empirical_fourth S hS _ z (hX z)) (fun z => empirical_fourth T hT _ z (hY z))

end Dedekind.DenseRing
