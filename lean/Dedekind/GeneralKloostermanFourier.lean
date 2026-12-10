import Dedekind.GeneralKloostermanEnergy
import Dedekind.DenseRingFourier

/-! # The classical elementary fourth-moment bound for complete Kloosterman sums -/

open Finset
open scoped BigOperators Classical

namespace Dedekind.GeneralKloosterman

noncomputable section

variable {q : ℕ} [NeZero q]

def ksum (χ : AddChar (ZMod q) ℂ) (a b : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, χ (a*u.val+b*(u⁻¹).val)

private def count (s t : ZMod q) : ℕ := Nat.card {p : UnitPair q // pairSum p=(s,t)}

private theorem push_sum {A B K : Type*} [Fintype A] [Fintype B] [Semiring K] (f : A→B) (g : B→K) :
    (∑ i : A, g (f i)) = ∑ j : B, g j * (Nat.card {i : A // f i=j} : ℕ) := by
  calc
    _ = ∑ p : (Σ j : B, {i : A // f i=j}), g (f ((Equiv.sigmaFiberEquiv f) p)) :=
      ((Equiv.sigmaFiberEquiv f).sum_comp (fun i => g (f i))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Equiv.sigmaFiberEquiv_apply]
      calc
        _ = ∑ _i : {i : A // f i=j}, g j := Finset.sum_congr rfl (fun i _ => congrArg g i.property)
        _ = _ := by simp [Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_comm]

private theorem square_as_transform (χ : AddChar (ZMod q) ℂ) (a b : ZMod q) :
    (ksum χ a b)^2 =
      DenseRing.transform χ (fun s => DenseRing.transform χ (fun t => (count s t : ℂ)) b) a := by
  let W := fun z : ZMod q × ZMod q => χ (a*z.1) * χ (b*z.2)
  have hrow : (ksum χ a b)^2 = ∑ p : UnitPair q, W (pairSum p) := by
    simp only [ksum,pow_two,Finset.sum_mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    dsimp [W,pairSum]
    rw [← χ.map_add_eq_mul,← χ.map_add_eq_mul]
    congr 1
    ring
  rw [hrow,push_sum]
  simp only [Fintype.sum_prod_type,DenseRing.transform,Finset.mul_sum,W,count,mul_assoc]

private theorem counts_sq : (∑ s : ZMod q, ∑ t : ZMod q, (count s t)^2) = energy q := by
  let e : (Σ p : UnitPair q, {r : UnitPair q // pairSum r=pairSum p}) ≃ Collision q := {
    toFun := fun a => ⟨(a.2.val,a.1),a.2.property⟩
    invFun := fun a => ⟨a.val.2,a.val.1,a.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  change (∑ s : ZMod q, ∑ t : ZMod q, (Nat.card {p : UnitPair q // pairSum p=(s,t)})^2) = _
  rw [← Fintype.sum_prod_type (f:=fun z : ZMod q × ZMod q => (Nat.card {p : UnitPair q // pairSum p=z})^2)]
  rw [CoarseLayer.sum_squared_fibers,← Nat.card_sigma,Nat.card_congr e]
  rfl

/-- The full two-frequency fourth moment equals q² times the number of ordered
additive collisions of the actual inverse graph. -/
theorem fourth_moment (χ : AddChar (ZMod q) ℂ) (hχ : χ.IsPrimitive) :
    (∑ a : ZMod q, ∑ b : ZMod q, ‖ksum χ a b‖^4) = (q:ℝ)^2*(energy q:ℝ) := by
  let T := fun (s b : ZMod q) => DenseRing.transform χ (fun t => (count s t : ℂ)) b
  have hpow (a b : ZMod q) : ‖ksum χ a b‖^4 =
      ‖DenseRing.transform χ (fun s => T s b) a‖^2 := by
    rw [← square_as_transform (χ:=χ)]
    rw [norm_pow,←pow_mul]
  simp_rw [hpow]
  rw [Finset.sum_comm]
  simp_rw [DenseRing.transform_energy χ hχ]
  rw [← Finset.mul_sum,Finset.sum_comm]
  change (q:ℝ)*(∑ s : ZMod q, ∑ b : ZMod q,
    ‖DenseRing.transform χ (fun t => (count s t : ℂ)) b‖^2) = _
  simp_rw [DenseRing.transform_energy χ hχ]
  rw [← Finset.mul_sum]
  have he : (∑ s : ZMod q,∑ t : ZMod q, ‖(count s t : ℂ)‖^2) = (energy q:ℝ) := by
    simp only [Complex.norm_natCast]
    exact_mod_cast counts_sq (q:=q)
  rw [he]
  ring

private def orbit (a b : ZMod q) (u : (ZMod q)ˣ) : ZMod q × ZMod q :=
  (a*u.val,b*(u⁻¹).val)

omit [NeZero q] in
private theorem orbit_injective {a b : ZMod q} (hab : IsCoprime a b) :
    Function.Injective (orbit a b) := by
  intro u v h
  have h₁ : a*u.val=a*v.val := congrArg Prod.fst h
  have hi : b*(u⁻¹).val=b*(v⁻¹).val := congrArg Prod.snd h
  have hc (s t : (ZMod q)ˣ) : (b*(s⁻¹).val)*(s.val*t.val)=b*t.val := by
    calc
      _ = b*((s⁻¹).val*s.val)*t.val := by ring
      _ = _ := by simp
  have h₂ : b*u.val=b*v.val := by rw [← hc v u, ← hi, mul_comm v.val, hc]
  obtain ⟨m,n,hmn⟩ := hab
  apply Units.ext
  calc
    _ = (m*a+n*b)*u.val := by rw [hmn,one_mul]
    _ = (m*a+n*b)*v.val := by simp only [add_mul,mul_assoc,h₁,h₂]
    _ = _ := by rw [hmn,one_mul]

theorem ksum_orbit (χ : AddChar (ZMod q) ℂ) (a b : ZMod q) (v : (ZMod q)ˣ) :
    ksum χ (a*v.val) (b*(v⁻¹).val) = ksum χ a b := by
  calc
    _ = ∑ u : (ZMod q)ˣ, χ (a*(v*u).val+b*((v*u)⁻¹).val) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [Units.val_mul,mul_inv_rev]
      congr 1
      ring
    _ = _ := Equiv.sum_comp (Equiv.mulLeft v) (fun u : (ZMod q)ˣ => χ (a*u.val+b*(u⁻¹).val))

/-- No primality or invertibility of one separate coefficient is required.
The frequency pair generates the unit ideal of the residue ring. -/
theorem primitive_ksum_fourth (χ : AddChar (ZMod q) ℂ) (hχ : χ.IsPrimitive)
    {a b : ZMod q} (hab : IsCoprime a b) :
    (q.totient:ℝ)*‖ksum χ a b‖^4 ≤ 2*(q:ℝ)^4*(q.divisors.card:ℝ)^2 := by
  let F := fun z : ZMod q × ZMod q => ‖ksum χ z.1 z.2‖^4
  let emb : (ZMod q)ˣ ↪ ZMod q × ZMod q := ⟨orbit a b,orbit_injective hab⟩
  calc
    _ = ∑ u : (ZMod q)ˣ, F (emb u) := by
      change _ = ∑ u : (ZMod q)ˣ, ‖ksum χ (a*u.val) (b*(u⁻¹).val)‖^4
      simp only [ksum_orbit,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ = ∑ z ∈ univ.map emb, F z := (Finset.sum_map ..).symm
    _ ≤ ∑ z : ZMod q × ZMod q, F z := Finset.sum_le_univ_sum_of_nonneg fun _ => by dsimp [F]; positivity
    _ = (q:ℝ)^2*(energy q:ℝ) := by rw [Fintype.sum_prod_type]; exact fourth_moment χ hχ
    _ ≤ (q:ℝ)^2*(2*((q:ℝ)*(q.divisors.card:ℝ))^2) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hyperbola_energy_le q) (by positivity)
    _ = _ := by ring

/-- A nonprimitive first coefficient costs only its gcd with the modulus,
uniformly over the other coefficient. -/
theorem ksum_fourth_le (χ : AddChar (ZMod q) ℂ) (hχ : χ.IsPrimitive) (a b : ZMod q) :
    (q.totient:ℝ)*‖ksum χ a b‖^4 ≤ 2*(q:ℝ)^4*(q.divisors.card:ℝ)^2*(q.gcd a.val:ℝ) := by
  let F := fun z : ZMod q × ZMod q => ‖ksum χ z.1 z.2‖^4
  have hf (z : ZMod q × ZMod q) : Nat.card {u : (ZMod q)ˣ // orbit a b u=z} ≤ q.gcd a.val := by
    let f : {u : (ZMod q)ˣ // orbit a b u=z} → {x : ZMod q // a*x=z.1} :=
      fun u => ⟨u.val.val,congrArg Prod.fst u.property⟩
    apply (Nat.card_le_card_of_injective f _).trans (linear_fiber_card_le a z.1)
    intro u v huv
    exact Subtype.ext (Units.ext (congrArg Subtype.val huv))
  calc
    _ = ∑ u : (ZMod q)ˣ, F (orbit a b u) := by
      change _ = ∑ u : (ZMod q)ˣ, ‖ksum χ (a*u.val) (b*(u⁻¹).val)‖^4
      simp only [ksum_orbit,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ = _ := push_sum (orbit a b) F
    _ ≤ ∑ z : ZMod q × ZMod q, F z*(q.gcd a.val:ℝ) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hf z) (by dsimp [F]; positivity))
    _ = ((q:ℝ)^2*(energy q:ℝ))*(q.gcd a.val:ℝ) := by
      rw [← Finset.sum_mul,Fintype.sum_prod_type]
      exact congrArg (fun x : ℝ => x*(q.gcd a.val:ℝ)) (fourth_moment χ hχ)
    _ ≤ ((q:ℝ)^2*(2*((q:ℝ)*(q.divisors.card:ℝ))^2))*(q.gcd a.val:ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hyperbola_energy_le q) (by positivity)) (by positivity)
    _ = _ := by ring

end
end Dedekind.GeneralKloosterman
