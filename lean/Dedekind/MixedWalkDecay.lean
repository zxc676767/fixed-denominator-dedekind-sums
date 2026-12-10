import Dedekind.MixedWalkProjection
import Dedekind.PrimeConductorReduction

/-! # Spectral decay of the true short walk on a coprime extension of a seven-power modulus -/

open Filter
open scoped Classical Topology

namespace Dedekind.MixedWalk

open Nonsplit (SL slCRT)
open SpectralFlattening (Unitary Irreducible)
open SpectralShortWalk (operator sigma)
open DenseGroup (reduction)

universe u

noncomputable section

theorem eventual_power (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, [NeZero r] → (r:ℝ) ≤ ((7:ℝ)^n)^(ζ/3) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL (r*7^n)) V),
        Unitary ρ → Irreducible ρ →
      ‖operator ρ (sigma (7^(n/L)) (r*7^n))‖^(2^(k+1)) ≤
        ((7:ℝ)^n)^ζ / Real.sqrt (Module.finrank ℂ V : ℝ) := by
  obtain ⟨k,hk⟩ := eventual_flattening_multiples L hL (ζ/2) (by positivity)
  refine ⟨k,?_⟩
  filter_upwards [hk] with n hn
  intro r _ hr V _ _ _ _ ρ hu hi
  let E := (7:ℝ)^n
  have hE : 0 < E := by dsimp [E]; positivity
  let M := r*7^n
  have hM : (M:ℝ)=(r:ℝ)*E := by simp [M,E]
  have hc : (Fintype.card (SL M):ℝ) ≤ ((r:ℝ)*E)^3 := by
    rw [←hM]; exact_mod_cast (Nat.card_eq_fintype_card (α:=SL M)).symm.trans_le
      (SLCardinality.sl_card_upper M (Nat.mul_pos (NeZero.pos r) (by positivity)))
  have hroot : Real.sqrt (((r:ℝ)*E)^3) ≤ E^(3/2+ζ/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul (by positivity),Real.mul_rpow (by positivity) hE.le]
    have hR := Real.rpow_le_rpow (Nat.cast_nonneg r) hr (show 0≤(3:ℝ)*(1/2) by norm_num)
    apply (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hE.le _)).trans_eq
    change (E^(ζ/3))^((3:ℝ)*(1/2))*E^((3:ℝ)*(1/2)) = _
    rw [←Real.rpow_mul hE.le,←Real.rpow_add hE]; congr 1; ring
  rw [←SpectralShortWalk.norm_shortWalk_doubles (7^(n/L)) (r*7^n) ρ hu]
  apply SpectralFlattening.fourierOperator_norm_le_of_flattening ρ hu hi _
    (Nat.cast_pos.mpr Module.finrank_pos) le_rfl
  rw [SpectralShortWalk.countingL2_real]
  calc
    _ ≤ E^(3/2+ζ/2)*E^(-(3/2:ℝ)+ζ/2) := mul_le_mul
      ((Real.sqrt_le_sqrt hc).trans hroot) (hn M (dvd_mul_left _ _))
      (Real.sqrt_nonneg _) (Real.rpow_nonneg hE.le _)
    _ = E^ζ := by rw [←Real.rpow_add hE]; congr 1; ring

/-- The bound is uniform even when the cofactor increases by the displayed fixed power. -/
theorem eventual_dimension (L : ℕ) (hL : 0<L) (θ : ℝ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, [NeZero r] →
      (r:ℝ) ≤ ((7:ℝ)^n)^((θ/4)/3) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL (r*7^n)) V),
        Unitary ρ → Irreducible ρ → ((7:ℝ)^n)^θ ≤ Module.finrank ℂ V →
        ‖operator ρ (sigma (7^(n/L)) (r*7^n))‖ ≤ ((7:ℝ)^n)^(-ε) := by
  obtain ⟨k,hk⟩ := eventual_power.{u} L hL (θ/4) (by positivity)
  let P : ℕ := 2^(k+1)
  have hP : 0<P := by dsimp [P]; positivity
  let ε := (θ/4)/(P:ℝ)
  refine ⟨ε,by dsimp [ε]; positivity,?_⟩
  filter_upwards [hk] with n hn
  intro r _ hr V _ _ _ _ ρ hu hi hdim
  let E := (7:ℝ)^n
  have hE : 0<E := by dsimp [E]; positivity
  have hs : Real.sqrt (E^θ)=E^(θ/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hE.le]; congr 1; ring
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hE.le _) hP.ne').mp
  calc
    _ ≤ E^(θ/4)/Real.sqrt (Module.finrank ℂ V:ℝ) := hn r hr ρ hu hi
    _ ≤ E^(θ/4)/Real.sqrt (E^θ) := div_le_div_of_nonneg_left (Real.rpow_nonneg hE.le _)
      (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hE _)) (Real.sqrt_le_sqrt hdim)
    _ = (E^(-ε))^P := by
      rw [hs,←Real.rpow_sub hE,←Real.rpow_mul_natCast hE.le]
      congr 1; dsimp [ε]; field_simp; ring

private theorem crt_fst {a b : ℕ} (hc : a.Coprime b) (g : SL (a*b)) :
    ((slCRT hc) g).1 = reduction (dvd_mul_right a b) g := by
  let π := (RingHom.fst (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hc).toRingHom
  change Matrix.SpecialLinearGroup.map π g = Matrix.SpecialLinearGroup.map _ g
  rw [show π=ZMod.castHom (dvd_mul_right a b) (ZMod a) from RingHom.ext_zmod _ _]

private theorem crt_snd {a b : ℕ} (hc : a.Coprime b) (g : SL (a*b)) :
    ((slCRT hc) g).2 = reduction (dvd_mul_left b a) g := by
  let π := (RingHom.snd (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hc).toRingHom
  change Matrix.SpecialLinearGroup.map π g = Matrix.SpecialLinearGroup.map _ g
  rw [show π=ZMod.castHom (dvd_mul_left b a) (ZMod b) from RingHom.ext_zmod _ _]

/-- Detecting a deep congruence kernel in the full product forces large dimension.
The restricted representation on the seven-power factor may be reducible. -/
theorem kernel_dimension {r n m : ℕ} [NeZero r] (hc : r.Coprime 7) (hm : m≤n)
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (SL (r*7^n)) V)
    (hd : ∃ g, reduction (Nat.mul_dvd_mul_left r (pow_dvd_pow 7 hm)) g=1 ∧ ρ g≠1) :
    7^(m+1) ≤ 8*Module.finrank ℂ V := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let e := slCRT (hc.pow_right n)
  let ι := e.symm.toMonoidHom.comp (MonoidHom.inr (SL r) (SL (7^n)))
  let hmn := pow_dvd_pow 7 hm
  let h := Nat.mul_dvd_mul_left r hmn
  obtain ⟨g,hg,hρ⟩ := hd
  have hfst : (e g).1=1 := by
    rw [crt_fst,←PrimeConductorReduction.reduction_comp (dvd_mul_right r (7^m)) h,hg,map_one]
  have hsnd : reduction hmn (e g).2=1 := by
    rw [crt_snd,PrimeConductorReduction.reduction_comp,
      ←PrimeConductorReduction.reduction_comp (dvd_mul_left (7^m) r) h,hg,map_one]
  have hi : ι (e g).2 = g := by
    apply e.injective
    change e (e.symm (1,(e g).2))=e g
    rw [e.apply_symm_apply]; exact Prod.ext hfst.symm rfl
  have hdet : ∃ z, reduction hmn z=1 ∧ (ρ.comp ι) z≠1 :=
    ⟨(e g).2,hsnd,by simpa only [MonoidHom.comp_apply,hi] using hρ⟩
  obtain ⟨s,_,hms,τ,_,hτ⟩ := PrimeConductorReduction.actual_conductor hm (ρ.comp ι) hdet
  exact (Nat.pow_le_pow_right (by decide : 0<7) hms).trans (Conductor.prime_power_dimension s τ hτ)

/-- Uniform high-conductor estimate for the two *independent, consecutive integer*
translations in the full residue ring, including both CRT coordinates. -/
theorem eventual_kernel_decay (L : ℕ) (hL : 0<L) (θ : ℝ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, [NeZero r] → r.Coprime 7 →
      (r:ℝ) ≤ ((7:ℝ)^n)^(θ/24) → ∀ {V : Type u} [NormedAddCommGroup V]
        [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
        (ρ : Representation ℂ (SL (r*7^n)) V), Unitary ρ → Irreducible ρ →
        ∀ (m : ℕ) (hm : m≤n), ((7:ℝ)^n)^θ ≤ (7:ℝ)^(m+1) →
        (∃ g, reduction (Nat.mul_dvd_mul_left r (pow_dvd_pow 7 hm)) g=1 ∧ ρ g≠1) →
        ‖operator ρ (sigma (7^(n/L)) (r*7^n))‖ ≤ ((7:ℝ)^n)^(-ε) := by
  obtain ⟨ε,hε,ht⟩ := eventual_dimension.{u} L hL (θ/2) (by positivity)
  have hgrow : Tendsto (fun n : ℕ => ((7:ℝ)^n)^(θ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<7))
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht,hgrow.eventually_ge_atTop 8] with n hn h8
  intro r _ hc hr V _ _ _ _ ρ hu hi m hm hcut hdet
  apply hn r (by simpa only [show θ/2/4/3=θ/24 by ring] using hr) ρ hu hi
  have hd : (7:ℝ)^(m+1) ≤ 8*(Module.finrank ℂ V:ℝ) := by
    exact_mod_cast kernel_dimension hc hm ρ hdet
  let E := (7:ℝ)^n
  have hE : 0<E := by dsimp [E]; positivity
  have hsplit : E^(θ/2)*E^(θ/2)=E^θ := by rw [←Real.rpow_add hE]; congr 1; ring
  have hbig : 8*E^(θ/2)≤E^θ := by
    rw [←hsplit]; exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hE.le _)
  change E^θ ≤ _ at hcut
  change E^(θ/2) ≤ _
  linarith

end
end Dedekind.MixedWalk
