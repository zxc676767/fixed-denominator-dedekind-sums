import Dedekind.SquarefreeBlockGrowth
import Dedekind.PrimeConductorReduction

/-! # Prescribing a cleaned block and killing another via a two-block kernel -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.BlockGrowth

open Nonsplit (SL slCRT)
open DenseGroup (reduction)
open PrimeConductorReduction (reduction_comp reduction_surjective)

noncomputable section

theorem crt_left {a b : ℕ} (hc : a.Coprime b) (g : SL (a*b)) :
    ((slCRT hc) g).1=reduction (dvd_mul_right a b) g := by
  let π := (RingHom.fst (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hc).toRingHom
  change Matrix.SpecialLinearGroup.map π g=Matrix.SpecialLinearGroup.map _ g
  rw [show π=ZMod.castHom (dvd_mul_right a b) (ZMod a) from RingHom.ext_zmod _ _]

theorem crt_right {a b : ℕ} (hc : a.Coprime b) (g : SL (a*b)) :
    ((slCRT hc) g).2=reduction (dvd_mul_left b a) g := by
  let π := (RingHom.snd (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hc).toRingHom
  change Matrix.SpecialLinearGroup.map π g=Matrix.SpecialLinearGroup.map _ g
  rw [show π=ZMod.castHom (dvd_mul_left b a) (ZMod b) from RingHom.ext_zmod _ _]

/-- The two prescribed identity conditions may have common prime factors. -/
theorem simultaneous_lift {R e f h : ℕ} [NeZero R] [NeZero e] (he : e∣R) (hf : f∣R) (hh : h∣R)
    (hc : e.Coprime h) (hcf : e.Coprime f) (x : SL e) :
    ∃ y : SL R, reduction he y=x ∧ reduction hf y=1 ∧ reduction hh y=1 := by
  let v := R.gcd (h*f)
  have hv : v∣R := Nat.gcd_dvd_left ..
  have hfv : f∣v := Nat.dvd_gcd hf (dvd_mul_left f h)
  have hhv : h∣v := Nat.dvd_gcd hh (dvd_mul_right h f)
  have hev : e.Coprime v := (hc.mul_right hcf).coprime_dvd_right (Nat.gcd_dvd_right ..)
  letI : NeZero v := ⟨(Nat.pos_of_dvd_of_pos hv (NeZero.pos R)).ne'⟩
  have hdr := hev.mul_dvd_of_dvd_of_dvd he hv
  let z := (slCRT hev).symm (x,1)
  obtain ⟨y,hy⟩ := reduction_surjective hdr z
  have h₁ : reduction he y=x := by
    rw [←reduction_comp (dvd_mul_right e v) hdr,hy,←crt_left hev]
    exact congrArg Prod.fst ((slCRT hev).apply_symm_apply (x,1))
  have h₂ : reduction hv y=1 := by
    rw [←reduction_comp (dvd_mul_left v e) hdr,hy,←crt_right hev]
    exact congrArg Prod.snd ((slCRT hev).apply_symm_apply (x,1))
  exact ⟨y,h₁,by rw [←reduction_comp hfv hv,h₂,map_one],by rw [←reduction_comp hhv hv,h₂,map_one]⟩

/-- The other coordinates of the lift are immaterial: the bounded word
already has the required value on one block and identity on the other. -/
theorem pair_from_kernel {M R e f h N : ℕ} [NeZero M] [NeZero R] [NeZero e]
    (hR : R∣M) (he : e∣R) (hf : f∣R) (hh : h∣R) (hc : e.Coprime h) (hcf : e.Coprime f)
    (A : Set (SL M)) (hA : (reduction hh).ker.carrier ⊆ reduction hR '' (A^N)) (x : SL e) :
    ∃ z∈A^N, reduction (he.trans hR) z=x ∧ reduction (hf.trans hR) z=1 := by
  obtain ⟨y,hy₁,hy₂,hy₃⟩ := simultaneous_lift he hf hh hc hcf x
  obtain ⟨z,hz,heq⟩ := hA (show y∈(reduction hh).ker from hy₃)
  exact ⟨z,hz,by rw [←reduction_comp he hR,heq,hy₁],by rw [←reduction_comp hf hR,heq,hy₂]⟩

end
end Dedekind.BlockGrowth
