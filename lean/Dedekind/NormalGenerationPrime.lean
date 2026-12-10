import Dedekind.NormalGeneration

/-! # Detecting a usable pivot in every noncentral prime-power matrix -/

open scoped Classical Pointwise
namespace Dedekind.NormalGeneration
open Nonsplit (SL)
open DenseGroup (U V)
noncomputable section

private theorem unit_of_nonzero_image {p e : ℕ} (hp : Nat.Prime p) (he : 0<e)
    (a : ZMod (p^e)) (ha : ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) a≠0) : IsUnit a := by
  letI : NeZero (p^e) := ⟨(pow_pos hp.pos e).ne'⟩
  rw [←a.natCast_zmod_val,ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right _
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  apply ha
  rw [←a.natCast_zmod_val,map_natCast,ZMod.natCast_eq_zero_iff]
  exact h

private theorem scalar_center {p : ℕ} (g : SL p) (hb : g 0 1=0) (hc : g 1 0=0)
    (hd : g 0 0=g 1 1) : g∈Subgroup.center (SL p) := by
  rw [Subgroup.mem_center_iff]
  intro a
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hb,hc,hd,mul_comm]

theorem prime_power {p e : ℕ} (hp : Nat.Prime p) (h7 : 7≤p) (he : 0<e) (x : SL (p^e))
    (hn : DenseGroup.reduction (dvd_pow_self p he.ne') x∉Subgroup.center (SL p))
    (g : SL (p^e)) : g∈NormalWord.letters x^28 := by
  letI : NeZero (p^e) := ⟨(pow_pos hp.pos e).ne'⟩
  letI : Fact p.Prime := ⟨hp⟩
  let R := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have h2p : (2:ZMod p)≠0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hnz : ∃ k : ZMod (p^e), R (x 1 0+k*(x 0 0-x 1 1)-k^2*x 0 1)≠0 := by
    by_contra! h
    have hc : R (x 1 0)=0 := by simpa using h 0
    have hplus : R (x 0 0)-R (x 1 1)-R (x 0 1)=0 := by simpa [hc] using h 1
    have hminus : -(R (x 0 0)-R (x 1 1))-R (x 0 1)=0 := by simpa [hc] using h (-1)
    have hz : (2:ZMod p)*R (x 0 1)=0 := by linear_combination -hplus-hminus
    have hb := (mul_eq_zero.mp hz).resolve_left h2p
    have ha : R (x 0 0)=R (x 1 1) := by linear_combination hplus+hb
    exact hn (scalar_center _ hb hc ha)
  obtain ⟨k,hk⟩ := hnz
  let y := V (p^e) k*x*V (p^e) (-k)
  have hy : y∈NormalWord.letters x := by
    have hv : V (p^e) (-k)=(V (p^e) k)⁻¹ := DenseGroup.shear_neg false _ _
    simpa only [y,hv] using NormalWord.conjugate_letter (V (p^e) k) (NormalWord.self_mem x)
  have hyc : IsUnit (y 1 0) :=
    unit_of_nonzero_image hp he _ (by simpa only [y,NormalMatrix.lower_change] using hk)
  have hc (v : ℕ) (hv : Nat.Prime v) (hlt : v<p) : v.Coprime p :=
    (Nat.coprime_primes hv hp).mpr hlt.ne
  have h15 : Nat.Coprime 15 p := (hc 3 (by decide) (by omega)).mul_left (hc 5 (by decide) (by omega))
  exact unit_pivot ((ZMod.isUnit_iff_coprime 2 _).mpr ((hc 2 (by decide) (by omega)).pow_right _))
    ((ZMod.isUnit_iff_coprime 15 _).mpr (h15.pow_right _)) hy hyc g

end
end Dedekind.NormalGeneration
