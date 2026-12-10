import Dedekind.NormalKernelPair
import Dedekind.SquarefreeBlockLift

/-! # Preserving a fixed principal kernel when adjoining larger prime powers -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.GeneralCRT

open Nonsplit (SL slCRT)
open DenseGroup (reduction)
open PrimeConductorReduction (reduction_comp)

noncomputable section

def attachLength := 2688*141

/-- The new prime-power coordinate is prescribed without increasing the level
of the already-covered principal kernel. The factor `k⁹⁶` is uniform in the
previous modulus and the exponent `e`. -/
theorem attach {M d k p e : ℕ} [NeZero M] (hdM : d∣M) (hk : k∣d) (hpeM : p^e∣M)
    (hp : p.Prime) (h7 : 7≤p) (he : 0<e) (hsmall : ∀ l∈d.primeFactors,l<p)
    (hnum : 8^16*k^96<p) (P : Set (SL M)) (h1 : 1∈P) (hs : P⁻¹=P)
    (hbig : ∀ t : SL (p^e),∃ x∈P,reduction hpeM x=t)
    (hK : (reduction hk).ker.carrier⊆reduction hdM '' P) :
    ∃ hfull : d*p^e∣M, (reduction (hk.trans (dvd_mul_right d (p^e)))).ker.carrier ⊆
      reduction hfull '' (P^attachLength) := by
  have hd := Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero k := ⟨(Nat.pos_of_dvd_of_pos hk hd).ne'⟩
  letI : NeZero (d*p^e) := ⟨(Nat.mul_pos hd (pow_pos hp.pos e)).ne'⟩
  have hc : d.Coprime (p^e) := (hp.coprime_iff_not_dvd.mpr (fun hh => (hsmall p (Nat.mem_primeFactors.mpr ⟨hp,hh,hd.ne'⟩)).false)).symm.pow_right _
  have hfull := hc.mul_dvd_of_dvd_of_dvd hdM hpeM
  let left := dvd_mul_right d (p^e)
  let right := dvd_mul_left (p^e) d
  have hV : (Fintype.card (SL (p^e)))^32*8^16*k^96<p*(univ : Finset (SL (p^e))).card^32 := by
    rw [card_univ,show Fintype.card (SL (p^e))^32*8^16*k^96=(8^16*k^96)*Fintype.card (SL (p^e))^32 by ring]
    exact Nat.mul_lt_mul_of_pos_right hnum (pow_pos Fintype.card_pos _)
  refine ⟨hfull,?_⟩
  intro z hz
  have hz' : reduction left z∈(reduction hk).ker := (reduction_comp hk left z).trans hz
  obtain ⟨y,hy,hybig,hysmall⟩ := NormalGeneration.independent_kernel hp h7 he hd hk hsmall
    (reduction hpeM) (reduction hdM) P h1 hs univ (fun t _ => hbig t) hV (fun b hb => hK hb)
    (reduction right z) (reduction left z) hz'
  refine ⟨y,hy,?_⟩
  apply (slCRT hc).injective
  apply Prod.ext
  · rw [BlockGrowth.crt_left,BlockGrowth.crt_left,reduction_comp]; exact hysmall
  · rw [BlockGrowth.crt_right,BlockGrowth.crt_right,reduction_comp]; exact hybig

end
end Dedekind.GeneralCRT
