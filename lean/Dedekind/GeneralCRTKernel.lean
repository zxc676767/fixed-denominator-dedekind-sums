import Dedekind.GeneralCRTAssemble
import Dedekind.GeneralCRTSmoothProjection
import Dedekind.NormalLayerTower

/-! # Reduction of general-modulus growth to individual prime-field projections -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.GeneralCRT

open Nonsplit (SL)
open DenseGroup (reduction)
open BlockGrowth (blockCost smoothLength smoothLossExponent)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)
open SmoothDepth (HasKernel)

noncomputable section

/-- The sole prime-field input used by the full CRT reduction. It concerns a
single large prime at a time, the actual walk, and words in its original BSG set. -/
def PrimeFieldInput (w D : ℕ) (c : ℝ) : Prop :=
  ∀ {q H : ℕ} [NeZero q] [NeZero H] (j : ℕ) (A : Finset (SL q)) (g : SL q) {C : ℝ},
    0<C → IsApproximateSubgroup C (A:Set (SL q)) →
    (A.card:ℝ)≤C/(l2 (doubles (empirical (shortWalk H q)) j))^2 →
    C⁻¹≤∑x∈({g}*A:Finset _),doubles (empirical (shortWalk H q)) j x →
    ∀ p,∀ hp : p∈q.primeFactors,7≤p → c*C^D < min (H:ℝ) (p:ℝ) →
      ∀ t : SL p,∃ z∈(A:Set (SL q))^w,reduction (Nat.dvd_of_mem_primeFactors hp) z=t

def wordBound (L w : ℕ) := max (smoothLength L) (w*NormalLayer.wordCost (factorLimit L))*attachLength^(factorLimit L)

/-- The large-prime hypotheses are individual residue-field projections. All
lifting depths, orderings, simultaneous representatives, and cardinal losses
on the original denominator are conclusions of the construction. -/
theorem kernel_of_field_covers {q H L w : ℕ} [NeZero q] [NeZero H] (hq : 1<q) (hL : 0<L)
    (hsize : q^4≤H^L) (j : ℕ) (A : Finset (SL q)) (g : SL q) {C : ℝ} (hC : 0<C)
    (hA : IsApproximateSubgroup C (A:Set (SL q)))
    (hmass : C⁻¹≤∑x∈({g}*A:Finset _),doubles (empirical (shortWalk H q)) j x)
    (h7 : ∀ p∈largePrimes q H L,7≤p)
    (hnum : ∀ p∈largePrimes q H L,(8:ℝ)^16*(blockCost q C)^96<p)
    (hfield : ∀ p,∀ hp : p∈largePrimes q H L,∀ t : SL p, ∃z∈(A:Set (SL q))^w,
      reduction (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1) z=t) :
    ∃ R k : ℕ,∃ hR : R∣q,∃ hk : k∣R, (k:ℝ)≤blockCost q C ∧
      (q:ℝ)≤(6:ℝ)^(8*L)*(R:ℝ)*(blockCost q C)^(smoothLossExponent L) ∧
      (reduction hk).ker.carrier ⊆ reduction hR '' ((A:Set (SL q))^(wordBound L w)) := by
  let m := smallMod q H L
  let s := largePrimes q H L
  let Y := part s q.factorization
  have heq : m*Y=q := split (by omega) H L
  have hm : m∣q := (dvd_mul_right m Y).trans heq.dvd
  have hsm (p : ℕ) (hp : p∈m.primeFactors) : p^(32*L)≤H := (mem_filter.mp (prime_small hp)).2
  obtain ⟨d,k,hd,hk,hkB,hmb,hK⟩ := smooth_projection hm hL hsize hsm j A g hC hA hmass
  have hbounds := large_bounds hq (L:=L) hsize
  let P := (A:Set (SL q))
  let E := factorLimit L
  let N := max (smoothLength L) (w*NormalLayer.wordCost E)
  have hp (p : ℕ) (h : p∈s) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hpos (p : ℕ) (h : p∈s) : 0<q.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_filter.mp h).1)
  have hpd (p : ℕ) : p^q.factorization p∣q := Nat.ordProj_dvd q p
  have hl (p : ℕ) (h : p∈s) (l : ℕ) (hl : l∈d.primeFactors) : l<p :=
    small_le_large (Nat.primeFactors_mono hd (Nat.pos_of_dvd_of_pos hm (NeZero.pos q)).ne' hl) h
  have hₙ (p : ℕ) (h : p∈s) : 8^16*k^96<p := by
    have hr : (8:ℝ)^16*(k:ℝ)^96<p := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hkB 96) (by positivity)).trans_lt (hnum p h)
    exact_mod_cast hr
  have hsmallK : HasKernel (P^N) k d := ⟨hk,hd.trans hm,fun z hz => by
    obtain ⟨x,hx,he⟩ := hK hz
    exact ⟨x,Set.pow_subset_pow_right hA.one_mem (le_max_left _ _) hx,he⟩⟩
  have hbig (p : ℕ) (h : p∈s) (t : SL (p^q.factorization p)) : ∃x∈P^N,reduction (hpd p) x=t := by
    obtain ⟨x,hx,hxt⟩ := NormalLayer.reduction_cover (hp p h) (by have := h7 p h; omega) (hpos p h)
      (hbounds.2 p h).1 (hpd p) P hA.one_mem hA.inv_eq_self w (hfield p h) t
    exact ⟨x,Set.pow_subset_pow_right hA.one_mem (le_max_right _ _) hx,hxt⟩
  obtain ⟨hkR,hR,hcover⟩ := assemble s q.factorization hp h7 hpos (fun p _ => hpd p) hl hₙ
    P hA.one_mem hA.inv_eq_self hsmallK hbig
  refine ⟨d*Y,k,hR,hkR,hkB,?_,?_⟩
  · have hh : (q:ℝ)=(m:ℝ)*(Y:ℝ) := by exact_mod_cast heq.symm
    rw [hh,Nat.cast_mul]
    calc
      _ ≤ ((6:ℝ)^(8*L)*(d:ℝ)*(blockCost q C)^(smoothLossExponent L))*(Y:ℝ) := mul_le_mul_of_nonneg_right hmb (Nat.cast_nonneg _)
      _ = _ := by ring
  · have hlen : N*attachLength^s.card≤wordBound L w := Nat.mul_le_mul_left N
      (Nat.pow_le_pow_right (by decide : 0<attachLength) hbounds.1)
    intro z hz
    obtain ⟨x,hx,hz⟩ := hcover hz
    exact ⟨x,Set.pow_subset_pow_right hA.one_mem hlen hx,hz⟩

end
end Dedekind.GeneralCRT
