import Dedekind.GeneralCRTFactors
import Dedekind.GeneralCRTAttach
import Dedekind.SmoothMixedDepthAnchor

/-! # Simultaneous kernel coverage over all larger prime powers in ascending order -/

open Finset
open scoped Pointwise Classical

namespace Dedekind.GeneralCRT

open Nonsplit (SL)
open DenseGroup (reduction)
open SmoothDepth (HasKernel)

noncomputable section

/-- A collection of prime powers with full individual projections can be
appended to an older principal kernel. The level is preserved throughout. -/
theorem assemble {M d k N : ℕ} [NeZero M] (s : Finset ℕ) (e : ℕ→ℕ)
    (hp : ∀ p∈s,p.Prime) (h7 : ∀ p∈s,7≤p) (he : ∀ p∈s,0<e p)
    (hd : ∀ p∈s,p^e p∣M) (hsmall : ∀ p∈s,∀ l∈d.primeFactors,l<p)
    (hnum : ∀ p∈s,8^16*k^96<p) (P : Set (SL M)) (h1 : 1∈P) (hs : P⁻¹=P)
    (hK : HasKernel (P^N) k d)
    (hbig : ∀ p,∀ h : p∈s,∀ v : SL (p^e p),∃x∈P^N,reduction (hd p h) x=v) :
    HasKernel (P^(N*attachLength^s.card)) k (d*part s e) := by
  have run (J : Finset ℕ) (hJ : J⊆s) : HasKernel (P^(N*attachLength^J.card)) k (d*part J e) := by
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      by_cases hn : J.Nonempty
      · let p := J.max' hn
        have hpJ : p∈J := J.max'_mem hn
        have hps := hJ hpJ
        let I := J.erase p
        have hIJ : I⊂J := erase_ssubset hpJ
        have hIs : I⊆s := (erase_subset p J).trans hJ
        obtain ⟨hk,hdM,hker⟩ := ih I hIJ hIs
        have hless (l : ℕ) (hl : l∈(d*part I e).primeFactors) : l<p := by
          have hlp := Nat.prime_of_mem_primeFactors hl
          rcases hlp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hl) with old|newer
          · exact hsmall p hps l (Nat.mem_primeFactors.mpr ⟨hlp,old,fun h => by rw [h,zero_mul] at hdM; exact (NeZero.ne M) (Nat.zero_dvd.mp hdM)⟩)
          · have hli := prime_of_part (fun t ht => hp t (hIs ht)) hlp newer
            exact lt_of_le_of_ne (J.le_max' l (mem_of_mem_erase hli)) (ne_of_mem_erase hli)
        let n := N*attachLength^I.card
        have hlen : 0<attachLength := by decide
        have hN : N≤n := Nat.le_mul_of_pos_right _ (pow_pos hlen _)
        have hP1 : (1:SL M)∈P^n := by simpa only [one_pow] using (Set.pow_mem_pow h1 : (1:SL M)^n∈P^n)
        have hPs : (P^n)⁻¹=P^n := by rw [←inv_pow,hs]
        have hfull (t : SL (p^e p)) : ∃ z∈P^n,reduction (hd p hps) z=t := by
          obtain ⟨z,hz,heq⟩ := hbig p hps t
          exact ⟨z,Set.pow_subset_pow_right h1 hN hz,heq⟩
        obtain ⟨hD,hjoint⟩ := attach hdM hk (hd p hps) (hp p hps) (h7 p hps) (he p hps)
          hless (hnum p hps) (P^n) hP1 hPs hfull hker
        have hout : HasKernel ((P^n)^attachLength) k ((d*part I e)*p^e p) :=
          ⟨hk.trans (dvd_mul_right _ _),hD,hjoint⟩
        have hpart : (d*part I e)*p^e p=d*part J e := by
          rw [mul_assoc]; exact congrArg (d*·) (Finset.prod_erase_mul J (fun t => t^e t) hpJ)
        have hcard : J.card=I.card+1 := by
          have hc := J.card_pos.mpr hn
          dsimp [I]; rw [card_erase_of_mem hpJ]; omega
        rw [hpart,←pow_mul] at hout
        simpa only [hcard,pow_succ,n,mul_assoc] using hout
      · have := not_nonempty_iff_eq_empty.mp hn
        subst J
        simpa [part] using hK
  exact run s (subset_refl _)

end
end Dedekind.GeneralCRT
