import Dedekind.PrimeConductorReduction
import Dedekind.SpectralShortWalk

/-! # Seven-power spectral decay from an observable action of the cutoff kernel -/

open Filter
open scoped Topology

namespace Dedekind.PrimeConductorReduction

open Nonsplit (SL)
open SpectralFlattening (Unitary Irreducible)
open SpectralShortWalk (operator sigma)

universe u

/-- The saving applies as soon as the cutoff kernel acts nontrivially.
An eigenbasis or a factorization at an asserted conductor is unnecessary. -/
theorem eventual_kernel_detection_decay (L : ℕ) (hL : 0<L) (θ : ℝ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V]
      [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (ρ : Representation ℂ (SL (7^n)) V), Unitary ρ → Irreducible ρ →
      ∀ (m : ℕ) (hm : m≤n), ((7:ℝ)^n)^θ ≤ (7:ℝ)^(m+1) →
      (∃ g, DenseGroup.reduction (pow_dvd_pow 7 hm) g=1 ∧ ρ g≠1) →
      ‖operator ρ (sigma (7^(n/L)) (7^n))‖ ≤ ((7:ℝ)^n)^(-ε) := by
  obtain ⟨ε,hε,ht⟩ := SpectralShortWalk.eventual_high_conductor_decay.{u} L hL θ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with n hn
  intro V _ _ _ _ ρ hu hi m hm hcut hd
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨r,hr,hbig,τ,hτ,hlast⟩ := actual_conductor hm ρ hd
  exact hn ρ hu hi ⟨r,hr,⟨τ,hτ,hlast⟩,hcut.trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤7) hbig)⟩

end Dedekind.PrimeConductorReduction
