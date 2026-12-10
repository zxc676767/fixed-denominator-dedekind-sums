import Dedekind.SquarefreeSmoothObstruction
import Dedekind.SpectralShortWalkOperator

/-! # High-dimensional short-translation decay for every sufficiently smooth denominator -/

open Filter
open scoped Topology

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)
open SpectralFlattening (Unitary Irreducible)
open SpectralShortWalk (operator sigma)

universe u
noncomputable section

def expenseAt (L N : ℕ) := 12480*N+(1+3+798800*(3*(smoothLossExponent L+1)))

theorem cost_at_scale {q : ℕ} {z : ℝ} (hc : 64≤z) (hτ : (q.divisors.card:ℝ)≤z)
    (hω : (8:ℝ)^q.primeFactors.card≤z) : blockCost q (z^12480)≤z^798800 := calc
  _ ≤ z^16*(z*z*(z^12480)^2)^32 := by dsimp [blockCost]; gcongr
  _ = _ := by ring

theorem loss_at_scale (N : ℕ) {q L : ℕ} {z : ℝ} (hc : 64≤z) (hτ : (q.divisors.card:ℝ)≤z)
    (hω : (8:ℝ)^q.primeFactors.card≤z) (hK : (6:ℝ)^(8*L)≤z) :
    (z^12480)^N*smoothLoss q L (z^12480) ≤ z^(expenseAt L N) := by
  have hB := cost_at_scale hc hτ hω
  have hb : 0≤blockCost q (z^12480) := by dsimp [blockCost]; positivity
  calc
    _ ≤ (z^12480)^N*(z*z^3*(z^798800)^(3*(smoothLossExponent L+1))) := by
      dsimp [smoothLoss]; gcongr
    _ = _ := by simp only [expenseAt,pow_add,pow_mul,pow_one]

/-- For every loss exponent a uniformly bounded convolution depth suffices.
The hypotheses concern the size of the largest prime and contain no bound on
its multiplicity or on the number of prime divisors. -/
theorem eventual_smooth_flattening (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (H : ℕ) [NeZero H],
      q^4≤H^L → (∀ p∈q.primeFactors,p^(32*L)≤H) →
      l2 (doubles (empirical (shortWalk H q)) k)≤(q:ℝ)^(-(3/2:ℝ)+ζ) := by
  let J := expenseAt L (smoothLength L)
  let δ := ζ/((J:ℝ)+1)
  let β := 3/2-ζ
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδJ : δ*(J:ℝ)≤2*ζ := by
    have he : δ*((J:ℝ)+1)=ζ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hδ,hζ]
  obtain ⟨k,hk⟩ := exists_nat_ge (β/δ)
  have hk' : β≤(k:ℝ)*δ := (div_le_iff₀ hδ).mp hk
  have ht := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  refine ⟨k,?_⟩
  filter_upwards [small_losses hδ,ht.eventually_ge_atTop ((6:ℝ)^(8*L)),eventually_ge_atTop 1] with q hl hK hq
  intro _ H _ hglobal hsmall
  have hqp : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq
  let C := (q:ℝ)^(12480*δ)
  have hC : 0<C := Real.rpow_pos_of_pos hqp _
  have hbound : C^(smoothLength L)*smoothLoss q L C≤(q:ℝ)^(3-2*β) := by
    have he : C=((q:ℝ)^δ)^12480 := by dsimp [C]; rw [mul_comm (12480:ℝ) δ]; exact Real.rpow_mul_natCast hqp.le δ 12480
    rw [he]
    apply (loss_at_scale (smoothLength L) hl.1 hl.2.1 hl.2.2 hK).trans
    rw [←Real.rpow_mul_natCast hqp.le]
    exact Real.rpow_le_rpow_of_exponent_le hq₁ (by dsimp [β]; linarith only [hδJ])
  have step (j : ℕ) (hh : (q:ℝ)^(-β)<l2 (doubles (empirical (shortWalk H q)) j)) :
      l2 (doubles (empirical (shortWalk H q)) (j+1))≤(q:ℝ)^(-δ)*l2 (doubles (empirical (shortWalk H q)) j) := by
    apply PrimePowerFlattening.doubling_of_norm_obstruction j hqp (by linarith only [hl.1]) _ hh
    intro A g _ _ hA hs hm
    exact (smooth_obstruction hL hglobal hsmall j A g hC hA hs hm).trans hbound
  have he := ProjectedWalk.doubling_exponent (f:=empirical (shortWalk H q))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) (q:ℝ) δ β hq₁ k hk'
    (fun j _ => step j)
  simpa only [β,neg_sub,neg_add_eq_sub] using he

/-- The shifts range from zero through `floor(q^κ)`. For each positive `κ` and
dimension exponent `θ`, a fixed positive exponent for the largest prime factor
and a fixed polynomial spectral saving suffice for all sufficiently large `q`. -/
theorem eventual_dimension_smooth_at (L : ℕ) (hL : 0<L) (κ θ : ℝ) (hLκ : 4≤κ*(L:ℝ)) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q],
      (∀ p∈q.primeFactors,(p:ℝ)≤(q:ℝ)^(κ/((32*L:ℕ):ℝ))) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL q) V),
        Unitary ρ → Irreducible ρ → (q:ℝ)^θ≤Module.finrank ℂ V →
        ‖operator ρ (sigma (⌊(q:ℝ)^κ⌋₊+1) q)‖≤(q:ℝ)^(-ε) := by
  let η := κ/((32*L:ℕ):ℝ)
  obtain ⟨k,hk⟩ := eventual_smooth_flattening L hL (θ/4) (by positivity)
  let ε := (θ/4)/((2^(k+1):ℕ):ℝ)
  refine ⟨ε,by dsimp [ε]; positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with q he hq
  intro _ hsmall V _ _ _ _ ρ hu hi hd
  let H := ⌊(q:ℝ)^κ⌋₊+1
  have hqp : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq
  have hf : (q:ℝ)^κ≤(H:ℝ) := by dsimp [H]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hglobal : q^4≤H^L := by
    have hh : (q:ℝ)^4≤(H:ℝ)^L := calc
      _ = (q:ℝ)^(4:ℝ) := (Real.rpow_ofNat _ 4).symm
      _ ≤ (q:ℝ)^(κ*(L:ℝ)) := Real.rpow_le_rpow_of_exponent_le hq₁ hLκ
      _ = ((q:ℝ)^κ)^L := Real.rpow_mul_natCast hqp.le κ L
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hqp.le _) hf L
    exact_mod_cast hh
  have hp (p : ℕ) (h : p∈q.primeFactors) : p^(32*L)≤H := by
    have hh : (p:ℝ)^(32*L)≤(H:ℝ) := calc
      _ ≤ ((q:ℝ)^η)^(32*L) := pow_le_pow_left₀ (Nat.cast_nonneg _) (hsmall p h) _
      _ = (q:ℝ)^κ := by rw [←Real.rpow_mul_natCast hqp.le]; congr 1; exact div_mul_cancel₀ _ (by positivity)
      _ ≤ _ := hf
    exact_mod_cast hh
  simpa only [ε,neg_div] using SpectralShortWalk.norm_of_counting_bound (he H hglobal hp) ρ hu hi hd

theorem eventual_dimension_smooth (κ θ : ℝ) (hκ : 0<κ) (hθ : 0<θ) :
    ∃ η : ℝ, 0<η ∧ ∃ ε : ℝ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q],
      (∀ p∈q.primeFactors,(p:ℝ)≤(q:ℝ)^η) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL q) V),
        Unitary ρ → Irreducible ρ → (q:ℝ)^θ≤Module.finrank ℂ V →
        ‖operator ρ (sigma (⌊(q:ℝ)^κ⌋₊+1) q)‖≤(q:ℝ)^(-ε) := by
  obtain ⟨L,hbig⟩ := exists_nat_ge (4/κ)
  have hL : 0<L := Nat.cast_pos.mp ((div_pos (by norm_num) hκ).trans_le hbig)
  have hLκ : 4≤κ*(L:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hκ).mp hbig
  exact ⟨κ/((32*L:ℕ):ℝ),by positivity,eventual_dimension_smooth_at.{u} L hL κ θ hLκ hθ⟩

end
end Dedekind.BlockGrowth
