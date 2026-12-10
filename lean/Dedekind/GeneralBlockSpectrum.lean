import Dedekind.GeneralBlockSpectrumScale
import Dedekind.GeneralCRTObstruction
import Dedekind.ShortWalkCofactor

/-! # Full-modulus flattening and spectral decay from the finite prime-field input -/

open Filter
open scoped Topology
namespace Dedekind.GeneralCRT
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)
open BlockGrowth (expenseAt smoothLoss blockCost)
noncomputable section

/-- The convolution depth is uniform over all original composite moduli and
all translation interval lengths at this power scale. -/
theorem eventual_flattening_of_field {w D : ℕ} {c : ℝ} (field : PrimeFieldInput w D c)
    (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (H : ℕ) [NeZero H], q^4≤H^L →
      l2 (doubles (empirical (shortWalk H q)) k)≤(q:ℝ)^(-(3/2:ℝ)+ζ) := by
  let N := wordBound L w
  let J := expenseAt L N
  let a := (1:ℝ)/(factorLimit L:ℝ)
  have ha : 0<a := by dsimp [a,factorLimit]; positivity
  obtain ⟨δ,hδ,hδJ,hδB⟩ := choose_scale ζ a hζ ha J (primeExpense D)
  let β := 3/2-ζ
  obtain ⟨k,hk⟩ := exists_nat_ge (β/δ)
  have hk' : β≤(k:ℝ)*δ := (div_le_iff₀ hδ).mp hk
  have ht := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  refine ⟨k,?_⟩
  filter_upwards [BlockGrowth.small_losses hδ,ht.eventually_gt_atTop ((8:ℝ)^16),
    ht.eventually_gt_atTop c,ht.eventually_ge_atTop ((6:ℝ)^(8*L)),eventually_gt_atTop 1] with q hl h₈ hc hK hq
  intro _ H _ hsize
  have hqp : (0:ℝ)<q := Nat.cast_pos.mpr (by omega)
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq.le
  let z := (q:ℝ)^δ
  let C := (q:ℝ)^(12480*δ)
  have hC : 0<C := Real.rpow_pos_of_pos hqp _
  have he : C=z^12480 := by dsimp [C,z]; rw [mul_comm (12480:ℝ) δ]; exact Real.rpow_mul_natCast hqp.le δ 12480
  have tests (p : ℕ) (hp : p∈largePrimes q H L) :
      7≤p ∧ (8:ℝ)^16*(blockCost q C)^96<p ∧ c*C^D < min (H:ℝ) (p:ℝ) := by
    rw [he]
    apply prime_costs q H p D c z hl.1 h₈ hc hl.2.1 hl.2.2
    calc
      _ = (q:ℝ)^(δ*(primeExpense D:ℝ)) := (Real.rpow_mul_natCast hqp.le δ (primeExpense D)).symm
      _ ≤ (q:ℝ)^a := Real.rpow_le_rpow_of_exponent_le hq₁ hδB
      _ ≤ _ := lower_cut hq hL hsize hp
  have budget : C^N*smoothLoss q L C≤(q:ℝ)^(3-2*β) := by
    rw [he]
    apply (BlockGrowth.loss_at_scale N hl.1 hl.2.1 hl.2.2 hK).trans
    rw [←Real.rpow_mul_natCast hqp.le]
    apply Real.rpow_le_rpow_of_exponent_le hq₁
    change δ*(J:ℝ)≤3-2*(3/2-ζ)
    linarith only [hδJ,hζ]
  have step (j : ℕ) (hh : (q:ℝ)^(-β)<l2 (doubles (empirical (shortWalk H q)) j)) :
      l2 (doubles (empirical (shortWalk H q)) (j+1))≤(q:ℝ)^(-δ)*l2 (doubles (empirical (shortWalk H q)) j) := by
    apply PrimePowerFlattening.doubling_of_norm_obstruction j hqp (by linarith only [hl.1]) _ hh
    intro A g _ _ hA hsz hmass
    exact (norm_of_field_input field hq hL hsize j A g hC hA hsz hmass (fun p hp => (tests p hp).1)
      (fun p hp => (tests p hp).2.1) (fun p hp => (tests p hp).2.2)).trans budget
  have hfin := ProjectedWalk.doubling_exponent (f:=empirical (shortWalk H q))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) (q:ℝ) δ β hq₁ k hk'
    (fun j _ => step j)
  simpa only [β,neg_sub,neg_add_eq_sub] using hfin

/-- The exponent in the interval length is arbitrary and its constant
does not depend on the arithmetic form of the modulus. -/
theorem interval_flattening_of_field {w D : ℕ} {c : ℝ} (field : PrimeFieldInput w D c) :
    IntervalFlattening.Along id := by
  intro κ hκ ζ hζ
  obtain ⟨L,hbig⟩ := exists_nat_ge (4/κ)
  have hL : 0<L := Nat.cast_pos.mp ((div_pos (by norm_num) hκ).trans_le hbig)
  have hLκ : 4≤κ*(L:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hκ).mp hbig
  obtain ⟨k,hk⟩ := eventual_flattening_of_field field L hL ζ hζ
  refine ⟨k,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with q hq h₁
  intro _ H _ hH
  letI : NeZero q := ⟨Nat.ne_of_gt h₁⟩
  apply hq H
  have hpos : (0:ℝ)<q := Nat.cast_pos.mpr h₁
  have hs : (q:ℝ)^4≤(H:ℝ)^L := calc
    _ = (q:ℝ)^(4:ℝ) := (Real.rpow_ofNat _ 4).symm
    _ ≤ (q:ℝ)^(κ*(L:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁) hLκ
    _ = ((q:ℝ)^κ)^L := Real.rpow_mul_natCast hpos.le κ L
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hpos.le _) hH L
  exact_mod_cast hs

theorem dimension_of_field {w D : ℕ} {c : ℝ} (field : PrimeFieldInput w D c) :
    FullModulus.DimensionDecayAlong id := (interval_flattening_of_field field).dimension

end
end Dedekind.GeneralCRT
