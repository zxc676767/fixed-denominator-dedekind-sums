import Dedekind.SevenEntireCountGeometry
import Dedekind.StoppedMaximumScale

/-! # Arithmetic transfer for the bounded generating function of all exceedances -/

open Finset Filter MeasureTheory
open scoped Classical Topology
namespace Dedekind.SevenEntire
open SevenOppositeMoments (stopped stopped_spec sum_stopped_pair sum_by_count cutoff_bounds)
open SevenFoldedCorrelation (endsProbability halfMass)
open SevenStoppedCorrelation (cutoff mass)
open StoppedCounts (level level_sub count_le_three_n polynomial_times_power)
open StoppedMaximum (logQ window)

noncomputable section

def sidePGF (h γ : ℝ) (Q B : ℕ) (z : ℝ) := ∑ w ∈ admissibleWords Q,
  z^(digitCount w B)*(γ*volume.real (realStoppedCell Q w ∩ Set.Iic h))

def endPGF (q Q B : ℕ) (z : ℝ) := average q fun a =>
  z^(digitCount (stopped Q (digits a q)) B)*z^(digitCount (stopped Q (digits a q).reverse) B)

def countPGF (q B : ℕ) (z : ℝ) := average q fun a => z^(digitCount (digits a q) B)

theorem pgf_omission {q Q B T : ℕ} (hq : 2≤q) (hQ : 1≤Q) (hlarge : Q*Q<q) (hTB : T≤B)
    {z : ℝ} (hz : z∈Gauss.unitInterval) :
    |countPGF q B z-endPGF q Q B z| ≤ ((omittedTail q Q T).card : ℝ)/(units q).card := by
  let O := omittedTail q Q T
  have hsub : O ⊆ units q := filter_subset ..
  let f := fun a => z^(digitCount (digits a q) B)
  let g := fun a => z^(digitCount (stopped Q (digits a q)) B)*z^(digitCount (stopped Q (digits a q).reverse) B)
  have hpoint (a : ℕ) (ha : a∈units q) : |f a-g a| ≤ (if a∈O then (1:ℝ) else 0) := by
    by_cases ho : a∈O
    · rw [if_pos ho]
      have hf : f a ∈ Set.Icc 0 1 := ⟨pow_nonneg hz.1 _,pow_le_one₀ hz.1 hz.2⟩
      have hg : g a ∈ Set.Icc 0 1 := by
        dsimp only [g]; rw [←pow_add]
        exact ⟨pow_nonneg hz.1 _,pow_le_one₀ hz.1 hz.2⟩
      exact abs_le.mpr ⟨by linarith [hf.1,hg.2],by linarith [hf.2,hg.1]⟩
    · simp only [if_neg ho,f,g,←pow_add,count_eq_ends_of_not_omitted hq ha hQ hlarge hTB ho,sub_self,abs_zero,le_refl]
  change |(∑ a∈units q, f a)/_ - (∑ a∈units q, g a)/_| ≤ _
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (units q).card),←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hpoint).trans ?_)
  rw [←Finset.sum_filter]
  have hf : (units q).filter (·∈O)=O := by ext a; exact mem_filter.trans ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  simp [hf,O]

private theorem full_level {Q B : ℕ} (i : ℕ) :
    (∑ w ∈ level Q B i, (1:ℝ)*volume.real (realStoppedCell Q w ∩ Set.Iic 1)) = mass Q (level Q B i) := by
  unfold mass
  apply sum_congr rfl
  intro w hw
  have had := level_sub Q B i hw
  have ha : realStoppedCell Q w ⊆ Set.Iic (1:ℝ) := fun _ hx =>
    hx.1.2.trans (wordEndpoints_bounds w (mem_admissibleWords.mp had).1).2.2
  rw [Set.inter_eq_left.mpr ha,one_mul,realStoppedCell_volume had]

private theorem test_error (U : ℕ) {z E : ℝ} (hz : z∈Gauss.unitInterval) (P : ℕ → ℕ → ℝ)
    (F G : ℕ → ℝ) (h : ∀ i j, |P i j-F i*G j|≤E) :
    |(∑ i∈range (U+1), ∑ j∈range (U+1), (z^i*z^j)*P i j)-
      (∑ i∈range (U+1), z^i*F i)*(∑ j∈range (U+1),z^j*G j)| ≤ ((U:ℝ)+1)^2*E := by
  let I := range (U+1)
  rw [sum_mul_sum,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i∈I, ∑ _j∈I, E := by
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro j _
      rw [show z^i*z^j*P i j-z^i*F i*(z^j*G j) = z^(i+j)*(P i j-F i*G j) by rw [pow_add]; ring,
        abs_mul,abs_of_nonneg (pow_nonneg hz.1 _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)).trans (h i j)
    _ = _ := by simp [I]; ring

/-- The two ends of the same rational expansion give asymptotically
independent bounded generating functions for each fixed depth exponent. -/
theorem end_pgf_transfer {α x z : ℝ} (hα : 0<α) (ha : α<1/2) (hx : 0<x) (hz : z∈Gauss.unitInterval) :
    Tendsto (fun n => let Q := cutoff α n; let B := window x n+1
      endPGF (7^n) Q B z-sidePGF 1 1 Q B z*sidePGF (1/2) 2 Q B z) atTop (𝓝 0) := by
  obtain ⟨η,hη,hcor⟩ := SevenFoldedCorrelation.eventual_ends_error α hα.le ha
  have hlim := (polynomial_times_power 2 hη).const_mul 2
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hcor,(StoppedMaximum.window_tendsto hx).eventually_ge_atTop 1] with n hn hN
  let Q := cutoff α n
  let B := window x n+1
  obtain ⟨hQ,hq⟩ := cutoff_bounds hα.le ha n
  have hb (w : List ℕ) (hw : w∈admissibleWords Q) : digitCount w B ≤ 3*n := count_le_three_n hq (by dsimp [B]; omega) hw
  let F := fun i => mass Q (level Q B i)
  let G := fun j => 2*halfMass Q (level Q B j)
  let P := fun i j => endsProbability (7^n) Q (level Q B i) (level Q B j)
  have hfar (i j : ℕ) : |P i j-F i*G j|≤352*((7:ℝ)^n)^(-η) := by
    change |endsProbability _ _ _ _-mass _ _*(2*halfMass _ _)|≤_
    rw [SevenStoppedCorrelation.mass_eq_volume _ (level_sub ..),SevenFoldedCorrelation.halfMass_eq_volume _ (level_sub ..)]
    exact hn _ _ (level_sub ..) (level_sub ..)
  have h₁ : sidePGF 1 1 Q B z=∑ i∈range (3*n+1), z^i*F i := by
    rw [sidePGF,sum_by_count Q B _ (fun i => z^i) _ hb]
    simp only [full_level,F]
  have h₂ : sidePGF (1/2) 2 Q B z=∑ j∈range (3*n+1), z^j*G j := by
    rw [sidePGF,sum_by_count Q B _ (fun i => z^i) _ hb]
    simp only [G,SevenOppositeMoments.half_sum _ (level_sub ..)]
  change ‖endPGF _ Q B z-sidePGF 1 1 Q B z*sidePGF (1/2) 2 Q B z‖ ≤ _
  rw [Real.norm_eq_abs,endPGF,sum_stopped_pair _ Q B B _ (fun i => z^i) (fun j => z^j) hQ hb hb,h₁,h₂]
  apply (test_error (3*n) hz P F G hfar).trans_eq
  push_cast
  ring

theorem scaled_pgf_omission {α x z : ℝ} (hα : 0<α) (ha : α<1/2) (hz : z∈Gauss.unitInterval) :
    ∀ᶠ n : ℕ in atTop, let Q := cutoff α n; let B := window x n+1
      |countPGF (7^n) B z-endPGF (7^n) Q B z| ≤ omittedMassAt (7^n) α x := by
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hq.eventually_ge_atTop 2] with n hn
  have hqr : 1 < (7:ℝ)^n := by exact_mod_cast (show 1<7^n by omega)
  have hh := Nat.floor_le (Real.rpow_nonneg (le_trans zero_le_one hqr.le) α)
  have hs : cutoff α n*cutoff α n<7^n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ ((7:ℝ)^n)^α*((7:ℝ)^n)^α := mul_le_mul hh hh (Nat.cast_nonneg _) (by positivity)
      _ = ((7:ℝ)^n)^(α+α) := (Real.rpow_add (zero_lt_one.trans hqr) _ _).symm
      _ < ((7:ℝ)^n)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hqr (by linarith)
      _ = _ := Real.rpow_one _
  have ht : ⌈x*logQ n⌉₊ ≤ window x n+1 := Nat.ceil_le.mpr (by simpa only [Nat.cast_add_one] using (Nat.lt_floor_add_one (x*logQ n)).le)
  have h := pgf_omission hn (cutoff_bounds hα.le ha n).1 hs ht hz
  simpa only [omittedMassAt,cutoff,logQ,Nat.cast_pow,Nat.cast_ofNat] using h

end
end Dedekind.SevenEntire
