import Dedekind.FullModulusCorrelation
import Dedekind.GeneralEntireLaws

/-! # A sufficient short-walk estimate for the full fixed-denominator limit laws -/

open Filter Finset Real
open scoped Classical Topology

namespace Dedekind.FullModulus

open Nonsplit (SL)
open SpectralShortWalk (operator sigma)
open SpectralFlattening (Unitary Irreducible)
open GeneralStopped (cutoff)
noncomputable section

/-- For each short translation scale and each dimension threshold, the true
two-translation walk contracts by a fixed power on high-dimensional irreducibles. -/
def DimensionDecayAlong (Q : ℕ → ℕ) : Prop :=
  ∀ κ : ℝ, 0<κ → ∀ θ : ℝ, 0<θ → ∃ ε : ℝ, 0<ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero (Q n)] {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
      (τ : Representation ℂ (SL (Q n)) E), Unitary τ → Irreducible τ →
      (Q n:ℝ)^θ ≤ (Module.finrank ℂ E:ℝ) →
      ‖operator τ (sigma (⌊(Q n:ℝ)^κ⌋₊+1) (Q n))‖ ≤ (Q n:ℝ)^(-ε)

private theorem eventual_subpower (f : ℕ→ℝ)
    (h : ∀ δ : ℝ,0<δ → ∃ C : ℝ,0<C ∧ ∀ q : ℕ,0<q → f q≤C*(q:ℝ)^δ)
    {δ : ℝ} (hδ : 0<δ) : ∀ᶠ q : ℕ in atTop, f q≤(q:ℝ)^δ := by
  obtain ⟨C,_,hC⟩ := h (δ/2) (by positivity)
  have ht := (tendsto_rpow_atTop (show 0<δ/2 by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop 1] with q hbig hq
  have hp : (0:ℝ)<q := Nat.cast_pos.mpr hq
  calc
    _ ≤ C*(q:ℝ)^(δ/2) := hC q hq
    _ ≤ (q:ℝ)^(δ/2)*(q:ℝ)^(δ/2) := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [←Real.rpow_add hp]; congr 1; ring

private theorem dimension_of_cutoff {z κ d : ℝ} (hz : 0<z) (hd : 0≤d)
    (hC : (64:ℝ)^64≤z^(κ/2)) (hlt : z^κ < (64:ℝ)^64*d^2) : z^(κ/4)≤d := by
  by_contra! hsmall
  apply (not_le_of_gt hlt)
  calc
    _ ≤ z^(κ/2)*(z^(κ/4))^2 := mul_le_mul hC (pow_le_pow_left₀ hd hsmall.le 2)
      (sq_nonneg _) (rpow_nonneg hz.le _)
    _ = _ := by rw [←rpow_mul_natCast hz.le,←rpow_add hz]; congr 1; push_cast; ring

private theorem squeeze_error {z κ α ε δ W τ : ℝ}
    (hz : 1≤z) (hκ : κ=(1-2*α)/8) (hε : 2*δ≤ε) (hd : 0≤δ)
    (hdκ : δ≤κ) (hτ₀ : 0≤τ) (hw : W≤z^δ) (hτ : τ≤z^δ) :
    W*(z^(-ε)+2*(τ+1)*(16*z^(2*α))*z^κ/z)≤65*z^(-δ) := by
  have hp : 0<z := zero_lt_one.trans_le hz
  have h1 := Real.one_le_rpow hz hd
  have hfirst : W*z^(-ε) ≤ z^(-δ) := by
    apply (mul_le_mul_of_nonneg_right hw (rpow_nonneg hp.le _)).trans
    rw [←rpow_add hp]; exact rpow_le_rpow_of_exponent_le hz (by linarith)
  have hsecond : W*(2*(τ+1)*(16*z^(2*α))*z^κ/z) ≤ 64*z^(-δ) := by
    calc
      _ ≤ z^δ*(2*(2*z^δ)*(16*z^(2*α))*z^κ/z) := by
        gcongr
        linarith
      _ = 64*z^(δ+δ+2*α+κ-1) := by
        rw [rpow_sub hp,rpow_one,rpow_add hp,rpow_add hp,rpow_add hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hz (by linarith)) (by norm_num)
  rw [mul_add]; linarith

/-- A common power saving for all smaller stopping cutoffs, both word
families, and either orientation. -/
theorem branch_power_below_of_dimension {Q : ℕ → ℕ} (ht : Tendsto Q atTop atTop)
    (hdec : DimensionDecayAlong Q) {α : ℝ} (hα : 0 < α) (ha : α < 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero (Q n)] (R : ℕ),
      R ≤ cutoff α (Q n) → ∀ (s t : Finset (List ℕ)) (b : Bool),
      s ⊆ admissibleWords R → t ⊆ admissibleWords R →
      |SevenFoldedCorrelation.branchProbability (Q n) R s t b -
        SevenStoppedCorrelation.mass R s * SevenFoldedCorrelation.halfMass R t| ≤
          130 * (Q n : ℝ) ^ (-δ) := by
  let κ := (1-2*α)/8
  have hκ : 0<κ := by dsimp [κ]; linarith
  obtain ⟨ε,hε,hspec⟩ := hdec κ hκ (κ/4) (by positivity)
  let δ := min ε κ/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hdε : 2*δ≤ε := by dsimp [δ]; linarith [min_le_left ε κ]
  have hdκ : δ≤κ := by dsimp [δ]; linarith [min_le_right ε κ]
  let Z (n : ℕ) := (Q n:ℝ)
  have hZ : Tendsto Z atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hC := ((tendsto_rpow_atTop (show 0<κ/2 by positivity)).comp hZ).eventually_ge_atTop ((64:ℝ)^64)
  have hW := eventual_subpower (fun q => (4:ℝ)^q.primeFactors.card)
    (fun _ h => four_pow_primeFactors_subpower h) hδ
  have hτ := eventual_subpower (fun q => (q.divisors.card:ℝ))
    (fun _ h => divisors_card_subpower h) hδ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ht.eventually_gt_atTop 2, hspec, hC,ht.eventually hW,ht.eventually hτ] with n hq hspec hC hW hτ
  intro _ R hR s t b hs ht'
  let q := Q n
  let H := ⌊(q:ℝ)^κ⌋₊+1
  let X := (q:ℝ)^κ
  let J := 16*(q:ℝ)^(2*α)
  have hp : (0:ℝ)<q := Nat.cast_pos.mpr (by dsimp only [q]; omega)
  have h1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by dsimp [q]; omega)
  have hX : 0≤X := rpow_nonneg hp.le _
  have hH : ((H-1:ℕ):ℝ)≤X := by dsimp [H,X]; simpa using Nat.floor_le hX
  have hgeom := (Nat.mul_le_mul_left 2 hR).trans_lt (GeneralEntire.cutoff_geometry hα ha hq).2.2
  have hsub : admissibleWords R ⊆ admissibleWords (cutoff α q) := by
    intro w hw
    obtain ⟨hpos, hwR⟩ := mem_admissibleWords.mp hw
    exact mem_admissibleWords.mpr ⟨hpos, hwR.trans hR⟩
  have hJ : ((admissibleWords R).card:ℝ) ≤ J :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (GeneralStopped.catalogue_bound hα.le (NeZero.pos q))
  have he := MixedWalk.branch_of_centered hgeom (by dsimp [J]; positivity) hJ
    (fun S w l r g hI hweight hf hg hvar => centered_bound (H:=H) (X:=X) (b:=(q:ℝ)^(-ε))
      (rpow_nonneg hp.le _) hX hH
      (fun τ hu hi hdim => hspec τ hu hi (dimension_of_cutoff hp (Nat.cast_nonneg _) hC hdim))
      S w l r g hI hweight hf hg hvar) s t hs ht' b
  have h := squeeze_error h1 (show κ=(1-2*α)/8 from rfl) hdε hδ.le hdκ
    (Nat.cast_nonneg q.divisors.card) hW hτ
  exact he.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp only [Z,q]; ring))

/-- A power saving uniform in both sets of stopped words and their orientation. -/
theorem branch_power_of_dimension {Q : ℕ → ℕ} (ht : Tendsto Q atTop atTop)
    (hdec : DimensionDecayAlong Q) {α : ℝ} (hα : 0 < α) (ha : α < 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero (Q n)]
      (s t : Finset (List ℕ)) (b : Bool), s ⊆ admissibleWords (cutoff α (Q n)) →
      t ⊆ admissibleWords (cutoff α (Q n)) →
      |SevenFoldedCorrelation.branchProbability (Q n) (cutoff α (Q n)) s t b -
        SevenStoppedCorrelation.mass (cutoff α (Q n)) s *
        SevenFoldedCorrelation.halfMass (cutoff α (Q n)) t| ≤ 130 * (Q n : ℝ)^(-δ) := by
  obtain ⟨δ, hδ, h⟩ := branch_power_below_of_dimension ht hdec hα ha
  exact ⟨δ, hδ, h.mono fun _ hn _ => hn _ le_rfl⟩

theorem branch_of_dimension {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop) (hdec : DimensionDecayAlong Q) :
    GeneralEntire.BranchControl Q := by
  intro α hα ha
  obtain ⟨δ, hδ, h⟩ := branch_power_of_dimension ht hdec hα ha
  refine ⟨fun n => 130 * (Q n : ℝ)^(-δ), ?_, h⟩
  simpa using (tendsto_const_nhds (x := (130 : ℝ))).mul
    ((tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp ht))

theorem laws_of_dimension {Q : ℕ→ℕ} (ht : Tendsto Q atTop atTop) (h : DimensionDecayAlong Q) :
    FixedDenominator.LimitLawsAlong Q :=
  GeneralEntire.limit_laws_of_branch_control Q ht (branch_of_dimension ht h)

end
end Dedekind.FullModulus
