import Dedekind.GeneralAlternatingNoise
import Dedekind.GaussAlternatingScale

/-! # Uniform small-jump negligibility for all fixed integer denominators -/

open Filter Finset Real
open scoped Topology Classical
namespace Dedekind.GeneralAlternating
open Continuant GeneralExceedance SevenOppositeMoments
open GaussAlternating (crossings signed crossing_mass first_crossing two_end_cover smallJumpProbability)
noncomputable section

private theorem deep_tail {q : ℕ} (hq : 7≤q) (hs : 0<size q) (hh : 2≤log (size q:ℝ))
    (hQ : 1≤depth q) (hcut : 2*depth q<q) (hsq : (depth q)^2<q) (B : ℕ)
    {t : ℝ} (ht : 0≤t) :
    PricingMedian.sampleMass (units q) (fun a => 2*t+19*B+middleNoise q <
      |signed B (digits a q)|)*t^2 ≤ 6480000000*(clock q:ℝ)*B := by
  let W := crossings (depth q) B t
  let T := fun a => 2*t+19*B+middleNoise q < |signed B (digits a q)|
  have hw : W ⊆ admissibleWords (depth q) := fun _ h => (mem_filter.mp h).1
  have hit (a : ℕ) (ha : a∈units q) (h : T a) :
      ∃ w∈W,w <+: digits a q ∨ w <+: (digits a q).reverse := by
    obtain ⟨hag,hcop⟩ := mem_filter.mp ha
    have hal := mem_range.mp hag
    have ha0 : 0<a := by
      by_contra! hz
      have : a=0 := by omega
      simp [this] at hcop
      omega
    let d := digits a q
    have hd : ∀ b∈d,0<b := (digits_canonical ha0 hal).1
    have he := signed_deep_cut hs hQ hsq d hd (digits_denominator hcop) B
    have hl := stopped_spec hQ d
    have hr := stopped_spec hQ d.reverse
    change 2*t+19*B+middleNoise q < |signed B d| at h
    by_cases hf : t < |signed B (stopped (depth q) d)|
    · obtain ⟨w,hw,hp⟩ := first_crossing hl.1 hf
      exact ⟨w,hw,Or.inl (hp.trans hl.2.1)⟩
    · have hb : t < |signed B (stopped (depth q) d.reverse)| := by linarith [le_of_not_gt hf]
      obtain ⟨w,hw,hp⟩ := first_crossing hr.1 hb
      exact ⟨w,hw,Or.inr (hp.trans hr.2.1)⟩
  let D : ℝ := (units q).card
  have hcover := two_end_cover (by omega : 2<q) hcut W hw T hit
  have hcover' : (((units q).filter T).card:ℝ)≤3*((W.biUnion (wordSample q)).card:ℝ) := by exact_mod_cast hcover
  have hU : ((W.biUnion (wordSample q)).card:ℝ)≤∑ w∈W,((wordSample q w).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s:=W) (t:=wordSample q)
  have hf : ((W.biUnion (wordSample q)).card:ℝ)/D ≤ 36*∑ w∈W,wordMass 0 w := by
    apply (div_le_div_of_nonneg_right hU (Nat.cast_nonneg _)).trans
    rw [sum_div,mul_sum]
    apply sum_le_sum
    intro w h
    obtain ⟨hp,hK⟩ := mem_admissibleWords.mp (hw h)
    exact Sifted.cylinder_uniform (by omega) hs (Nat.le_ceil _) hh hp
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 2)).trans (depth_square q))
  have hm : PricingMedian.sampleMass (units q) T ≤ 3*(36*∑ w∈W,wordMass 0 w) := by
    have hdd := div_le_div_of_nonneg_right hcover' (Nat.cast_nonneg (α:=ℝ) (units q).card)
    rw [mul_div_assoc] at hdd
    apply le_trans _ (hdd.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
    rfl
  have hl (w : List ℕ) (h : w∈admissibleWords (depth q)) : w.length≤clock q :=
    length_le_clock (mem_admissibleWords.mp h).1 ((mem_admissibleWords.mp h).2.trans (by omega))
  have hg := crossing_mass (B:=B) ht hl
  calc
    _ ≤ (3*(36*∑ w∈W,wordMass 0 w))*t^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = 108*((∑ w∈W,wordMass 0 w)*t^2) := by ring
    _ ≤ 108*(60000000*(clock q:ℝ)*B) := mul_le_mul_of_nonneg_left hg (by norm_num)
    _ = _ := by ring

def smallJumpConstant : ℝ := 103680000000*(2/log 2+1)

/-- This bound holds eventually in q for every fixed pair of truncation and
error thresholds. The constant is independent of q, ε and t. -/
theorem eventual_small_jump {ε t : ℝ} (hε : 0≤ε) (ht : 0<t) (hcut : ε≤t/76) :
    ∀ᶠ q : ℕ in atTop, smallJumpProbability q ε t ≤ smallJumpConstant*ε/t^2 := by
  have hn := noise_limit.eventually_lt_const (show 0<t/4 by linarith)
  filter_upwards [eventual_depth,log_tendsto.eventually_ge_atTop 1,hn] with q hq hL hnoise
  obtain ⟨h7,hs,hh,hQ,hhalf,hdeep⟩ := hq
  let L := log (q:ℝ)
  let B := ⌊ε*L⌋₊
  let s := t*L/4
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hsp : 0<s := by dsimp [s]; positivity
  have hB : (B:ℝ)≤ε*L := Nat.floor_le (mul_nonneg hε hLp.le)
  have hc := mul_le_mul_of_nonneg_right hcut hLp.le
  have hnoise' := (div_lt_iff₀ hLp).mp hnoise
  have hthr : 2*s+19*B+middleNoise q≤t*L := by dsimp [s]; linarith
  have hle : smallJumpProbability q ε t ≤ PricingMedian.sampleMass (units q)
        (fun a => 2*s+19*B+middleNoise q < |signed B (digits a q)|) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨hau,h⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hau,?_⟩
    change t < |signed B (digits a q)/L| at h
    rw [abs_div,abs_of_pos hLp] at h
    exact hthr.trans_lt ((lt_div_iff₀ hLp).mp h)
  have he := (mul_le_mul_of_nonneg_right hle (sq_nonneg s)).trans (deep_tail h7 hs hh hQ hhalf hdeep B hsp.le)
  have hc' := clock_bound (by omega : 0<q) hL
  have hlast := (mul_le_mul (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ)≤6480000000))
    hB (Nat.cast_nonneg (α:=ℝ) B) (by positivity))
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  apply le_of_mul_le_mul_right (a:=s^2) _ (sq_pos_of_pos hsp)
  calc
    _ = (smallJumpProbability q ε t*s^2)*t^2 := by ring
    _ ≤ (6480000000*((2/log 2+1)*L)*(ε*L))*t^2 :=
      mul_le_mul_of_nonneg_right (he.trans hlast) (sq_nonneg t)
    _ = _ := by unfold smallJumpConstant s; ring

/-- Uniform negligibility in the order required for the stable limit:
first q tends to infinity over all integers, then ε decreases to zero. -/
theorem small_jump_vanish {t ρ : ℝ} (ht : 0<t) (hρ : 0<ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ q : ℕ in atTop, smallJumpProbability q ε t < ρ := by
  have hlim : Tendsto (fun ε : ℝ => smallJumpConstant*ε/t^2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => smallJumpConstant*ε/t^2) := by fun_prop
    simpa using h.continuousAt (x:=0) |>.tendsto
  have hf : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε<t/76 ∧ smallJumpConstant*ε/t^2<ρ :=
    ((gt_mem_nhds (by positivity : 0<t/76)).and (hlim.eventually_lt_const hρ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hf,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with ε h he
  exact (eventual_small_jump he.le ht h.1.le).mono (fun _ h' => h'.trans_lt h.2)

end
end Dedekind.GeneralAlternating
