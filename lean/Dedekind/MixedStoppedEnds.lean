import Dedekind.MixedWalkCorrelation
import Dedekind.GeneralFoldedLimit

/-! # Joint stopping laws at the two literal ends of an ordinary rational continued fraction -/

open Finset Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace Dedekind.MixedWalk

open AffineWalkVariation (variation gridMask)
open PrimePowerCorrelation (mean sample integral centered_eq)
open ProjectiveAction (centeredGrid)
open SevenStoppedCorrelation (hit step mass)
open SevenFoldedCorrelation (branchHit branchProbability halfMass endsProbability)

noncomputable section

private def left (w : List ℕ) := min (StoppedStep.left w) (1/2)
private def right (w : List ℕ) := min (StoppedStep.right w) (1/2)
private def lower (q Q : ℕ) (s : Finset (List ℕ)) := sample q (admissibleWords Q) (StoppedStep.coeff Q s) left right
private def orient {q : ℕ} (b : Bool) (y : ZMod q) := if b then -y else y

private theorem lower_eq {q Q : ℕ} (t : Finset (List ℕ)) (x : ZMod q) :
    lower q Q t x = if (x.val:ℝ)/q<1/2 then step q Q t x else 0 := by
  by_cases hx : (x.val:ℝ)/q<1/2
  · rw [if_pos hx,SevenStoppedCorrelation.step_eq_sample]
    simp only [lower,sample,left,right,gridMask,min_le_iff,lt_min_iff,hx,not_le.mpr hx,or_false,and_true]
  · simp only [lower,sample,left,right,gridMask,lt_min_iff,hx,and_false,if_false,mul_zero,sum_const_zero]

private theorem orient_var {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (b : Bool) :
    variation (fun x => f (orient b x))=variation f := by
  cases b with
  | false => rfl
  | true =>
    let e := (Equiv.neg (ZMod q)).trans (Equiv.addRight (-1))
    calc
      _ = ∑ x : ZMod q, |f (e x+1)-f (e x)| := by
        apply sum_congr rfl; intro x _
        change |f (-(x+1))-f (-x)|=|f ((-x + -1)+1)-f (-x + -1)|
        simp [abs_sub_comm,add_comm]
      _ = _ := Equiv.sum_comp e (fun x => |f (x+1)-f x|)

private theorem branch_trace {q Q : ℕ} [NeZero q] (hQ : 2*Q<q)
    (t : Finset (List ℕ)) (ht : t⊆admissibleWords Q) (b : Bool) (v : (ZMod q)ˣ) :
    branchHit q Q t b v.val = lower q Q t (orient b v.val) := by
  let u := if b then -v else v
  have hu : orient b v.val=u.val := by cases b <;> rfl
  have he : branchHit q Q t b v.val = if 2*u.val.val<q then hit q Q t u.val.val else 0 := by cases b <;> rfl
  have hc : (u.val.val:ℝ)/q<1/2 ↔ 2*u.val.val<q := by
    rw [div_lt_div_iff₀ (by exact_mod_cast NeZero.pos q) (by norm_num : (0:ℝ)<2),one_mul,mul_comm]
    exact_mod_cast Iff.rfl
  rw [he,hu,lower_eq]
  simp only [hc,GeneralStopped.step_eq_hit hQ t ht u]

private theorem center_le {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) (hb : b∈Set.Icc (0:ℝ) 1) :
    |a-b|≤1 := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

/-- A finite, uniform estimate for centered interval tests controls each
orientation of the inverse graph on the original stopped words. -/
theorem branch_of_centered {M Q : ℕ} [NeZero M] (hQ : 2*Q<M) {J E : ℝ}
    (hJ : 0≤J) (hcat : ((admissibleWords Q).card:ℝ)≤J)
    (hcor : ∀ (S : Finset (List ℕ)) (w l r : List ℕ → ℝ) (g : ZMod M → ℝ),
      (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) → (∑ i ∈ S, |w i|)≤J →
      (∀ x, |centeredGrid M S w l r x|≤1) → (∀ x, |g x|≤1) → variation g≤2*J →
      |mean M (centeredGrid M S w l r) g|≤E)
    (s t : Finset (List ℕ)) (hs : s⊆admissibleWords Q) (ht : t⊆admissibleWords Q) (b : Bool) :
    |branchProbability M Q s t b-mass Q s*halfMass Q t|≤2*E := by
  let F := step M Q s
  let G := lower M Q t
  let G' := fun y => G (orient b y)
  let S := admissibleWords Q
  let ws := StoppedStep.coeff Q s
  let wt := StoppedStep.coeff Q t
  let A := mass Q s
  let B := halfMass Q t
  have hF (x : ZMod M) : F x∈Set.Icc (0:ℝ) 1 := StoppedStep.value_mem_Icc s hs _
  have hG (x : ZMod M) : G x∈Set.Icc (0:ℝ) 1 := by
    change lower M Q t x∈_; rw [lower_eq]; split
    · exact StoppedStep.value_mem_Icc t ht _
    · exact ⟨le_rfl,zero_le_one⟩
  have hA := SevenStoppedCorrelation.mass_mem_Icc s hs
  have hB : B∈Set.Icc (0:ℝ) 1 := ⟨(SevenFoldedCorrelation.halfMass_bounds t ht).1,
    (SevenFoldedCorrelation.halfMass_bounds t ht).2.trans (by norm_num)⟩
  have hFs : (fun x => F x-A)=centeredGrid M S ws StoppedStep.left StoppedStep.right := by
    funext x; rw [centered_eq,←SevenStoppedCorrelation.step_eq_sample,←SevenStoppedCorrelation.mass_eq_integral s hs]
  have hGs : (fun x => G x-B)=centeredGrid M S wt left right := by
    funext x; rw [centered_eq]; rfl
  have hsupF : ∀ x, |centeredGrid M S ws StoppedStep.left StoppedStep.right x|≤1 := by
    rw [←hFs]; exact fun x => center_le (hF x) hA
  have hsupG : ∀ x, |centeredGrid M S wt left right x|≤1 := by
    rw [←hGs]; exact fun x => center_le (hG x) hB
  have hsc := (StoppedStep.sum_abs_coeff_le Q s).trans hcat
  have htc := (StoppedStep.sum_abs_coeff_le Q t).trans hcat
  have hvar : variation G'≤2*J := by
    change variation (fun x => G (orient b x))≤_; rw [orient_var]
    exact (PrimePowerCorrelation.raw_variation ..).trans (mul_le_mul_of_nonneg_left htc (by norm_num))
  have hconst : variation (fun _ : ZMod M => (1:ℝ))≤2*J := by
    simp only [variation,sub_self,abs_zero,sum_const_zero]; positivity
  have h₁ := hcor S ws StoppedStep.left StoppedStep.right G'
    (fun _ hw => StoppedStep.endpoints_bounds hw) hsc hsupF (fun x =>
      (abs_of_nonneg (hG (orient b x)).1).le.trans (hG _).2) hvar
  have h₂ := hcor S wt left right (fun _ => 1)
    (fun _ hw => ⟨le_min (StoppedStep.endpoints_bounds hw).1 (by norm_num),
      min_le_min_right _ (StoppedStep.endpoints_bounds hw).2.1,(min_le_right ..).trans (by norm_num)⟩)
    htc hsupG (by simp) hconst
  have href : mean M (fun x => G' x-B) (fun _ => 1)=mean M (fun x => G x-B) (fun _ => 1) := by
    simp only [mean,mul_one]
    cases b with
    | false => rfl
    | true => exact congrArg (fun z : ℝ => z/M.totient) (Equiv.sum_comp (Equiv.neg ((ZMod M)ˣ)) (fun u => G u.val-B))
  have htrace : branchProbability M Q s t b=mean M F G' := by
    unfold branchProbability mean
    apply congrArg (fun z : ℝ => z/M.totient)
    apply sum_congr rfl; intro u _; dsimp only
    rw [←GeneralStopped.step_eq_hit hQ s hs u]
    exact congrArg (fun x => F u.val*x) (branch_trace hQ t ht b (-(u⁻¹)))
  change |branchProbability M Q s t b-A*B|≤_
  rw [htrace,PrimePowerCorrelation.mean_sub_product,href,hFs,hGs]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have hA' : |A|≤1 := (abs_of_nonneg hA.1).le.trans hA.2
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) hA').trans h₂)).trans_eq (by ring)

/-- The lower and upper inverse branches each give the correct half-cylinder mass,
with the same constants for all choices of the two stopping events. -/
theorem eventual_branch (D : ℕ) (hD : 0<D) :
    ∃ C η : ℝ, 0<C ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, [NeZero a] → a.Coprime 7 →
      (a:ℝ)≤((7:ℝ)^n)^((1/(D:ℝ))/24) → ∀ Q : ℕ, 2*Q<a*7^n →
      ((admissibleWords Q).card:ℝ)≤((7:ℝ)^n)^(1-2/(D:ℝ)) →
      ∀ s t : Finset (List ℕ), s⊆admissibleWords Q → t⊆admissibleWords Q → ∀ b : Bool,
      |branchProbability (a*7^n) Q s t b-mass Q s*halfMass Q t| ≤ C*((7:ℝ)^n)^(-η) := by
  obtain ⟨C,η,hC,hη,h⟩ := eventual_centered_correlation D hD
  refine ⟨2*C,η,by positivity,hη,?_⟩
  filter_upwards [h] with n hn
  intro a _ hc ha Q hQ hcat s t hs ht b
  exact (branch_of_centered hQ (by positivity) hcat
    (fun S w l r g => hn a hc ha S w l r g) s t hs ht b).trans_eq (by ring)

/-- The second event uses the literal reversal of the digits of the same rational,
including the correction when a reversed word ends in one. -/
theorem eventual_ends (D : ℕ) (hD : 0<D) :
    ∃ C η : ℝ, 0<C ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, [NeZero a] → a.Coprime 7 →
      (a:ℝ)≤((7:ℝ)^n)^((1/(D:ℝ))/24) → ∀ Q : ℕ, 2<a*7^n → 2*Q<a*7^n →
      ((admissibleWords Q).card:ℝ)≤((7:ℝ)^n)^(1-2/(D:ℝ)) →
      ∀ s t : Finset (List ℕ), s⊆admissibleWords Q → t⊆admissibleWords Q →
      |endsProbability (a*7^n) Q s t - volume.real (⋃ w∈s, realStoppedCell Q w)*
        (2*volume.real ((⋃ w∈t, realStoppedCell Q w) ∩ Set.Iic (1/2:ℝ)))| ≤ C*((7:ℝ)^n)^(-η) := by
  obtain ⟨C,η,hC,hη,h⟩ := eventual_branch D hD
  refine ⟨2*C,η,by positivity,hη,?_⟩
  filter_upwards [h] with n hn
  intro a _ hc ha Q hq hQ hcat s t hs ht
  rw [←SevenFoldedCorrelation.sameWordProbability_eq_ends hq hQ s t ht,
    ←SevenFoldedCorrelation.foldedProbability_eq_sameWord hq,SevenFoldedCorrelation.foldedProbability_eq_sum hq,
    ←SevenStoppedCorrelation.mass_eq_volume s hs,←SevenFoldedCorrelation.halfMass_eq_volume t ht]
  have he : branchProbability (a*7^n) Q s t false+branchProbability (a*7^n) Q s t true-mass Q s*(2*halfMass Q t)=
      (branchProbability (a*7^n) Q s t false-mass Q s*halfMass Q t)+(branchProbability (a*7^n) Q s t true-mass Q s*halfMass Q t) := by ring
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add (hn a hc ha Q hQ hcat s t hs ht false)
    (hn a hc ha Q hQ hcat s t hs ht true)).trans_eq (by ring))

end
end Dedekind.MixedWalk
