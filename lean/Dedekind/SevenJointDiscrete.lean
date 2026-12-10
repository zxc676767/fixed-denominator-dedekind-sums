import Dedekind.SevenEntirePoissonCoefficients

/-! # Finite-dimensional discrete distributions from their real PGFs -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.JointDiscrete
noncomputable section

/-- A discrete nonnegative measure of mass at most one. -/
structure Law (Ω : Type*) where
  mass : Ω → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ℝ
  total_le : total≤1
  hasSum : HasSum mass total

def expect {Ω : Type*} (D : Law Ω) (F : Ω → ℝ) := ∑' a,D.mass a*F a

theorem expect_summable {Ω : Type*} (D : Law Ω) {F : Ω → ℝ} (hF : ∀ a,F a∈Set.Icc 0 1) :
    Summable (fun a => D.mass a*F a) :=
  .of_nonneg_of_le (fun a => mul_nonneg (D.nonneg a) (hF a).1)
    (fun a => mul_le_of_le_one_right (D.nonneg a) (hF a).2) D.hasSum.summable

theorem expect_range {Ω : Type*} (D : Law Ω) {F : Ω → ℝ} (hF : ∀ a,F a∈Set.Icc 0 1) :
    expect D F ∈ Set.Icc 0 1 :=
  ⟨tsum_nonneg (fun a => mul_nonneg (D.nonneg a) (hF a).1),
    ((expect_summable D hF).tsum_le_tsum (fun a => mul_le_of_le_one_right (D.nonneg a) (hF a).2)
      D.hasSum.summable).trans (D.hasSum.tsum_eq ▸ D.total_le)⟩

private theorem weighted_coeffs {Ω : Type*} (D : Law Ω) (W : Ω → ℝ) (C : Ω → ℕ)
    (hW : ∀ a,W a∈Set.Icc 0 1) {u : ℝ} (hu : u∈Set.Icc 0 1) :
    HasSum (fun k => expect D (fun a => if C a=k then W a else 0)*u^k)
      (expect D (fun a => W a*u^(C a))) := by
  let F := fun a => W a*u^(C a)
  have hF (a : Ω) : F a ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg (hW a).1 (pow_nonneg hu.1 _),
      (mul_le_of_le_one_right (hW a).1 (pow_le_one₀ hu.1 hu.2)).trans (hW a).2⟩
  have h := (expect_summable D hF).hasSum.tsum_fiberwise C
  apply h.congr_fun
  intro k
  symm
  change (∑' a : C ⁻¹' {k},D.mass a * F a) =
    (∑' a,D.mass a * (if C a=k then W a else 0))*u^k
  rw [←tsum_mul_right]
  rw [_root_.tsum_subtype (C ⁻¹' {k}) (fun a => D.mass a*F a)]
  apply tsum_congr
  intro a
  by_cases h : C a=k
  · simp [Set.indicator_of_mem,show a∈C ⁻¹' {k} from h,h,F,mul_assoc]
  · simp [Set.indicator_of_notMem,show a∉C ⁻¹' {k} from h,h]

private theorem restricted_nonneg {A : Type*} (d : Law A) (w : A → ℝ) (c : A → ℕ)
    (hw : ∀ a,w a∈Set.Icc 0 1) (i : ℕ) : 0≤expect d (fun a => if c a=i then w a else 0) := by
  apply (expect_range d (F:=fun a => if c a=i then w a else 0) ?_).1
  intro a
  by_cases ha : c a=i
  · simpa only [if_pos ha] using hw a
  · simp only [if_neg ha]; exact ⟨le_rfl,zero_le_one⟩

private theorem restricted_total {A : Type*} (d : Law A) (w : A → ℝ) (c : A → ℕ) (hw : ∀ a,w a∈Set.Icc 0 1) :
    HasSum (fun i => expect d (fun a => if c a=i then w a else 0)) (expect d w) := by
  simpa only [one_pow,mul_one] using weighted_coeffs d w c hw (u:=1) ⟨zero_le_one,le_rfl⟩

theorem transfer_one {Ω Ω' : Type*} (D : ℕ → Law Ω) (D' : Law Ω')
    (W : ℕ → Ω → ℝ) (W' : Ω' → ℝ) (C : ℕ → Ω → ℕ) (C' : Ω' → ℕ)
    (hW : ∀ n a,W n a∈Set.Icc 0 1) (hW' : ∀ a,W' a∈Set.Icc 0 1)
    (h : ∀ u : ℝ, 0<u → u<1 → Tendsto (fun n => expect (D n) (fun a => W n a*u^(C n a)))
      atTop (𝓝 (expect D' (fun a => W' a*u^(C' a))))) (k : ℕ) :
    Tendsto (fun n => expect (D n) (fun a => if C n a=k then W n a else 0))
      atTop (𝓝 (expect D' (fun a => if C' a=k then W' a else 0))) := by
  let p := fun n k => expect (D n) (fun a => if C n a=k then W n a else 0)
  let p' := fun k => expect D' (fun a => if C' a=k then W' a else 0)
  let P := fun n u => expect (D n) (fun a => W n a*u^(C n a))
  let P' := fun u => expect D' (fun a => W' a*u^(C' a))
  change Tendsto (fun n => p n k) atTop (𝓝 (p' k))
  apply SevenEntire.subprobability_coefficients p p' _ _ _ _ P P' _ _ h k
  · exact fun n => restricted_nonneg (D n) (W n) (C n) (hW n)
  · exact restricted_nonneg D' W' C' hW'
  · exact .of_forall fun n => ⟨expect (D n) (W n),(expect_range (D n) (hW n)).2,restricted_total (D n) (W n) (C n) (hW n)⟩
  · exact ⟨expect D' W',(expect_range D' hW').2,restricted_total D' W' C' hW'⟩
  · exact fun n u h₀ h₁ => weighted_coeffs (D n) (W n) (C n) (hW n) (u:=u) ⟨h₀.le,h₁.le⟩
  · exact fun u h₀ h₁ => weighted_coeffs D' W' C' hW' (u:=u) ⟨h₀.le,h₁.le⟩

def joint {ι : Type*} [Fintype ι] (z : ι → ℝ) (v : ι → ℕ) := ∏ i,(z i)^(v i)

def isAtom {A : Type*} (x t : A) : ℝ := if x=t then 1 else 0

private def component {ι : Type*} (s : Finset ι) (t : ι → ℕ) (z : ι → ℝ) (v : ι → ℕ) (i : ι) : ℝ :=
  if i∈s then (if v i=t i then 1 else 0) else (z i)^(v i)

private theorem component_range {ι : Type*} (s : Finset ι) (t : ι → ℕ) (z : ι → ℝ)
    (hz : ∀ i,z i∈Set.Icc 0 1) (v : ι → ℕ) (i : ι) : component s t z v i∈Set.Icc 0 1 := by
  unfold component
  split_ifs <;> first | exact ⟨zero_le_one,le_rfl⟩ | exact ⟨le_rfl,zero_le_one⟩ |
    exact ⟨pow_nonneg (hz i).1 _,pow_le_one₀ (hz i).1 (hz i).2⟩

private theorem joint_freeze {Ω Ω' ι : Type*} [Fintype ι] (D : ℕ → Law Ω) (D' : Law Ω')
    (C : ℕ → Ω → ι → ℕ) (C' : Ω' → ι → ℕ)
    (H : ∀ z : ι → ℝ, (∀ i,z i∈Set.Icc 0 1) → Tendsto (fun n => expect (D n) (fun a => joint z (C n a)))
      atTop (𝓝 (expect D' (fun a => joint z (C' a)))))
    (s : Finset ι) (t : ι → ℕ) (z : ι → ℝ) (hz : ∀ i,z i∈Set.Icc 0 1) :
    Tendsto (fun n => expect (D n) (fun a => ∏ i,component s t z (C n a) i)) atTop
      (𝓝 (expect D' (fun a => ∏ i,component s t z (C' a) i))) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simpa [component,joint] using H z hz
  | @insert i s hi ih =>
    let W := fun v : ι → ℕ => ∏ j∈univ.erase i,component s t z v j
    have hW (v : ι → ℕ) : W v∈Set.Icc 0 1 :=
      ⟨prod_nonneg (fun j _ => (component_range s t z hz v j).1),
        prod_le_one (fun j _ => (component_range s t z hz v j).1) (fun j _ => (component_range s t z hz v j).2)⟩
    have h₁ (v : ι → ℕ) (u : ℝ) :
        (∏ j,component s t (Function.update z i u) v j)=W v*u^(v i) := by
      rw [←prod_erase_mul _ _ (mem_univ i)]
      congr 1
      · exact prod_congr rfl fun j hj => by simp [component,Function.update_of_ne (ne_of_mem_erase hj)]
      · simp [component,hi]
    have h₂ (v : ι → ℕ) : (∏ j,component (insert i s) t z v j)=
        (if v i=t i then W v else 0) := by
      rw [←prod_erase_mul _ _ (mem_univ i)]
      have hc : (∏ j∈univ.erase i,component (insert i s) t z v j)=W v :=
        prod_congr rfl fun j hj => by simp [component,ne_of_mem_erase hj]
      rw [hc]
      simp [component,mul_ite]
    simp_rw [h₂]
    apply transfer_one D D' (fun n a => W (C n a)) (fun a => W (C' a))
      (fun n a => C n a i) (fun a => C' a i) (fun _ _ => hW _) (fun _ => hW _)
    intro u hu hu'
    have hh := ih (Function.update z i u) (fun j => by
      by_cases he : j=i
      · subst j
        simpa only [Function.update_self] using (show u∈Set.Icc 0 1 from ⟨hu.le,hu'.le⟩)
      · simpa [Function.update_of_ne he] using hz j)
    simpa only [h₁] using hh

/-- The target distribution can be correlated. This allows testing cumulative
threshold counts before recovering independent disjoint-bin counts. -/
theorem atoms_of_pgf {Ω Ω' ι : Type*} [Fintype ι] (D : ℕ → Law Ω) (D' : Law Ω')
    (C : ℕ → Ω → ι → ℕ) (C' : Ω' → ι → ℕ)
    (H : ∀ z : ι → ℝ, (∀ i,z i∈Set.Icc 0 1) → Tendsto (fun n => expect (D n) (fun a => joint z (C n a)))
      atTop (𝓝 (expect D' (fun a => joint z (C' a)))))
    (t : ι → ℕ) : Tendsto (fun n => expect (D n) (fun a => isAtom (C n a) t)) atTop
      (𝓝 (expect D' (fun a => isAtom (C' a) t))) := by
  have he (v : ι → ℕ) : (∏ i,component univ t (fun _=>1) v i)=isAtom v t := by
    by_cases h : v=t
    · simp [component,h,isAtom]
    · obtain ⟨i,hi⟩ : ∃ i,v i≠t i := Function.ne_iff.mp h
      simp only [isAtom,if_neg h]
      exact prod_eq_zero (mem_univ i) (by simp [component,hi])
  simpa only [he] using joint_freeze D D' C C' H univ t (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)

end
end Dedekind.JointDiscrete
