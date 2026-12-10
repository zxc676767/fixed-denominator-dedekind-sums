import Dedekind.SevenParityProfiles
import Dedekind.SevenJointPoisson

/-! # Cumulative real tests as independent Poisson intensities on disjoint bins -/

open Finset Filter
open scoped Topology Classical
namespace Dedekind.SevenParity
open ParityPGF (RealProfile scaled rate powers hits)
open StoppedMaximum (window)
noncomputable section

def profile {d : ℕ} (r : ℕ → ℝ) (z : Fin d → ℝ) : RealProfile := List.ofFn fun i => (r i,z i)

def boundary (r : ℕ → ℝ) (d i : ℕ) : ℝ := if i<d then 1/r i else 0

def width (r : ℕ → ℝ) {d : ℕ} (i : Fin d) := boundary r d i-boundary r d (i+1)

def prefixProduct {d : ℕ} (z : Fin d → ℝ) (j : Fin d) := ∏ i,if i≤j then z i else 1

def cumulative {d : ℕ} (v : Fin d → ℕ) (i : Fin d) := ∑ j,if i≤j then v j else 0

theorem width_nonneg {r : ℕ→ℝ} (hr : ∀ i,0<r i) (hm : Monotone r) {d : ℕ} (i : Fin d) : 0≤width r i := by
  simp only [width,boundary,if_pos i.isLt]
  split
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (hr _) (hm (Nat.le_succ _)))
  · simpa only [sub_zero] using (one_div_nonneg.mpr (hr i).le)

private theorem sum_width (r : ℕ→ℝ) (d : ℕ) : (∑ i : Fin d,width r i)=boundary r d 0 := by
  rw [show (∑ i : Fin d,width r i)=∑ i∈range d,(boundary r d i-boundary r d (i+1)) from
    Fin.sum_univ_eq_sum_range (fun i => boundary r d i-boundary r d (i+1)) d]
  rw [Finset.sum_range_sub']
  simp [boundary]

private theorem head_prefix {n : ℕ} (z : Fin (n+1)→ℝ) : prefixProduct z 0=z 0 := by
  rw [prefixProduct,Fin.prod_univ_succ]
  simp

private theorem tail_prefix {n : ℕ} (z : Fin (n+1)→ℝ) (i : Fin n) :
    prefixProduct z i.succ=z 0*prefixProduct (fun j => z j.succ) i := by
  rw [prefixProduct,Fin.prod_univ_succ]
  simp [prefixProduct]

private theorem tail_width (r : ℕ→ℝ) {n : ℕ} (i : Fin n) :
    width r i.succ=width (fun j => r (j+1)) i := by
  simp [width,boundary,Fin.val_succ]

theorem rate_bins (d : ℕ) (r : ℕ→ℝ) (hr : ∀ i,0<r i) (z : Fin d→ℝ) :
    (∑ j,width r j*(prefixProduct z j-1))= -(Real.log 2)*rate (profile r z) := by
  induction d generalizing r with
  | zero => simp [profile,rate]
  | succ n ih =>
    let r' := fun i => r (i+1)
    let z' := fun i : Fin n => z i.succ
    have hw : width r (0:Fin (n+1))=1/r 0-boundary r' n 0 := by simp [width,boundary,r']
    have hf : profile r z=(r 0,z 0)::profile r' z' := by simp [profile,List.ofFn_succ,r',z']
    have hsep (j : Fin n) : width r' j*(z 0*prefixProduct z' j-1)=
        width r' j*(z 0-1)+z 0*(width r' j*(prefixProduct z' j-1)) := by ring
    rw [Fin.sum_univ_succ,head_prefix,hw,hf]
    simp_rw [tail_width,tail_prefix]
    change (1/r 0-boundary r' n 0)*(z 0-1)+(∑ j : Fin n,width r' j*(z 0*prefixProduct z' j-1))=_
    simp_rw [hsep]
    rw [sum_add_distrib,←sum_mul,←mul_sum,sum_width,ih r' (fun j => hr (j+1)) z',rate]
    field_simp [(hr 0).ne',(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring

theorem prefix_cumulative {d : ℕ} (z : Fin d→ℝ) (v : Fin d→ℕ) :
    (∏ i,z i^(cumulative v i))=∏ j,(prefixProduct z j)^(v j) := by
  simp only [cumulative,←prod_pow_eq_pow_sum,prefixProduct,←prod_pow]
  rw [Finset.prod_comm]
  exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => by by_cases h : i≤j <;> simp [h]

def selected (b : Bool) (w : List ℕ) (B : ℕ) := if b then (hits w B).1 else (hits w B).2

abbrev Index (d : ℕ) := Bool × Fin d

def observations (r : ℕ→ℝ) (d n a : ℕ) (i : Index d) :=
  selected i.1 (digits a (7^n)) (window (r i.2) n+1)

def target {d : ℕ} (v : Index d→ℕ) (i : Index d) := cumulative (fun j => v (i.1,j)) i.2

def intensity (r : ℕ→ℝ) {d : ℕ} (i : Index d) := (6/Real.pi^2)*width r i.2

private theorem profile_powers {d : ℕ} (r : ℕ→ℝ) (z : Fin d→ℝ) (n : ℕ) (w : List ℕ) (b : Bool) :
    powers (scaled (profile r z) n) w b=∏ i,z i^(selected b w (window (r i) n+1)) := by
  simp [powers,scaled,profile,selected,List.map_ofFn,List.prod_ofFn,Function.comp_def]

private theorem valid_profile {d : ℕ} (r : ℕ→ℝ) (hm : Monotone r) (z : Fin d→ℝ) (hz : ∀ i,z i∈Gauss.unitInterval) :
    ParityPGF.Valid (r 0) (profile r z) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨hm (Nat.zero_le _),hz i⟩

private theorem ordered_profile {d : ℕ} (r : ℕ→ℝ) (hm : Monotone r) (z : Fin d→ℝ) :
    (profile r z).Pairwise (fun a b => a.1≤b.1) :=
  List.pairwise_ofFn.mpr fun _ _ hij => hm hij.le

private theorem intensity_nonneg {r : ℕ→ℝ} (hr : ∀ i,0<r i) (hm : Monotone r) {d : ℕ} (i : Index d) :
    0 ≤ intensity r i := mul_nonneg (by positivity) (width_nonneg hr hm _)

def binLaw (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r) (d : ℕ) :=
  JointDiscrete.poissonVector (intensity (d:=d) r) (intensity_nonneg hr hm)

theorem target_pgf {d : ℕ} (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r) (z : Index d→ℝ) :
    JointDiscrete.expect (binLaw r hr hm d) (fun v => JointDiscrete.joint z (target v)) =
      Real.exp (-(6*Real.log 2/Real.pi^2)*(rate (profile r (fun j => z (true,j)))+
        rate (profile r (fun j => z (false,j))))) := by
  let Z := fun i : Index d => prefixProduct (fun j => z (i.1,j)) i.2
  have he (v : Index d→ℕ) : JointDiscrete.joint z (target v)=JointDiscrete.joint Z v := by
    simp only [JointDiscrete.joint,Fintype.prod_prod_type,target,Z]
    exact prod_congr rfl fun b _ => prefix_cumulative _ _
  simp_rw [he]
  refine (JointDiscrete.poisson_real (intensity (d:=d) r) (intensity_nonneg hr hm) Z).trans ?_
  congr 1
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,intensity,Z,mul_assoc,←mul_sum,rate_bins d r hr]
  ring

theorem bins_pgf {d : ℕ} (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r) (z : Index d→ℝ)
    (hz : ∀ i,z i∈Gauss.unitInterval) :
    Tendsto (fun n => JointDiscrete.expect (JointDiscrete.empirical (units (7^n)))
      (fun a => JointDiscrete.joint z (observations r d n a))) atTop
      (𝓝 (JointDiscrete.expect (binLaw r hr hm d) (fun v => JointDiscrete.joint z (target v)))) := by
  let z₁ := fun j => z (true,j)
  let z₂ := fun j => z (false,j)
  have h := entire_cumulative (hr 0) (profile r z₁) (profile r z₂)
    (valid_profile r hm z₁ (fun j => hz (true,j))) (valid_profile r hm z₂ (fun j => hz (false,j)))
    (ordered_profile r hm z₁) (ordered_profile r hm z₂)
  rw [target_pgf]
  apply h.congr'
  filter_upwards with n
  rw [JointDiscrete.expect_empirical,average]
  congr 1
  apply sum_congr rfl
  intro a _
  simp only [JointDiscrete.joint,Fintype.prod_prod_type,Fintype.prod_bool,profile_powers,observations,z₁,z₂]

/-- Physical numerator samples on every finite family of thresholds can be
tested against any bounded complex function of all odd/even counts. -/
theorem bins_test {d : ℕ} (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r)
    (H : (Index d→ℕ) → ℂ) (hH : ∀ v,‖H v‖≤1) :
    Tendsto (fun n => (∑ a∈units (7^n),H (observations r d n a))/((units (7^n)).card:ℂ)) atTop
      (𝓝 (JointDiscrete.complexExpect (binLaw r hr hm d) (fun v => H (target v)))) := by
  simpa only [JointDiscrete.complexExpect_empirical] using
    JointDiscrete.bounded_of_pgf (fun n => JointDiscrete.empirical (units (7^n))) (binLaw r hr hm d) rfl
      (observations r d) target (fun z hz => bins_pgf r hr hm z hz) H hH

end
end Dedekind.SevenParity
