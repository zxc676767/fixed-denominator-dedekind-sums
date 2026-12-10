import Dedekind.SevenJointDiscrete
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Bounded complex tests of finite vectors of integer counts -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.JointDiscrete
noncomputable section

def pushed {A B : Type*} (D : Law A) (C : A → B) : Law B where
  mass b := ∑' a : C ⁻¹' {b},D.mass a
  nonneg _ := tsum_nonneg fun a => D.nonneg a
  total := D.total
  total_le := D.total_le
  hasSum := D.hasSum.tsum_fiberwise C

theorem pushed_mass {A B : Type*} (D : Law A) (C : A → B) (i : B) :
    (pushed D C).mass i=expect D (fun a => isAtom (C a) i) := by
  change (∑' a : C ⁻¹' {i},D.mass a) = ∑' a,D.mass a*(if C a=i then 1 else 0)
  rw [_root_.tsum_subtype (C ⁻¹' {i}) D.mass]
  apply tsum_congr
  intro a
  by_cases ha : C a=i
  · simp [Set.indicator_of_mem,show a∈C ⁻¹' {i} from ha,ha]
  · simp [Set.indicator_of_notMem,show a∉C ⁻¹' {i} from ha,ha]

def complexExpect {A : Type*} (D : Law A) (H : A → ℂ) := ∑' a,(D.mass a:ℂ)*H a

private theorem complex_summable {A : Type*} (D : Law A) (H : A → ℂ) (hH : ∀ a,‖H a‖≤1) :
    Summable (fun a => (D.mass a:ℂ)*H a) := D.hasSum.summable.of_norm_bounded fun a => by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (D.nonneg a)]
  exact mul_le_of_le_one_right (D.nonneg a) (hH a)

theorem complexExpect_pushed {A B : Type*} (D : Law A) (C : A → B) (H : B → ℂ) (hH : ∀ a,‖H a‖≤1) :
    complexExpect (pushed D C) H=complexExpect D (fun a => H (C a)) := by
  have h := (complex_summable D (fun a => H (C a)) (fun a => hH _)).hasSum.tsum_fiberwise C
  unfold complexExpect
  rw [←h.tsum_eq]
  apply tsum_congr
  intro b
  change (((∑' a : C ⁻¹' {b},D.mass a):ℝ):ℂ)*H b=_
  rw [Complex.ofReal_tsum,←tsum_mul_right]
  exact tsum_congr (fun a => by rw [show C a=b from a.property])

/-- Pointwise convergence to a law of total mass one implies total variation
convergence on a discrete space. The sample measures may have mass at most one. -/
theorem l1_of_atoms {A : Type*} (D : ℕ → Law A) (D' : Law A) (h1 : D'.total=1)
    (h : ∀ a,Tendsto (fun n => (D n).mass a) atTop (𝓝 (D'.mass a))) :
    Tendsto (fun n => ∑' a,|(D n).mass a-D'.mass a|) atTop (𝓝 0) := by
  let f := fun n a => min ((D n).mass a) (D'.mass a)
  have hn (n : ℕ) (a : A) : 0≤f n a := le_min ((D n).nonneg a) (D'.nonneg a)
  have hf (n : ℕ) : Summable (f n) := Summable.of_nonneg_of_le (hn n) (fun _ => min_le_right ..) D'.hasSum.summable
  have ht : Tendsto (fun n => ∑' a,f n a) atTop (𝓝 1) := by
    rw [←h1,←D'.hasSum.tsum_eq]
    exact tendsto_tsum_of_dominated_convergence D'.hasSum.summable
      (fun a => by simpa only [min_self] using (h a).min (tendsto_const_nhds (x:=D'.mass a)))
      (.of_forall fun n a => by rw [Real.norm_eq_abs,abs_of_nonneg (hn n a)]; exact min_le_right ..)
  have hlim := ((tendsto_const_nhds (x:=(1:ℝ))).sub ht).const_mul 2
  simp only [sub_self,mul_zero] at hlim
  apply squeeze_zero' (.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _) _ hlim
  filter_upwards with n
  have he (a : A) : |(D n).mass a-D'.mass a|=(D n).mass a+D'.mass a-2*f n a := by
    by_cases ha : (D n).mass a≤D'.mass a
    · rw [abs_of_nonpos (sub_nonpos.mpr ha),show f n a=(D n).mass a from min_eq_left ha]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ha)),show f n a=D'.mass a from min_eq_right (le_of_not_ge ha)]; ring
  simp_rw [he]
  rw [((D n).hasSum.summable.add D'.hasSum.summable).tsum_sub ((hf n).mul_left 2),
    (D n).hasSum.summable.tsum_add D'.hasSum.summable, (D n).hasSum.tsum_eq,D'.hasSum.tsum_eq,h1,tsum_mul_left]
  linarith [(D n).total_le]

theorem bounded_of_atoms {A : Type*} (D : ℕ → Law A) (D' : Law A) (h1 : D'.total=1)
    (h : ∀ a,Tendsto (fun n => (D n).mass a) atTop (𝓝 (D'.mass a))) (H : A → ℂ) (hH : ∀ a,‖H a‖≤1) :
    Tendsto (fun n => complexExpect (D n) H) atTop (𝓝 (complexExpect D' H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun n => norm_nonneg _) _ (l1_of_atoms D D' h1 h)
  filter_upwards with n
  let F := fun a => ((D n).mass a:ℂ)*H a-(D'.mass a:ℂ)*H a
  have hF (a : A) : ‖F a‖≤|(D n).mass a-D'.mass a| := by
    rw [show F a=(((D n).mass a-D'.mass a:ℝ):ℂ)*H a by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hH a)
  have ha := ((D n).hasSum.summable.sub D'.hasSum.summable).abs
  have hs : Summable (fun a => ‖F a‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF ha
  change ‖(∑' a,((D n).mass a:ℂ)*H a)-(∑' a,(D'.mass a:ℂ)*H a)‖≤_
  rw [←(complex_summable (D n) H hH).tsum_sub (complex_summable D' H hH)]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hF ha)

/-- A finite vector can be tested by any bounded complex function after
convergence of its real joint probability generating functions. -/
theorem bounded_of_pgf {Ω Ω' ι : Type*} [Fintype ι] (D : ℕ → Law Ω) (D' : Law Ω') (h1 : D'.total=1)
    (C : ℕ → Ω → ι → ℕ) (C' : Ω' → ι → ℕ)
    (h : ∀ z : ι → ℝ, (∀ i,z i∈Set.Icc 0 1) → Tendsto (fun n => expect (D n) (fun a => joint z (C n a)))
      atTop (𝓝 (expect D' (fun a => joint z (C' a)))))
    (H : (ι → ℕ) → ℂ) (hH : ∀ a,‖H a‖≤1) :
    Tendsto (fun n => complexExpect (D n) (fun a => H (C n a))) atTop (𝓝 (complexExpect D' (fun a => H (C' a)))) := by
  have hpoint (v : ι → ℕ) := atoms_of_pgf D D' C C' h v
  have hb := bounded_of_atoms (fun n => pushed (D n) (C n)) (pushed D' C') h1
    (fun v => by simpa only [pushed_mass] using hpoint v) H hH
  simpa only [complexExpect_pushed _ _ H hH] using hb

def empirical {A : Type*} (S : Finset A) : Law A where
  mass a := if a∈S then 1/(S.card:ℝ) else 0
  nonneg a := by split <;> positivity
  total := (S.card:ℝ)/(S.card:ℝ)
  total_le := by by_cases h : (S.card:ℝ)=0 <;> simp [h]
  hasSum := by
    have hh : HasSum (fun a => if a∈S then 1/(S.card:ℝ) else 0) (∑ a∈S,if a∈S then 1/(S.card:ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero fun a ha => by simp [ha]
    simpa [nsmul_eq_mul,div_eq_mul_inv] using hh

theorem expect_empirical {A : Type*} (S : Finset A) (F : A → ℝ) :
    expect (empirical S) F=(∑ a∈S,F a)/(S.card:ℝ) := by
  rw [expect,tsum_eq_sum (s:=S) (fun a ha => by simp [empirical,ha]),sum_div]
  exact sum_congr rfl (fun a ha => by simp [empirical,ha,div_eq_mul_inv,mul_comm])

theorem complexExpect_empirical {A : Type*} (S : Finset A) (F : A → ℂ) :
    complexExpect (empirical S) F=(∑ a∈S,F a)/(S.card:ℂ) := by
  rw [complexExpect,tsum_eq_sum (s:=S) (fun a ha => by simp [empirical,ha]),sum_div]
  exact sum_congr rfl (fun a ha => by simp [empirical,ha,div_eq_mul_inv,mul_comm])

end
end Dedekind.JointDiscrete
