import Dedekind.CauchyStair
import Dedekind.CauchyExponent

/-! # Passage from Poisson bins to the symmetric Cauchy exponent -/

open Finset Set MeasureTheory Filter Real
open scoped Classical BigOperators Topology Interval

namespace Dedekind.CauchyStair

noncomputable section

def delta (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹
def low (j : ℕ) : ℝ := (delta j)^4
def mesh (j : ℕ) : ℝ := (delta j)^6
def bins (j : ℕ) : ℕ := (j+1)^7
def high (j : ℕ) : ℝ := edge (low j) (mesh j) (bins j)
def approx (j : ℕ) (y : ℝ) : ℝ := stair (low j) (mesh j) (bins j) y
def exponent (ε h : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (12/π^2)*∑ i∈range m, (1/edge ε h i-1/edge ε h (i+1))*(cos (t*edge ε h i)-1)

theorem delta_pos (j : ℕ) : 0<delta j := by unfold delta; positivity
theorem low_pos (j : ℕ) : 0<low j := pow_pos (delta_pos _) _
theorem mesh_pos (j : ℕ) : 0 < mesh j := pow_pos (delta_pos _) _
theorem delta_limit : Tendsto delta atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ))
    (fun j => by dsimp; linarith) tendsto_natCast_atTop_atTop)
theorem low_limit : Tendsto low atTop (𝓝 0) := by simpa [low] using delta_limit.pow 4
theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := by simpa [mesh] using delta_limit.pow 6
theorem high_eq (j : ℕ) : high j=low j+((j:ℝ)+1) := by
  dsimp [high,edge,bins,mesh,delta]
  push_cast
  field_simp
theorem high_limit : Tendsto high atTop atTop := by
  apply tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ)) _ tendsto_natCast_atTop_atTop
  intro j
  rw [high_eq]
  linarith [low_pos j]
theorem high_pos (j : ℕ) : 0<high j := by rw [high_eq]; linarith [low_pos j,Nat.cast_nonneg (α:=ℝ) j]

private theorem stair_range {ε h y : ℝ} (he : 0<ε) (hh : 0<h) (hy : 0≤y) (m : ℕ) :
    stair ε h m y ∈ Set.Icc 0 y := by
  induction m with
  | zero => simp [stair,hy]
  | succ m ih =>
    have e : stair ε h (m+1) y=stair ε h m y+
        (if edge ε h m<y ∧ y≤edge ε h (m+1) then edge ε h m else 0) := sum_range_succ ..
    rw [e]
    split_ifs with H
    · rw [stair_zero_of_gt hh.le m H.1,zero_add]
      exact ⟨by unfold edge; positivity,H.1.le⟩
    · simpa using ih

theorem approx_limit {y : ℝ} (hy : 0<y) : Tendsto (fun j => approx j y) atTop (𝓝 y) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ mesh_limit
  filter_upwards [low_limit.eventually_lt_const hy,high_limit.eventually_ge_atTop y] with j he hh
  simpa only [Real.dist_eq,abs_sub_comm,approx] using stair_error (mesh_pos j) he (bins j) hh

private theorem one_sub_cos_small (u : ℝ) : 1-cos u ≤ u^2/2 := by
  have h := Real.sin_sq_le_sq (x:=u/2)
  have he := Real.cos_two_mul' (u/2)
  rw [show 2*(u/2)=u by ring] at he
  nlinarith [Real.sin_sq_add_cos_sq (u/2)]

private theorem kernel_bound {y z : ℝ} (hy : 0<y) (hz : z∈Set.Icc 0 y) (t : ℝ) :
    ‖(1-cos (t*z))/y^2‖ ≤ (t^2+4)*(1+y^2)⁻¹ := by
  have hn : 0≤1-cos (t*z) := sub_nonneg.mpr (cos_le_one _)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (sq_nonneg _)),←div_eq_mul_inv]
  apply (div_le_div_iff₀ (sq_pos_of_pos hy) (by positivity)).mpr
  have hp : z^2≤y^2 := pow_le_pow_left₀ hz.1 hz.2 2
  have hsmall := one_sub_cos_small (t*z)
  have hl : 1-cos (t*z) ≤ t^2*y^2/2 := by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg t)]
  have hlarge : 1-cos (t*z)≤2 := by linarith [neg_one_le_cos (t*z)]
  nlinarith [mul_le_mul_of_nonneg_right hlarge (sq_nonneg y),sq_nonneg (t*y)]

private theorem measurable_stair (ε h : ℝ) (m : ℕ) : Measurable (stair ε h m) := by
  change Measurable (fun y : ℝ => ∑ i∈range m,
    if edge ε h i<y ∧ y≤edge ε h (i+1) then edge ε h i else 0)
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_Ioc (a:=edge ε h i) (b:=edge ε h (i+1)))
    measurable_const measurable_const

private def cell (ε h t : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (Ioc (edge ε h i) (edge ε h (i+1))).indicator
    (fun u : ℝ => (1-cos (t*edge ε h i))/u^2) y

private theorem cell_sum {ε h : ℝ} (hh : 0<h) (m : ℕ) (t y : ℝ) :
    (1-cos (t*stair ε h m y))/y^2 = ∑ i∈range m,cell ε h t i y := by
  induction m with
  | zero => simp [stair]
  | succ m ih =>
    rw [sum_range_succ,←ih]
    by_cases hm : y∈Ioc (edge ε h m) (edge ε h (m+1))
    · rw [stair_event ε h hh (m+1) m (by omega) hm,stair_zero_of_gt hh.le m hm.1]
      simp [cell,hm]
    · have he : stair ε h (m+1) y=stair ε h m y := by
        simp [stair,sum_range_succ,show ¬(edge ε h m<y ∧ y≤edge ε h (m+1)) from hm]
      rw [he]
      simp [cell,hm]

private theorem inv_square_int {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ y in Ioc a b,1/y^2) = 1/a-1/b := by
  rw [← intervalIntegral.integral_of_le hab]
  have hh := integral_zpow (a:=a) (b:=b) (n:=(-2:ℤ))
    (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hab]; exact fun h => ha.not_ge h.1⟩)
  norm_num [one_div] at hh ⊢
  exact hh.trans (by ring)

private theorem integrate_cells {ε h : ℝ} (he : 0<ε) (hh : 0<h) (m : ℕ) (t : ℝ) :
    (∫ y in Ioi (0:ℝ), (1-cos (t*stair ε h m y))/y^2) =
      ∑ i∈range m,(1/edge ε h i-1/edge ε h (i+1))*(1-cos (t*edge ε h i)) := by
  have pos (i : ℕ) : 0<edge ε h i := by unfold edge; positivity
  have sub (i : ℕ) : Ioc (edge ε h i) (edge ε h (i+1)) ⊆ Ioi (0:ℝ) :=
    fun x hx => (pos i).trans hx.1
  have cont (i : ℕ) : ContinuousOn (fun u : ℝ => (1-cos (t*edge ε h i))/u^2)
      (Icc (edge ε h i) (edge ε h (i+1))) := by
    exact continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ ((pos i).trans_le hx.1).ne')
  have hint (i : ℕ) : Integrable (cell ε h t i) (volume.restrict (Ioi (0:ℝ))) := by
    have hu := (cont i).integrableOn_compact (μ:=volume) isCompact_Icc
    exact (hu.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc |>.restrict
  simp_rw [cell_sum hh]
  rw [integral_finset_sum _ (fun i _ => hint i)]
  apply sum_congr rfl
  intro i _
  unfold cell
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (sub i)]
  simp_rw [div_eq_mul_one_div (1-cos _)]
  rw [integral_const_mul,inv_square_int (pos i) (edge_mono ε hh.le (Nat.le_succ i)),mul_comm]

/-- The exact limiting exponent of the finite Poisson approximations. -/
theorem exponent_limit (t : ℝ) :
    Tendsto (fun j => exponent (low j) (mesh j) (bins j) t) atTop (𝓝 (-(6/π)*|t|)) := by
  let F := fun (j : ℕ) (y : ℝ) => (1-cos (t*approx j y))/y^2
  have hd := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (fun y : ℝ => (t^2+4)*(1+y^2)⁻¹)
    (F:=F) (f:=fun y : ℝ => (1-cos (t*y))/y^2)
    (fun j => by
      have hm := measurable_stair (low j) (mesh j) (bins j)
      dsimp [F,approx]
      exact (measurable_const.sub (continuous_cos.measurable.comp (measurable_const.mul hm))).div
        (measurable_id.pow_const 2) |>.aestronglyMeasurable)
    ((integrable_inv_one_add_sq.const_mul (t^2+4)).integrableOn)
    (fun j => by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
      exact kernel_bound hy (stair_range (low_pos j) (mesh_pos j) hy.le (bins j)) t)
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
      exact (tendsto_const_nhds.sub (continuous_cos.continuousAt.tendsto.comp
        ((approx_limit hy).const_mul t))).div_const (y^2))
  rw [CauchyExponent.integral_one_sub_cos_mul] at hd
  have hh := hd.const_mul (-(12/π^2))
  have hc : -(6/π)*|t| = -(12/π^2)*(|t| * π/2) := by field_simp [Real.pi_ne_zero]; ring
  rw [hc]
  apply hh.congr
  intro j
  dsimp [F,approx,exponent]
  rw [integrate_cells (low_pos j) (mesh_pos j)]
  rw [neg_mul,←mul_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

end
end Dedekind.CauchyStair
