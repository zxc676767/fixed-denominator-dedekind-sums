import Dedekind.GeneralExceedanceGrid

/-! # Cross-pairs in the proven shallow decorrelation range -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.GeneralExceedance
open FixedDenominator PricingMedian
open GeneralStopped (cutoff)
open GeneralEntire (window)
open SevenOppositeMoments (stopped stopped_spec stoppedIn_iff)
open StoppedCounts (level level_sub)
noncomputable section

def jointAtom (τ x : ℝ) (q i j : ℕ) : ℝ :=
  sampleMass (units q) fun a => endCount false τ x q a=i ∧ endCount true τ x q a=j

private theorem joint_eq {q : ℕ} [NeZero q] (τ x : ℝ)
    (hQ : 1≤cutoff τ q) (i j : ℕ) :
    jointAtom τ x q i j = SevenFoldedCorrelation.endsProbability q (cutoff τ q)
      (level (cutoff τ q) (window x q+1) i) (level (cutoff τ q) (window x q+1) j) := by
  let Q := cutoff τ q
  let B := window x q+1
  have hQ' : 1≤Q := hQ
  rw [jointAtom,mass_units,SevenFoldedCorrelation.endsProbability]
  apply congrArg (fun z : ℝ=>z/q.totient)
  calc
    _ = ∑ u : (ZMod q)ˣ, if SevenFoldedCorrelation.stoppedIn Q (level Q B i) (digits u.val.val q) ∧
        SevenFoldedCorrelation.stoppedIn Q (level Q B j) (digits u.val.val q).reverse then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro u _
      rw [stoppedIn_iff hQ' (level Q B i) (level_sub ..),stoppedIn_iff hQ' (level Q B j) (level_sub ..)]
      simp [Q,B,level,endCount,readEnd,(stopped_spec hQ _).1]
    _ = _ := by
      rw [←Finset.sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj]
      apply congrArg Finset.card
      ext u
      simp [Q,B]

/-- The two stopped counts have independent Poisson atoms at every modulus in the shallow range. -/
theorem shallow_atoms {τ x : ℝ} (ht : 0<τ) (hs : τ<1/16) (hx : 0<x) (i j : ℕ) :
    Tendsto (fun q => jointAtom τ x q i j) atTop (𝓝 (poissonMass (τ*rate x) i*poissonMass (τ*rate x) j)) := by
  obtain ⟨C,δ,hC,hδ,he⟩ := GeneralStopped.eventual_ends_error τ ht.le hs
  have hdec := (((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C)
  rw [mul_zero] at hdec
  let L := fun q => atom 1 1 (cutoff τ q) (window x q+1) i
  let R := fun q => atom (1/2) 2 (cutoff τ q) (window x q+1) j
  have hd : Tendsto (fun q => jointAtom τ x q i j - L q*R q) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdec
    filter_upwards [he,eventually_gt_atTop 2] with q hh hq
    letI : NeZero q := ⟨by omega⟩
    obtain ⟨hQ,_,_⟩ := GeneralEntire.cutoff_geometry ht (by linarith : τ<1/2) hq
    rw [Real.norm_eq_abs,joint_eq τ x hQ]
    dsimp only [L,R]
    rw [atom_full,atom_half,SevenStoppedCorrelation.mass_eq_volume _ (level_sub ..),
      SevenFoldedCorrelation.halfMass_eq_volume _ (level_sub ..)]
    exact hh _ _ (level_sub ..) (level_sub ..)
  have hl := continuous_atoms (h:=1) (γ:=1) (Or.inl ⟨rfl,rfl⟩) ht hx i
  have hr := continuous_atoms (h:=1/2) (γ:=2) (Or.inr ⟨rfl,rfl⟩) ht hx j
  simpa only [L,R,sub_add_cancel,zero_add] using hd.add (hl.mul hr)

private theorem sum_average {ι : Type*} (S : Finset ι) (q : ℕ) (f : ι→ℕ→ℝ) :
    (∑ i∈S,average q (f i))=average q (fun a => ∑ i∈S,f i a) := by
  unfold average
  rw [←sum_div,sum_comm]

private theorem small_product (T u v : ℕ) :
    (∑ i∈range T,∑ j∈range T,(i:ℝ)*j*(if u=i ∧ v=j then 1 else 0))≤(u:ℝ)*v := by
  have he (i j : ℕ) : (i:ℝ)*j*(if u=i∧v=j then 1 else 0) =
      if u=i then (if v=j then (i:ℝ)*j else 0) else 0 := by split_ifs <;> simp_all
  simp_rw [he]
  simp only [sum_ite_irrel,sum_const_zero]
  by_cases hu : u<T <;> by_cases hv : v<T <;> simp [hu,hv,mem_range] <;> positivity

def crossMean (τ x : ℝ) (q : ℕ) := average q fun a => (endCount false τ x q a:ℝ)*(endCount true τ x q a:ℝ)

private theorem partial_product (T : ℕ) (τ x : ℝ) (q : ℕ) :
    (∑ i∈range T,∑ j∈range T,(i:ℝ)*j*jointAtom τ x q i j) ≤ crossMean τ x q := by
  have he (i j : ℕ) : jointAtom τ x q i j=average q (fun a =>
      if endCount false τ x q a=i∧ endCount true τ x q a=j then 1 else 0) := by
    unfold jointAtom sampleMass average
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun S : Finset ℕ => (S.card:ℝ)/(units q).card)
    ext a
    simp
  simp_rw [he,←average_mul,sum_average]
  exact average_mono (fun a _ => small_product T _ _)

/-- The full, untruncated product already contains the truncated cross-pairs. -/
theorem shallow_product_lower {τ x : ℝ} (ht : 0<τ) (hs : τ<1/16) (hx : 0<x)
    {z : ℝ} (hz : z<(τ*rate x)^2) : ∀ᶠ q : ℕ in atTop, z<crossMean τ x q := by
  let μ := τ*rate x
  let p := fun T : ℕ => ∑ i∈range T,(i:ℝ)*poissonMass μ i
  have hp : Tendsto p atTop (𝓝 μ) := by
    simpa only [p,Nat.descFactorial_one,pow_one] using (poisson_factorial_sum μ 1).tendsto_sum_nat
  obtain ⟨T,hT⟩ := ((hp.pow 2).eventually_const_lt hz).exists
  have hq := tendsto_finset_sum (range T) (fun i _ => tendsto_finset_sum (range T)
    (fun j _ => (shallow_atoms ht hs hx i j).const_mul ((i:ℝ)*j)))
  have he : (∑ i∈range T,∑ j∈range T,(i:ℝ)*j*(poissonMass μ i*poissonMass μ j))=(p T)^2 := by
    unfold p
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have hh := hq.eventually_const_lt (he ▸ hT)
  exact hh.mono fun q hq => hq.trans_le (partial_product T τ x q)

end
end Dedekind.GeneralExceedance
