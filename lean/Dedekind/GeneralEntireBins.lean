import Dedekind.GeneralEntireProfiles
import Dedekind.SevenParityGrouped

/-! # Marked finite-dimensional laws along denominator sequences -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.GeneralEntire
open SevenParity (Index selected profile target binLaw gridBin recover)
open JointDiscrete
noncomputable section

def observed (r : ℕ→ℝ) (d M a : ℕ) (i : Index d) :=
  selected i.1 (digits a M) (window (r i.2) M+1)

private theorem scaled_ordered {c : ParityPGF.RealProfile} (hc : c.Pairwise (fun u v => u.1≤v.1)) (M : ℕ) :
    ParityPGF.Ordered (scaled c M) := List.pairwise_map.mpr (hc.imp fun h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg M)))

private theorem profile_powers {d : ℕ} (r : ℕ→ℝ) (z : Fin d→ℝ) (M : ℕ) (w : List ℕ) (b : Bool) :
    ParityPGF.powers (scaled (profile r z) M) w b=∏ i,z i^(selected b w (window (r i) M+1)) := by
  simp [ParityPGF.powers,scaled,profile,selected,List.map_ofFn,List.prod_ofFn,Function.comp_def]

theorem bins_pgf (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hb : BranchControl q)
    {d : ℕ} (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r) (z : Index d→ℝ) (hz : ∀ i,z i∈Gauss.unitInterval) :
    Tendsto (fun n => expect (empirical (units (q n))) (fun a => joint z (observed r d (q n) a))) atTop
      (𝓝 (expect (binLaw r hr hm d) (fun v => joint z (target v)))) := by
  let Z := fun b (j : Fin d) => z (b,j)
  let c := fun b => profile r (Z b)
  have hv (b : Bool) : ParityPGF.Valid (r 0) (c b) := by
    intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hm (Nat.zero_le _),hz (b,j)⟩
  have ho (b : Bool) : (c b).Pairwise fun u v => u.1≤v.1 := List.pairwise_ofFn.mpr fun _ _ hij => hm hij.le
  have h := entire_profile q hq hb (hr 0) (c true) (c false) (hv true) (hv false)
  rw [SevenParity.target_pgf]
  apply h.congr'
  filter_upwards with n
  rw [expect_empirical,average]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [ParityPGF.wordTest_cumulative _ _ _ (scaled_ordered (ho true) _) (scaled_ordered (ho false) _)]
  simp only [joint,Fintype.prod_prod_type,Fintype.prod_bool,c,profile_powers,observed,Z]

theorem bins_test (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hb : BranchControl q)
    {d : ℕ} (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r) (H : (Index d→ℕ)→ℂ) (hH : ∀ v,‖H v‖≤1) :
    Tendsto (fun n => (∑ a∈units (q n),H (observed r d (q n) a))/((units (q n)).card:ℂ)) atTop
      (𝓝 (complexExpect (binLaw r hr hm d) (fun v => H (target v)))) := by
  simpa only [complexExpect_empirical] using
    bounded_of_pgf (fun n => empirical (units (q n))) (binLaw r hr hm d) rfl
      (fun n => observed r d (q n)) target (fun z hz => bins_pgf q hq hb r hr hm z hz) H hH

theorem recover_observed {d : ℕ} (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r) (M a : ℕ)
    (hM : 0<Real.log (M:ℝ)) (i : Index d) : recover (observed r d M a) i=FixedDenominator.markedCount M a (gridBin r i) := by
  rcases i with ⟨b,i⟩
  have ht (j : ℕ) : FixedDenominator.markedCount M a ⟨b,r j,none⟩=selected b (digits a M) (window (r j) M+1) :=
    SevenParity.marked_tail a b (hr _).le hM
  by_cases hi : i.val+1 < d
  · have he := SevenParity.marked_interval M a b (r i) (r (i+1)) (hm (Nat.le_succ _))
    simp only [recover,observed,gridBin,hi,↓reduceDIte,↓reduceIte]
    rw [←ht,←ht]
    omega
  · simp only [recover,observed,gridBin,hi,↓reduceDIte,↓reduceIte]
    exact (ht i).symm

theorem grid_grouped_atoms (q : ℕ→ℕ) (hq : Tendsto q atTop atTop) (hb : BranchControl q)
    {d : ℕ} {J : Type*} [Fintype J] (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r)
    (S : J→Finset (Index d)) (hS : ∀ j k : J,j≠k → Disjoint (S j) (S k)) (k : J→ℕ) :
    Tendsto (fun n => PricingMedian.sampleMass (units (q n))
      (fun a => ∀ j,(∑ i∈S j,FixedDenominator.markedCount (q n) a (gridBin r i))=k j)) atTop
      (𝓝 (∏ j,FixedDenominator.poissonMass (∑ i∈S j,(gridBin r i).intensity) (k j))) := by
  let H := fun c : Index d→ℕ => (isAtom (grouped S (recover c)) k:ℂ)
  have hH (c : Index d→ℕ) : ‖H c‖≤1 := by unfold H isAtom; split <;> norm_num
  have h := bins_test q hq hb r hr hm H hH
  have hm' (i : Index d) : 0 ≤ SevenParity.intensity r i := mul_nonneg (by positivity) (SevenParity.width_nonneg hr hm _)
  have he : complexExpect (binLaw r hr hm d) (fun v => H (target v)) =
      ((∏ j,FixedDenominator.poissonMass (∑ i∈S j,(gridBin r i).intensity) (k j):ℝ):ℂ) := by
    simp only [H,SevenParity.recover_target,complexExpect_ofReal,SevenParity.grid_intensity]
    exact congrArg (fun x : ℝ => (x:ℂ)) (grouped_atom (SevenParity.intensity r) hm' S hS k)
  rw [he] at h
  apply Filter.tendsto_ofReal_iff.mp
  apply h.congr'
  filter_upwards [hq.eventually_gt_atTop 1] with n hn
  have hl : 0<Real.log (q n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  let A := units (q n)
  let C := fun a j => ∑ i∈S j,FixedDenominator.markedCount (q n) a (gridBin r i)
  change (∑ a∈A,H (observed r d (q n) a))/(A.card:ℂ)=(PricingMedian.sampleMass A _ : ℂ)
  rw [←complexExpect_empirical,←empirical_atoms A C k,←complexExpect_ofReal]
  apply congrArg (complexExpect (empirical A))
  funext a
  have hc : recover (observed r d (q n) a)=(fun i => FixedDenominator.markedCount (q n) a (gridBin r i)) :=
    funext (recover_observed r hr hm (q n) a hl)
  simp only [H,hc]
  rfl

end
end Dedekind.GeneralEntire
