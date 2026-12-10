import Dedekind.StoppedMaximumModel

/-! # The full-interval and lower-half fixed-time maximum laws -/

open Finset MeasureTheory Filter
open scoped Topology

namespace Dedekind.StoppedMaximum

noncomputable section

private theorem point_limit (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) {t r : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ)/((N n:ℝ)+1)) atTop (𝓝 t)) (hr : r∈Gauss.unitInterval) :
    Tendsto (fun n => Gauss.digitPGF (N n) 0 (m n) r) atTop (𝓝 (Real.exp (-t/Real.log 2))) := by
  have hz : (0:ℝ) ∈ Gauss.unitInterval := by simp [Gauss.unitInterval]
  have hd : Tendsto (fun n : ℕ => (N n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n => (N n:ℝ)) (fun _ => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have he : Tendsto (fun n => Gauss.digitPGF (N n) 0 (m n) r-Gauss.gaussMean (Gauss.digitPGF (N n) 0 (m n)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => (125:ℝ)/((N n:ℝ)+1)) _ (tendsto_const_nhds.div_atTop hd)
    filter_upwards [hN.eventually_ge_atTop 4] with n hn
    simpa using Gauss.iterate_sub_gaussMean_le (show 0≤(125:ℝ)/((N n:ℝ)+1) by positivity)
      (Gauss.digitPGF_lip hn hz (m n)) 0 hr
  simpa using he.add (Gauss.gauss_maximum_survival N m hN hm)

private theorem full_mass (N m : ℕ) : volume.real (cylinders (digitWords N m)) = Gauss.digitPGF N 0 m 0 := by
  rw [volume_cylinders (Subset.rfl),sum_wordMass _ _ (by simp [Gauss.unitInterval])]

theorem full_fixed_law : FixedLaw 1 1 := by
  intro N m hN t hm
  apply (point_limit N m hN hm (r:=0) (by simp [Gauss.unitInterval])).congr'
  filter_upwards with n
  have hh : cylinders (digitWords (N n) (m n)) ∩ Set.Iic (1:ℝ) = cylinders (digitWords (N n) (m n)) :=
    Set.inter_eq_left.mpr (fun _ hx => (cylinders_sub (Subset.rfl) hx).2)
  simp only [one_mul,clipped,hh,full_mass]

private theorem mem_cylinders {s : Finset (List ℕ)} {x : ℝ} :
    x ∈ cylinders s ↔ ∃ w ∈ s, x ∈ realWordCell w := by simp [cylinders]

private theorem first_one_part (N m : ℕ) (hN : 1≤N) :
    cylinders ((digitWords N m).image (List.cons 1)) = cylinders (digitWords N (m+1)) ∩ Set.Ioi (1/2:ℝ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,hw,hx⟩ := mem_cylinders.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have hc : 1::v ∈ digitWords N (m+1) := by
      rw [digitWords]
      exact mem_biUnion.mpr ⟨0,by simpa using hN,mem_image.mpr ⟨v,hv,rfl⟩⟩
    have h := realWordCell_subset_of_prefix (w:=[1]) (v:=1::v) ⟨v,rfl⟩
      (fun b hb => ((mem_digitWords _ _ _).mp hc).2 b hb |>.1) hx
    exact ⟨mem_cylinders.mpr ⟨_,hc,hx⟩,by norm_num [realWordCell,wordEndpoints] at h; exact h.1⟩
  · rintro ⟨hx,hh⟩
    obtain ⟨w,hw,hx⟩ := mem_cylinders.mp hx
    rw [digitWords] at hw
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    suffices hb : b=0 by
      subst b
      exact mem_cylinders.mpr ⟨_,mem_image.mpr ⟨v,hv,rfl⟩,hx⟩
    by_contra hn
    have hr : (2:ℝ)≤(b:ℝ)+1 := by exact_mod_cast (show 2≤b+1 by omega)
    have he := (wordEndpoints_bounds v (fun k hk => ((mem_digitWords _ _ _).mp hv).2 k hk |>.1)).1
    have ht := hx.2
    change x ≤ 1 / (((b+1:ℕ):ℝ)+(wordEndpoints v).1) at ht
    push_cast at ht
    exact (not_le_of_gt hh) (ht.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)))

private theorem half_identity (N m : ℕ) (hN : 1≤N) :
    2*clipped (1/2) (cylinders (digitWords N m)) =
      2*Gauss.digitPGF N 0 m 0-Gauss.digitPGF N 0 (m-1) 1 := by
  cases m with
  | zero =>
    norm_num [digitWords,Gauss.digitPGF,clipped,cylinders,realWordCell,wordEndpoints,Set.Ioc_inter_Iic]
  | succ m =>
    let D := digitWords N (m+1)
    let F := (digitWords N m).image (List.cons 1)
    have hF : F ⊆ D := by
      intro w hw
      exact mem_biUnion.mpr ⟨0,by simpa using hN,hw⟩
    have he : cylinders F = cylinders D ∩ Set.Ioi (1/2:ℝ) := first_one_part N m hN
    have hf : volume (cylinders D) ≠ ⊤ := measure_ne_top_of_subset (cylinders_sub (Subset.rfl)) (by simp)
    have hm : MeasurableSet (cylinders F) := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc
    have hset : cylinders D ∩ Set.Iic (1/2:ℝ) = cylinders D \ cylinders F := by
      rw [he]
      ext x
      simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_diff,Set.mem_Ioi]
      exact ⟨fun h => ⟨h.1,fun h' => (not_lt_of_ge h.2) h'.2⟩,
        fun h => ⟨h.1,le_of_not_gt (fun hf => h.2 ⟨h.1,hf⟩)⟩⟩
    have hmass := volume_cylinders hF
    have hh : volume.real (cylinders F) = (1/2:ℝ)*Gauss.digitPGF N 0 m 1 := by
      rw [hmass, ← sum_wordMass _ _ (show (1:ℝ)∈Gauss.unitInterval by simp [Gauss.unitInterval]),mul_sum]
      change (∑ w ∈ (digitWords N m).image (List.cons 1), wordMass 0 w) = _
      rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      apply sum_congr rfl
      intro w hw
      have h := wordMass_cons 0 w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)
        (show (0:ℝ)∈Gauss.unitInterval by simp [Gauss.unitInterval])
      norm_num [Gauss.weight_closed,Gauss.branch,Gauss.den] at h
      simpa only [wordMass_zero] using h
    change 2*clipped (1/2) (cylinders D) = _
    rw [clipped,hset,measureReal_diff (he ▸ Set.inter_subset_left) hm hf,hh,full_mass]
    simp only [Nat.add_sub_cancel]
    ring

theorem half_fixed_law : FixedLaw (1/2) 2 := by
  intro N m hN t hm
  have hd : Tendsto (fun n : ℕ => (N n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => (N n:ℝ)) (fun _ => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have hsmall : Tendsto (fun n => (1:ℝ)/((N n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
  have hpred : Tendsto (fun n => ((m n-1:ℕ):ℝ)/((N n:ℝ)+1)) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hm.sub hsmall) hm
    · intro n
      dsimp
      rw [← one_div,← sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hn : m n ≤ m n-1+1 := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast hn)
    · intro n
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le (m n) 1)) (by positivity)
  have ha := point_limit N m hN hm (r:=0) (by simp [Gauss.unitInterval])
  have hb := point_limit N (fun n => m n-1) hN hpred (r:=1) (by simp [Gauss.unitInterval])
  have hc := (ha.const_mul 2).sub hb
  rw [show 2*Real.exp (-t/Real.log 2)-Real.exp (-t/Real.log 2)=Real.exp (-t/Real.log 2) by ring] at hc
  apply hc.congr'
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  exact (half_identity _ _ hn).symm

end
end Dedekind.StoppedMaximum
