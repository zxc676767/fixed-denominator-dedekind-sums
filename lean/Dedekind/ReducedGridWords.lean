import Dedekind.ReducedGridDigits
import Dedekind.GaussTransfer

/-! # Actual Euclidean prefixes and the intervals of inverse Gauss branches -/

open Filter Finset
open scoped Topology

namespace Dedekind

/-- Each inverse branch is decreasing, so adjoining a digit interchanges the two endpoints. -/
noncomputable def wordEndpoints : List ℕ → ℝ × ℝ
  | [] => (0, 1)
  | b::w => (1/((b : ℝ)+(wordEndpoints w).2), 1/((b : ℝ)+(wordEndpoints w).1))

theorem wordEndpoints_bounds (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    0 ≤ (wordEndpoints w).1 ∧ (wordEndpoints w).1 < (wordEndpoints w).2 ∧
      (wordEndpoints w).2 ≤ 1 := by
  induction w with
  | nil => norm_num [wordEndpoints]
  | cons b w ih =>
    obtain ⟨hl, hlr, _⟩ := ih (fun k hk => hw k (by simp [hk]))
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast hw b (by simp)
    simp only [wordEndpoints]
    exact ⟨(one_div_pos.mpr (by linarith)).le, one_div_lt_one_div_of_lt (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩

/-- The same inverse branches used by the Gauss transfer operator. -/
noncomputable def wordInverse : List ℕ → ℝ → ℝ
  | [], x => x
  | b::w, x => Gauss.branch (b-1) (wordInverse w x)

private theorem branch_as_recip {b : ℕ} (hb : 0 < b) (x : ℝ) :
    Gauss.branch (b-1) x = 1/((b : ℝ)+x) := by
  simp [Gauss.branch, Gauss.den, Nat.cast_sub (show 1 ≤ b from hb)]

theorem wordInverse_image (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    (wordInverse w) '' Set.Icc 0 1 = Set.Icc (wordEndpoints w).1 (wordEndpoints w).2 := by
  induction w with
  | nil => simp [wordInverse, wordEndpoints]
  | cons b w ih =>
    have hb := hw b (by simp)
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hW : ∀ k ∈ w, 0 < k := fun k hk => hw k (by simp [hk])
    obtain ⟨hl, hlr, _⟩ := wordEndpoints_bounds w hW
    have hbr : 0 < (b : ℝ)+(wordEndpoints w).2 := by linarith
    have hbl : 0 < (b : ℝ)+(wordEndpoints w).1 := by linarith
    ext x
    simp only [Set.mem_image, Set.mem_Icc, wordEndpoints]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hi : wordInverse w t ∈ Set.Icc (wordEndpoints w).1 (wordEndpoints w).2 := by
        rw [← ih hW]
        exact ⟨t, ht, rfl⟩
      rw [wordInverse, branch_as_recip hb]
      exact ⟨one_div_le_one_div_of_le (by linarith [hi.1]) (by linarith [hi.2]),
        one_div_le_one_div_of_le hbl (by linarith [hi.1])⟩
    · rintro ⟨hx, hy⟩
      have hxp : 0 < x := (one_div_pos.mpr hbr).trans_le hx
      let y := 1/x-b
      have hleft : (wordEndpoints w).1 ≤ y := by
        have h := (le_div_iff₀ hbl).mp hy
        apply le_sub_iff_add_le.mpr
        apply (le_div_iff₀ hxp).mpr
        linarith
      have hright : y ≤ (wordEndpoints w).2 := by
        have h := (div_le_iff₀ hbr).mp hx
        apply sub_le_iff_le_add.mpr
        apply (div_le_iff₀ hxp).mpr
        linarith
      obtain ⟨t, ht, he⟩ : y ∈ (wordInverse w) '' Set.Icc 0 1 := (ih hW).symm ▸ ⟨hleft, hright⟩
      refine ⟨t, ht, ?_⟩
      rw [wordInverse, he, branch_as_recip hb]
      simp [y, add_sub_cancel]

private theorem reciprocal_tail {a q b : ℕ} (ha : 0 < a) (hq : 0 < q) (hb : 0 < b)
    (he : q/a=b) :
    (a : ℝ)/q = 1/((b : ℝ)+((q%a : ℕ) : ℝ)/a) := by
  have h := Nat.mod_add_div q a
  rw [he] at h
  have hr : ((q%a : ℕ) : ℝ) + (a : ℝ)*b = q := by exact_mod_cast h
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hq.ne') (by positivity)).mpr
  rw [mul_add, mul_comm (a : ℝ) (_/_), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ha.ne'), one_mul]
  linarith

/-- Every rational in the interior has the indicated Euclidean prefix, and
every rational with the prefix lies in the closed inverse-branch interval. -/
theorem word_prefix_sandwich (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) {a q : ℕ}
    (hq : 0 < q) (haq : a ≤ q) :
    ((wordEndpoints w).1 < (a : ℝ)/q ∧ (a : ℝ)/q < (wordEndpoints w).2 →
      w <+: digits a q) ∧
    (w <+: digits a q → (wordEndpoints w).1 ≤ (a : ℝ)/q ∧ (a : ℝ)/q ≤ (wordEndpoints w).2) := by
  induction w generalizing a q with
  | nil =>
    simp only [wordEndpoints, List.nil_prefix, implies_true, true_implies, true_and]
    exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast haq)⟩
  | cons b w ih =>
    have hb := hw b (by simp)
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hW : ∀ k ∈ w, 0 < k := fun k hk => hw k (by simp [hk])
    obtain ⟨hl, hlr, hr⟩ := wordEndpoints_bounds w hW
    have hbl : 0 < (b : ℝ)+(wordEndpoints w).1 := by linarith
    have hbr : 0 < (b : ℝ)+(wordEndpoints w).2 := by linarith
    simp only [wordEndpoints]
    by_cases ha : a = 0
    · subst a
      simp [not_lt.mpr hbr.le]
    · have hap := Nat.pos_of_ne_zero ha
      have hy : (0 : ℝ) ≤ ((q%a : ℕ) : ℝ)/a := by positivity
      have hd : 0 < (b : ℝ)+((q%a : ℕ) : ℝ)/a := by linarith
      have ⟨hforward, hback⟩ := ih hW hap (Nat.mod_lt q hap).le
      rw [digits_step ha, List.cons_prefix_cons]
      constructor
      · rintro ⟨hx, hx'⟩
        have hlo : 1/((b : ℝ)+1) ≤ 1/((b : ℝ)+(wordEndpoints w).2) :=
          one_div_le_one_div_of_le hbr (by linarith)
        have hhi : 1/((b : ℝ)+(wordEndpoints w).1) ≤ 1/(b : ℝ) :=
          one_div_le_one_div_of_le hb' (by linarith)
        have hk := (firstQuotient_iff_bounds hap hq hb).mpr
          ⟨hlo.trans_lt hx, hx'.le.trans hhi⟩
        rw [reciprocal_tail hap hq hb hk] at hx hx'
        have h₁ := (one_div_lt_one_div hd hbl).mp hx'
        have h₂ := (one_div_lt_one_div hbr hd).mp hx
        exact ⟨hk.symm, hforward ⟨by linarith, by linarith⟩⟩
      · rintro ⟨hk, hprefix⟩
        obtain ⟨h₁, h₂⟩ := hback hprefix
        rw [reciprocal_tail hap hq hb hk.symm]
        exact ⟨one_div_le_one_div_of_le hd (by linarith), one_div_le_one_div_of_le hbl (by linarith)⟩

noncomputable def wordSample (q : ℕ) (w : List ℕ) : Finset ℕ := by
  classical
  exact (units q).filter fun a => w <+: digits a q

private theorem reduced_equal_den {a b q m : ℕ} (hq : 0 < q) (hm : 0 < m) (ha : a ∈ units q)
    (hb : b ∈ units m) (h : (a : ℝ)/q=(b : ℝ)/m) : q=m := by
  have he := (div_eq_div_iff (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hm.ne')).mp h
  have hn : a*m=b*q := by exact_mod_cast he
  have ha' : a.Coprime q := (Finset.mem_filter.mp ha).2
  have hb' : b.Coprime m := (Finset.mem_filter.mp hb).2
  apply Nat.dvd_antisymm
  · exact ha'.symm.dvd_of_dvd_mul_left (hn ▸ dvd_mul_left q b)
  · exact hb'.symm.dvd_of_dvd_mul_left (hn.symm ▸ dvd_mul_left m a)

/-- A fixed real endpoint can belong to at most one positive reduced denominator. -/
theorem eventually_avoids_grid_point (x : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ a ∈ units q, (a : ℝ)/q ≠ x := by
  by_cases hx : ∃ (m b : ℕ), 0 < m ∧ b ∈ units m ∧ (b : ℝ)/m=x
  · obtain ⟨m, b, hm, hb, he⟩ := hx
    filter_upwards [eventually_ge_atTop (m+1)] with q hq a ha hv
    have := reduced_equal_den (show 0 < q by omega) hm ha hb (hv.trans he.symm)
    omega
  · filter_upwards [eventually_ge_atTop 1] with q hq a ha he
    exact hx ⟨q, a, hq, ha, he⟩

theorem wordSample_eventually_eq_gridInterval (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    ∀ᶠ q : ℕ in atTop, wordSample q w = gridInterval q (wordEndpoints w).1 (wordEndpoints w).2 := by
  filter_upwards [eventually_ge_atTop 1, eventually_avoids_grid_point (wordEndpoints w).1,
    eventually_avoids_grid_point (wordEndpoints w).2] with q hq hlo hhi
  ext a
  simp only [wordSample, gridInterval, Finset.mem_filter, and_congr_right_iff]
  intro ha
  have ⟨h₁, h₂⟩ := word_prefix_sandwich w hw hq (Finset.mem_range.mp (Finset.mem_filter.mp ha).1).le
  exact ⟨fun h => ⟨lt_of_le_of_ne (h₂ h).1 (hlo a ha).symm, (h₂ h).2⟩,
    fun h => h₁ ⟨h.1, lt_of_le_of_ne h.2 (hhi a ha)⟩⟩

/-- All fixed positive words have their inverse-branch Lebesgue frequency along all q. -/
theorem wordSample_mass_tendsto (w : List ℕ) (hw : ∀ b ∈ w, 0 < b) :
    Tendsto (fun q : ℕ => ((wordSample q w).card : ℝ)/(units q).card)
      atTop (𝓝 ((wordEndpoints w).2-(wordEndpoints w).1)) := by
  obtain ⟨hl, hlr, hr⟩ := wordEndpoints_bounds w hw
  apply (gridIntervalMass_tendsto hl hlr.le hr).congr'
  filter_upwards [wordSample_eventually_eq_gridInterval w hw] with q he
  rw [he]

end Dedekind
