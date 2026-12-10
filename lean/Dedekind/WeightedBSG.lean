import Dedekind.WeightedBSGPaths
import Dedekind.SmallDifferenceTripling

/-! # Explicit polynomial bounds in the finite noncommutative weighted BSG lemma -/

open scoped Classical Pointwise

namespace Dedekind.WeightedBSG

variable {G : Type*} [Group G] [Fintype G]

private theorem polynomial_bounds (K : ℝ) (hK : 1 ≤ K) :
    let L : ℝ := 2^32*K^12
    let D : ℝ := 2^26*L^10
    let T : ℝ := 16*D^6
    T^3 ≤ (2*K)^6240 ∧ 512*D^5*K^2 ≤ (2*K)^6240 ∧
      32768*K^4*L*D^2 ≤ (2*K)^6240 := by
  intro L D T
  let b := 2*K
  have hKp : 0 < K := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hb2 : 2 ≤ b := by dsimp [b]; linarith
  have hKb : K ≤ b := by dsimp [b]; linarith
  have hb : 1 ≤ b := by linarith
  have hbp : 0 < b := by linarith
  have hLle : L ≤ b^32 := by
    dsimp [L,b]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (show 12 ≤ 32 by decide)) (by positivity)
  have hDb : D ≤ b^346 := calc
    _ ≤ b^26*(b^32)^10 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hb2 _) (pow_le_pow_left₀ hL.le hLle _) (by positivity) (by positivity)
    _ = b^346 := by rw [← pow_mul,← pow_add]
  have hTb : T ≤ b^2080 := calc
    _ = 2^4*D^6 := by dsimp [T]; norm_num
    _ ≤ b^4*(b^346)^6 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hb2 _) (pow_le_pow_left₀ hD.le hDb _) (by positivity) (by positivity)
    _ = b^2080 := by rw [← pow_mul,← pow_add]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ (b^2080)^3 := pow_le_pow_left₀ hT.le hTb _
      _ = b^6240 := by rw [← pow_mul]
  · calc
      _ = 2^9*D^5*K^2 := by norm_num
      _ ≤ b^9*(b^346)^5*b^2 := by gcongr
      _ = b^1741 := by rw [← pow_mul,← pow_add,← pow_add]
      _ ≤ b^6240 := pow_le_pow_right₀ hb (by decide)
  · calc
      _ = 2^15*K^4*L*D^2 := by norm_num
      _ ≤ b^15*b^4*b^32*(b^346)^2 := by gcongr
      _ = b^743 := by rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      _ ≤ b^6240 := pow_le_pow_right₀ hb (by decide)

/-- The last counting input is stated at its exact quantitative strength.
The left coset in the conclusion is the one used for projection estimates. -/
theorem weighted_bsg_of_extraction
    (extract : ∀ (U : Finset G), U.Nonempty → ∀ (D : ℝ), 0 < D →
      ((U*U⁻¹).card : ℝ) ≤ D*U.card → ∃ (S : Finset G) (g : G),
        1 ∈ S ∧ S⁻¹ = S ∧ g ∈ U ∧ (U.card : ℝ)/(2*D) ≤ S.card ∧
        ((S^3).card : ℝ) ≤ 8*D^5*U.card ∧
        (S.card : ℝ)/(2*D) ≤ (U ∩ ({g}*S)).card)
    (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hprob : ∑ x, μ x = 1)
    (hsymm : ∀ x, μ x⁻¹ = μ x) (K : ℝ) (hK : 1 ≤ K)
    (hflat : l2 μ ≤ K*l2 (conv μ μ)) :
    ∃ (H : Finset G) (g : G), IsApproximateSubgroup ((2*K)^6240) (H : Set G) ∧
      H.card*(l2 μ)^2 ≤ (2*K)^6240 ∧
      1 ≤ (2*K)^6240 * ∑ x ∈ ({g}*H : Finset G), μ x := by
  classical
  let L : ℝ := 2^32*K^12
  let D : ℝ := 2^26*L^10
  let T : ℝ := 16*D^6
  have hKp : 0 < K := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨U,hAtom,hLo,hHi,hQuot⟩ := weighted_small_quotients μ hμ hprob hsymm K hK hflat
  change 1 ≤ 128*K^2*L*(U.card*(l2 μ)^2) at hLo
  have hU : U.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hLo
    norm_num at hLo
  obtain ⟨S,g,hOne,hSym,_,hSize,hTrip,hOverlap⟩ := extract U hU D hD hQuot
  have h2D : 0 < 2*D := by positivity
  rw [div_le_iff₀ h2D] at hSize hOverlap
  have hTtrip : ((S^3).card : ℝ) ≤ T*S.card := by
    dsimp [T]
    nlinarith only [hTrip,mul_le_mul_of_nonneg_left hSize (show 0 ≤ 8*D^5 by positivity)]
  have hApp : IsApproximateSubgroup (T^3) ((S^2 : Finset G) : Set G) := by
    simpa using IsApproximateSubgroup.of_small_tripling hOne hSym hTtrip
  obtain ⟨hConst,hUpper,hMass⟩ := polynomial_bounds K hK
  refine ⟨S^2,g,IsApproximateSubgroup.mono hConst hApp,?_,?_⟩
  · have hs : ((S^2).card : ℝ) ≤ (S^3).card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.pow_subset_pow_right hOne (show 2 ≤ 3 by decide)))
    apply le_trans _ hUpper
    change _ ≤ 512*D^5*K^2
    nlinarith only [mul_le_mul_of_nonneg_right (hs.trans hTrip) (sq_nonneg (l2 μ)),
      mul_le_mul_of_nonneg_left hHi (show 0 ≤ 8*D^5 by positivity)]
  · let O := U ∩ ({g}*S)
    have hSubset : S ⊆ S^2 := by simpa using Finset.pow_subset_pow_right hOne (show 1 ≤ 2 by decide)
    have hO : O ⊆ {g}*(S^2) := Finset.inter_subset_right.trans (Finset.mul_subset_mul_left hSubset)
    have hcard : (U.card : ℝ) ≤ 4*D^2*O.card := by
      change (S.card : ℝ) ≤ O.card*(2*D) at hOverlap
      nlinarith only [hSize,mul_le_mul_of_nonneg_right hOverlap h2D.le]
    have hweight : (O.card : ℝ)*(l2 μ/(8*K))^2 ≤ ∑ x ∈ ({g}*(S^2) : Finset G), μ x := by
      calc
        _ = ∑ _x ∈ O, (l2 μ/(8*K))^2 := by simp
        _ ≤ ∑ x ∈ O, μ x := Finset.sum_le_sum fun x hx => (hAtom x (Finset.mem_inter.mp hx).1).le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hO (fun x _ _ => hμ x)
    have hScale : 0 ≤ 32768*K^4*L*D^2 := by positivity
    have hweight' := mul_le_mul_of_nonneg_left hweight hScale
    have heq : 32768*K^4*L*D^2*((O.card : ℝ)*(l2 μ/(8*K))^2) =
        128*K^2*L*(l2 μ)^2 * (4*D^2*O.card) := by field_simp; ring
    rw [heq] at hweight'
    apply le_trans _ (mul_le_mul_of_nonneg_right hMass (Finset.sum_nonneg fun x _ => hμ x))
    change 1 ≤ 32768*K^4*L*D^2*_
    nlinarith only [hLo,hweight',mul_le_mul_of_nonneg_left hcard
      (show 0 ≤ 128*K^2*L*(l2 μ)^2 by positivity)]

private theorem normalized_conclusion (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hprob : ∑ x, μ x = 1) {C D : ℝ} (hD : 0 < D) (hCD : C ≤ D)
    (hex : ∃ (H : Finset G) (g : G), IsApproximateSubgroup C (H : Set G) ∧
      H.card*(l2 μ)^2 ≤ C ∧ 1 ≤ C * ∑ x ∈ ({g}*H : Finset G), μ x) :
    ∃ (H : Finset G) (g : G), IsApproximateSubgroup D (H : Set G) ∧
      (H.card : ℝ) ≤ D/(l2 μ)^2 ∧ D⁻¹ ≤ ∑ x ∈ ({g}*H : Finset G), μ x ∧
      ∀ j : ℕ, ((H^j).card : ℝ) ≤ D^(j-1)*H.card := by
  classical
  obtain ⟨H,g,hH,hSize,hMass⟩ := hex
  have hApp := IsApproximateSubgroup.mono hCD hH
  refine ⟨H,g,hApp,(le_div_iff₀ (sq_pos_of_pos (l2_pos_of_sum_one μ hprob))).mpr (hSize.trans hCD),?_,
    fun _ => hApp.card_pow_le⟩
  rw [← one_div,div_le_iff₀ hD,mul_comm]
  exact hMass.trans (mul_le_mul_of_nonneg_right hCD (Finset.sum_nonneg fun x _ => hμ x))

private theorem absorb_constant (K : ℝ) (hK : 2 ≤ K) : (2*K)^6240 ≤ K^12480 := by
  have hK0 : 0 ≤ K := by linarith
  calc
    _ ≤ (K^2)^6240 := pow_le_pow_left₀ (by positivity)
      (by simpa [pow_two] using mul_le_mul_of_nonneg_right hK hK0) _
    _ = _ := by rw [← pow_mul]

/-- Weighted noncommutative Balog–Szemerédi–Gowers for counting measure
on any finite group, including bounds for every power of the same set. -/
theorem weighted_bsg (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hprob : ∑ x, μ x = 1)
    (hsymm : ∀ x, μ x⁻¹ = μ x) (K : ℝ) (hK : 1 ≤ K)
    (hflat : l2 μ ≤ K*l2 (conv μ μ)) :
    ∃ (H : Finset G) (g : G), IsApproximateSubgroup ((2*K)^6240) (H : Set G) ∧
      (H.card : ℝ) ≤ (2*K)^6240/(l2 μ)^2 ∧
      ((2*K)^6240)⁻¹ ≤ ∑ x ∈ ({g}*H : Finset G), μ x ∧
      ∀ j : ℕ, ((H^j).card : ℝ) ≤ ((2*K)^6240)^(j-1)*H.card := by
  have hKp : 0 < K := by linarith
  exact normalized_conclusion μ hμ hprob (by positivity) le_rfl
    (weighted_bsg_of_extraction smallDifference_tripling μ hμ hprob hsymm K hK hflat)

/-- At a scale `q^δ ≥ 2`, every loss in the approximate group, size and
coset mass bounds is at most `q^(12480*δ)`. -/
theorem weighted_bsg_at_scale (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hprob : ∑ x, μ x = 1)
    (hsymm : ∀ x, μ x⁻¹ = μ x) (q δ : ℝ) (hq : 0 < q) (hscale : 2 ≤ q^δ)
    (hflat : l2 μ ≤ q^δ*l2 (conv μ μ)) :
    ∃ (H : Finset G) (g : G), IsApproximateSubgroup (q^(12480*δ)) (H : Set G) ∧
      (H.card : ℝ) ≤ q^(12480*δ)/(l2 μ)^2 ∧
      (q^(12480*δ))⁻¹ ≤ ∑ x ∈ ({g}*H : Finset G), μ x ∧
      ∀ j : ℕ, ((H^j).card : ℝ) ≤ (q^(12480*δ))^(j-1)*H.card := by
  have hp : q^(12480*δ) = (q^δ)^12480 := by
    rw [mul_comm (12480 : ℝ) δ]
    exact Real.rpow_mul_natCast hq.le δ 12480
  rw [hp]
  exact normalized_conclusion μ hμ hprob (by positivity) (absorb_constant _ hscale)
    (weighted_bsg_of_extraction smallDifference_tripling μ hμ hprob hsymm (q^δ) (by linarith) hflat)

end Dedekind.WeightedBSG
