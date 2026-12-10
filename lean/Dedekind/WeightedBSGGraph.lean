import Dedekind.WeightedBSGBridge

/-! # A dense restricted-product graph has many alternating paths -/

open scoped Classical Pointwise

namespace Dedekind.WeightedBSG

private theorem double_count {X Y : Type*} (A : Finset X) (B : Finset Y) (E : X → Y → Prop) :
    ∑ x ∈ A, (B.filter (E x)).card = ∑ y ∈ B, (A.filter fun x => E x y).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

private theorem row_count {X Y : Type*} (A : Finset X) (B : Finset Y) (E : X → Y → Prop) :
    ∑ x ∈ A, (B.filter (E x)).card = ((A ×ˢ B).filter (fun t => E t.1 t.2)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

noncomputable def common {X Y : Type*} (B : Finset Y) (E : X → Y → Prop) (x z : X) :
    Finset Y := B.filter fun b => E x b ∧ E z b

theorem mem_common {X Y : Type*} {B : Finset Y} {E : X → Y → Prop} {x z : X} {b : Y} :
    b ∈ common B E x z ↔ b ∈ B ∧ E x b ∧ E z b := by simp [common]

noncomputable def graphEdges {X : Type*} (A : Finset X) (E : X → X → Prop) : Finset (X × X) :=
  (A ×ˢ A).filter fun w => E w.1 w.2

/- The same vertex set on both sides is sufficient for the weighted reduction. -/
theorem dense_graph_neighborhood {X : Type*} (A : Finset X) (hA : A.Nonempty)
    (E : X → X → Prop) (ρ : ℝ) (hρ : 0 < ρ)
    (hEdges : ρ*(A.card : ℝ)^2 ≤ (graphEdges A E).card) :
    ∃ V ⊆ A, ρ*A.card ≤ 4*(V.card : ℝ) ∧
      ∀ x ∈ V, ∀ y ∈ V, ρ*A.card ≤ 4*((A.filter fun z =>
        ρ^2*A.card/64 ≤ ((common A E x z).card : ℝ) ∧
        ρ^2*A.card/64 ≤ ((common A E y z).card : ℝ)).card : ℝ) := by
  classical
  let n : ℝ := A.card
  let t := ρ^2*n/64
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hA.card_pos
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let R (b : X) := A.filter fun x => E x b
  let r (b : X) : ℝ := (R b).card
  have hr (b) : 0 ≤ r b := by dsimp [r]; positivity
  have edges : ρ*n^2 ≤ ∑ b ∈ A, r b := by
    have heq := (double_count A A E).symm.trans (row_count A A E)
    have hc : (∑ b ∈ A, r b) = (((A ×ˢ A).filter (fun v => E v.1 v.2)).card : ℝ) := by
      dsimp [r,R]; exact_mod_cast heq
    simpa only [hc] using hEdges
  have cs : (∑ b ∈ A, r b)^2 ≤ n * ∑ b ∈ A, (r b)^2 := by
    simpa [n] using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) A (fun _ => 1) r
  have rsquares : ρ^2*n^3 ≤ ∑ b ∈ A, (r b)^2 := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith only [cs, pow_le_pow_left₀ (show 0 ≤ ρ*n^2 by positivity) edges 2]
  let bad (x z) := ((common A E x z).card : ℝ) < t
  let B := (A ×ˢ A).filter fun w => bad w.1 w.2
  let bRows (b : X) := B.filter fun w => E w.1 b ∧ E w.2 b
  let badCount (b : X) : ℝ := (bRows b).card
  have hcount : ∑ b ∈ A, badCount b = ∑ w ∈ B, ((common A E w.1 w.2).card : ℝ) := by
    simp only [badCount,bRows,common,Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum]
    rw [Finset.sum_comm]
  have badges : ∑ b ∈ A, badCount b ≤ t*n^2 := by
    rw [hcount]
    calc
      _ ≤ ∑ _w ∈ B, t := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.le
      _ = t * B.card := by simp [mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ht
        dsimp [n]
        exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_product A A) :
          B.card ≤ A.card * A.card) |>.trans_eq (pow_two _).symm
  have score : ∑ _b ∈ A, ρ^2*n^2/2 ≤ ∑ b ∈ A, ((r b)^2-16*badCount b) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, ← show (A.card : ℝ) = n from rfl]
    dsimp [t] at badges
    change n * _ ≤ _
    nlinarith only [rsquares, badges, mul_nonneg (sq_nonneg ρ) (pow_nonneg hn.le 3)]
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le hA score
  let R₀ := R b
  let m : ℝ := R₀.card
  have hbc : 0 ≤ badCount b := by dsimp [badCount]; positivity
  change ρ^2*n^2/2 ≤ m^2-16*badCount b at hb
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hm : 0 < m := by
    by_contra! h
    have hz := le_antisymm h hm0
    rw [hz] at hb
    nlinarith only [hb, hbc, mul_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hn)]
  have hml : ρ*n ≤ 2*m := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hb, hbc, sq_nonneg m]
  have hbR : 16*badCount b ≤ m^2 := by
    linarith [show 0 ≤ ρ^2*n^2/2 by positivity]
  let misses (x) := R₀.filter (fun z => bad x z)
  have hbadR : (R₀ ×ˢ R₀).filter (fun w => bad w.1 w.2) = bRows b := by
    ext w
    simp [R₀,R,bRows,B,and_assoc,and_left_comm,and_comm]
  have sumMiss : ∑ x ∈ R₀, ((misses x).card : ℝ) = badCount b := by
    dsimp [misses,badCount]
    exact_mod_cast (row_count R₀ R₀ bad).trans (congrArg Finset.card hbadR)
  let V := R₀.filter fun x => 4*((misses x).card : ℝ) ≤ m
  have Vsub : V ⊆ R₀ := Finset.filter_subset _ _
  have Rsub : R₀ ⊆ A := Finset.filter_subset _ _
  have hbdSize : ((R₀ \ V).card : ℝ)*m ≤ 4*badCount b := by
    rw [← sumMiss, Finset.mul_sum]
    calc
      _ = ∑ _x ∈ R₀ \ V, m := by simp
      _ ≤ ∑ x ∈ R₀ \ V, 4*((misses x).card : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hxR,hxV⟩ := Finset.mem_sdiff.mp hx
        have hv : ¬(4*((misses x).card : ℝ) ≤ m) := fun h => hxV (Finset.mem_filter.mpr ⟨hxR,h⟩)
        exact (lt_of_not_ge hv).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => by positivity)
  have hsplit : ((R₀ \ V).card : ℝ) + V.card = m := by
    dsimp [m]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card Vsub
  have vLarge : m ≤ 2*V.card := by
    apply (mul_le_mul_iff_left₀ hm).mp
    nlinarith only [hbdSize,hbR,mul_nonneg hm.le hm.le,congrArg (fun a : ℝ => a*m) hsplit]
  refine ⟨V,Vsub.trans Rsub, by change ρ*n ≤ _; linarith, ?_⟩
  intro x hx y hy
  have hxsmall := (Finset.mem_filter.mp hx).2
  have hysmall := (Finset.mem_filter.mp hy).2
  let W := R₀ \ (misses x ∪ misses y)
  have hW : W ⊆ A.filter (fun z => t ≤ ((common A E x z).card : ℝ) ∧
      t ≤ ((common A E y z).card : ℝ)) := by
    intro z hz
    obtain ⟨hzR,hzM⟩ := Finset.mem_sdiff.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Rsub hzR, ?_, ?_⟩
    · exact le_of_not_gt fun h => hzM (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzR,h⟩))
    · exact le_of_not_gt fun h => hzM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzR,h⟩))
  have hcover : R₀ ⊆ W ∪ (misses x ∪ misses y) := by
    intro z hz
    by_cases h : z ∈ misses x ∪ misses y
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩)
  have hbound := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcut : m ≤ (W.card : ℝ) + (misses x).card + (misses y).card := by
    dsimp [m]
    exact_mod_cast (by have h := Finset.card_union_le (misses x) (misses y); omega :
      R₀.card ≤ W.card + (misses x).card + (misses y).card)
  change ρ*n ≤ 4*((A.filter _).card : ℝ)
  have hcard : (W.card : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hW)
  linarith

end Dedekind.WeightedBSG
