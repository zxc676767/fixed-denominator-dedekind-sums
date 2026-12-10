import Dedekind.PrimePowerFlatteningWalk
import Dedekind.DenseGroup
import Dedekind.SLCardinality
import Dedekind.WeightedBSG

/-! # A quantitative flattening step for the actual short walk modulo seven powers -/

open scoped Pointwise Classical

namespace Dedekind.PrimePowerFlattening

open Nonsplit (SL)
open WeightedBSG (l2 conv)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)

noncomputable section

def law (n s k : ℕ) : SL (7^n) → ℝ := doubles (empirical (shortWalk (7^s) (7^n))) k
def wordLength (L : ℕ) : ℕ := 2688 * 9^(12*L)
def indexBound (s : ℕ) (C : ℝ) : ℝ := 8^16*(((s : ℝ)+1)*C^2)^32

theorem half_totient_at_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p^n ≤ 2*(p^n).totient := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.totient_prime_pow_succ hp,pow_succ]
    have h : p≤2*(p-1) := by have := hp.two_le; omega
    exact (Nat.mul_le_mul_left (p^n) h).trans_eq (by ring)

theorem half_totient (n : ℕ) : 7^n ≤ 2*(7^n).totient :=
  half_totient_at_prime (by decide : Nat.Prime 7) n

private theorem image_coset_card {G H : Type*} [Group G] [Group H]
    (f : G →* H) (A : Finset G) (g : G) :
    ((({g}*A : Finset G).image f).card) = (A.image f).card := by
  simp only [Finset.image_mul,Finset.image_singleton,Finset.card_singleton_mul]

theorem coarse_kernel_of_mass {n s : ℕ} (hs : s≤n) (k : ℕ) (A : Finset (SL (7^n)))
    (g : SL (7^n)) (C : ℝ) (hC : 0<C) (hA : IsApproximateSubgroup C (A : Set (SL (7^n))))
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A : Finset _), law n s k x) :
    ∃ h : ℕ, ∃ hh : h ≤ s, (7:ℝ)^h ≤ indexBound s C ∧
      (DenseGroup.reduction (pow_dvd_pow 7 hh)).ker.carrier ⊆
        DenseGroup.reduction (pow_dvd_pow 7 hs) '' ((A : Set (SL (7^n)))^2688) := by
  classical
  let π := DenseGroup.reduction (pow_dvd_pow 7 hs)
  let B := A.image π
  have hAinv : A⁻¹=A := Finset.coe_injective (by simpa using hA.inv_eq_self)
  have hSym : B⁻¹ = B := by
    dsimp [B]; rw [← Finset.image_inv,hAinv]
  have hB : B.Nonempty := ⟨π 1,Finset.mem_image_of_mem _ hA.one_mem⟩
  have htau : (7^s).divisors.card = s+1 := by simp [Nat.divisors_prime_pow (by decide : Nat.Prime 7)]
  have ht := CoarseWalk.short_walk_projection_bound (pow_dvd_pow 7 hs) k ({g}*A)
  rw [image_coset_card, htau] at ht
  have hproj : C⁻¹^2 ≤ (B.card : ℝ)*(((s:ℝ)+1)/(7:ℝ)^(s*3)) := by
    have hh := (pow_le_pow_left₀ (inv_nonneg.mpr hC.le) hmass 2).trans ht
    norm_num only [law,B,π,Nat.cast_succ,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,pow_mul] at hh ⊢
    exact hh
  have hcap : ((Fintype.card (SL (7^s))) : ℝ) ≤ (B.card : ℝ)*(((s:ℝ)+1)*C^2) := by
    have hc := SLCardinality.sl_card_upper (7^s) (by positivity)
    rw [Nat.card_eq_fintype_card] at hc
    have hc' : (Fintype.card (SL (7^s)):ℝ) ≤ (7:ℝ)^(s*3) := by
      rw [pow_mul]; exact_mod_cast hc
    field_simp [hC.ne'] at hproj
    exact hc'.trans (by nlinarith only [hproj])
  obtain ⟨d,hd,hindex,hcover⟩ := DenseGroup.dense_symmetric_kernel B hB hSym
  obtain ⟨h,hh,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hd
  have hfactor : ((7^s).primeFactors.card) ≤ 1 := by
    cases s with
    | zero => simp
    | succ s => simp [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) (by decide : Nat.Prime 7)]
  have hindex' : (7^h : ℝ)*(B.card : ℝ)^32 ≤ (Fintype.card (SL (7^s)):ℝ)^32*8^16 := by
    have hf' : (8^(7^s).primeFactors.card)^16 ≤ (8:ℕ)^16 :=
      Nat.pow_le_pow_left (by simpa using Nat.pow_le_pow_right (by decide : 0<8) hfactor) 16
    exact_mod_cast hindex.trans (Nat.mul_le_mul_left _ hf')
  refine ⟨h,hh,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (pow_pos (Nat.cast_pos.mpr hB.card_pos : 0 < (B.card : ℝ)) 32)).mp
    dsimp [indexBound]
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 32) (show (0:ℝ) ≤ 8^16 by positivity)
    rw [mul_pow] at H
    nlinarith only [hindex',H]
  · simpa only [B,Finset.coe_image,Set.image_pow] using hcover

/-- A verified coarse congruence kernel forces a cardinality obstruction at full
prime-power depth, uniformly for every measure whose norm is being tested. -/
theorem norm_bound_of_cover {p n s L h : ℕ} [NeZero p] (hp : p.Prime) (hs : s≤n)
    (h8 : 8≤s) (hL : 0<L) (hf : n/L≤s) (hh : h≤s) {X C : ℝ} (hC : 0<C)
    (hi : (p:ℝ)^h≤X) (hIndex : X≤(p:ℝ)^(s/4))
    (A : Finset (SL (p^n))) (hA : IsApproximateSubgroup C (A : Set (SL (p^n))))
    (μ : SL (p^n)→ℝ) (hnpos : 0<l2 μ) (hSize : (A.card:ℝ)≤C/(l2 μ)^2)
    (hcoarse : (DenseGroup.reduction (pow_dvd_pow p hh)).ker.carrier ⊆
      DenseGroup.reduction (pow_dvd_pow p hs) '' ((A : Set (SL (p^n)))^2688)) :
    (p:ℝ)^(3*n)*(l2 μ)^2 ≤ 2*C^(wordLength L)*X^3 := by
  classical
  have hsmall := (pow_le_pow_iff_right₀ (by exact_mod_cast hp.one_lt : (1:ℝ)<p)).mp (hi.trans hIndex)
  let P := (A : Set (SL (p^n)))^2688
  have hP : P⁻¹=P := by dsimp [P]; rw [← inv_pow,hA.inv_eq_self]
  have hcover := lift_single (p:=p) (n:=n) (s:=s) (h:=h) (L:=L) hp hs hh hL
    (Or.inr ⟨h8,hsmall,hf⟩) P hP hcoarse
  let π := DenseGroup.reduction (pow_dvd_pow p (hh.trans hs))
  have hContain : (π.ker : Set _).toFinset ⊆ A^(wordLength L) := by
    intro x hx
    have hg : x ∈ π.ker := by simpa using hx
    have H := hcover hg
    change x ∈ ((A^(wordLength L) : Finset _) : Set _)
    simpa only [Finset.coe_pow,wordLength,pow_mul,P] using H
  have hKcard : Nat.card π.ker ≤ (A^(wordLength L)).card := by
    simpa using Finset.card_le_card hContain
  have hNat := SLCardinality.reduction_kernel_lower (M:=p^n) (k:=p^h) (pow_pos hp.pos _)
    (pow_dvd_pow p (hh.trans hs))
  have hn : (p^n)^3 ≤ 2*((p^h)^3*(A^(wordLength L)).card) := by
    have hlow := Nat.mul_le_mul_left ((p^n)^2) (half_totient_at_prime hp n)
    have hh' := hNat.trans (Nat.mul_le_mul_left ((p^h)^3) hKcard)
    calc
      _ = (p^n)^2 * p^n := by ring
      _ ≤ _ := hlow
      _ = 2*((p^n)^2*(p^n).totient) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hh'
  have hreal : (p:ℝ)^(3*n) ≤ 2*((p:ℝ)^h)^3*(A^(wordLength L)).card := by
    rw [Nat.mul_comm 3 n,pow_mul]
    exact_mod_cast (by nlinarith only [hn] :
      (p^n)^3 ≤ 2*(p^h)^3*(A^(wordLength L)).card)
  rw [le_div_iff₀ (sq_pos_of_pos hnpos)] at hSize
  have hpown : 0 < wordLength L := by dsimp [wordLength]; positivity
  have he : C^(wordLength L-1)*C = C^(wordLength L) := by
    rw [← pow_succ, Nat.sub_add_cancel hpown]
  have hPow := hA.card_pow_le (n:=wordLength L)
  have hAC : ((A^(wordLength L)).card : ℝ)*(l2 μ)^2 ≤ C^(wordLength L) := by
    calc
      _ ≤ (C^(wordLength L-1)*A.card)*(l2 μ)^2 := mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
      _ = C^(wordLength L-1)*(A.card*(l2 μ)^2) := by ring
      _ ≤ C^(wordLength L-1)*C := mul_le_mul_of_nonneg_left hSize (by positivity)
      _ = _ := he
  have hidx : ((p:ℝ)^h)^3 ≤ X^3 := pow_le_pow_left₀ (by positivity) hi 3
  nlinarith only [mul_le_mul_of_nonneg_right hreal (sq_nonneg (l2 μ)),
    mul_le_mul_of_nonneg_left hAC (show 0≤2*((p:ℝ)^h)^3 by positivity),
    mul_le_mul_of_nonneg_right hidx (pow_nonneg hC.le (wordLength L))]

/-- If the doubling from `k` to `k+1` fails to flatten, the original
counting norm has an explicit upper bound imposed by the lifted kernel. -/
theorem norm_bound_of_obstruction {n s L : ℕ} (hs : s≤n) (h8 : 8≤s) (hL : 0<L)
    (hf : n/L ≤ s) (k : ℕ) {C : ℝ} (hC : 0<C)
    (hIndex : indexBound s C ≤ (7:ℝ)^(s/4))
    (A : Finset (SL (7^n))) (g : SL (7^n)) (hA : IsApproximateSubgroup C (A : Set (SL (7^n))))
    (hSize : (A.card : ℝ) ≤ C/(l2 (law n s k))^2)
    (hmass : C⁻¹ ≤ ∑ x ∈ ({g}*A : Finset _), law n s k x) :
    (7:ℝ)^(3*n)*(l2 (law n s k))^2 ≤ 2*C^(wordLength L)*(indexBound s C)^3 := by
  classical
  obtain ⟨h,hh,hi,hcoarse⟩ := coarse_kernel_of_mass hs k A g C hC hA hmass
  have hp := ProjectedWalk.doubles_probability (f:=empirical (shortWalk (7^s) (7^n)))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) k
  exact norm_bound_of_cover (by decide : Nat.Prime 7) hs h8 hL hf hh hC hi hIndex A hA
    (law n s k) (WeightedBSG.l2_pos_of_sum_one _ hp.2) hSize hcoarse

/-- A failed doubling supplies a weighted BSG obstruction for this actual short
walk. A cardinality inequality for each such obstruction forces norm decay. -/
theorem doubling_of_norm_obstruction {M H : ℕ} [NeZero M] [NeZero H]
    (k : ℕ) {q δ β : ℝ} (hq : 0<q) (hscale : 2≤q^δ)
    (bound : ∀ (A : Finset (SL M)) (g : SL M),
      let μ := doubles (empirical (shortWalk H M)) k
      let C := q^(12480*δ)
      IsApproximateSubgroup C (A:Set (SL M)) → (A.card:ℝ)≤C/(l2 μ)^2 →
      C⁻¹≤∑ x ∈ ({g}*A:Finset _),μ x → q^3*(l2 μ)^2≤q^(3-2*β))
    (hhigh : q^(-β) < l2 (doubles (empirical (shortWalk H M)) k)) :
    l2 (doubles (empirical (shortWalk H M)) (k+1)) ≤
      q^(-δ)*l2 (doubles (empirical (shortWalk H M)) k) := by
  let μ := doubles (empirical (shortWalk H M)) k
  have hK := Real.rpow_pos_of_pos hq δ
  by_contra! hfail
  have hflat : l2 μ ≤ q^δ*l2 (conv μ μ) := by
    rw [Real.rpow_neg hq.le,←div_eq_inv_mul,div_lt_iff₀ hK] at hfail
    simpa only [μ,ProjectedWalk.doubles,mul_comm] using hfail.le
  have hp := ProjectedWalk.doubles_probability (f:=empirical (shortWalk H M))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) k
  obtain ⟨A,g,hA,hsize,hmass,_⟩ := WeightedBSG.weighted_bsg_at_scale μ hp.1 hp.2
    (doubles_symmetric short_walk_symmetric k) q δ hq hscale hflat
  have hn := bound A g hA hsize hmass
  have hex : q^(3-2*β) = q^3*(q^(-β))^2 := by
    rw [show (3-2*β:ℝ) = (3:ℝ)+(-β)*(2:ℕ) by ring,Real.rpow_add hq,
      Real.rpow_mul_natCast hq.le,show (q^(3:ℝ))=q^3 by norm_num]
  rw [hex] at hn
  exact (not_lt_of_ge hn) (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hhigh (Real.rpow_nonneg hq.le _) (by decide : 2≠0)) (pow_pos hq 3))

/-- The scale tests involve only integers and real powers. No assertion
about group growth, projected measures, or lifted words is a hypothesis. -/
theorem finite_step {n s L : ℕ} (hs : s≤n) (h8 : 8≤s) (hL : 0<L) (hf : n/L≤s)
    (δ β : ℝ) (k : ℕ) :
    let q := (7:ℝ)^n
    let C := q^(12480*δ)
    2≤q^δ → indexBound s C ≤ (7:ℝ)^(s/4) →
      2*C^(wordLength L)*(indexBound s C)^3 ≤ q^(3-2*β) →
      q^(-β) < l2 (law n s k) →
      l2 (law n s (k+1)) ≤ q^(-δ)*l2 (law n s k) := by
  intro q C hscale hidx hloss hhigh
  have hq : 0<q := by dsimp [q]; positivity
  apply doubling_of_norm_obstruction k hq hscale _ hhigh
  intro A g _ _ hA hsize hmass
  have hn := norm_bound_of_obstruction hs h8 hL hf k (Real.rpow_pos_of_pos hq _) hidx A g hA hsize hmass
  rw [Nat.mul_comm 3 n,pow_mul] at hn
  exact hn.trans hloss

end
end Dedekind.PrimePowerFlattening
