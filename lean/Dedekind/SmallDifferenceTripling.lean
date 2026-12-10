import Dedekind.SmallDifferenceEnergy

/-! # A symmetric set of small tripling from a small difference set -/

open Finset
open scoped Classical Pointwise BigOperators

namespace Dedekind.WeightedBSG

variable {G : Type*} [Group G] [Fintype G]

private noncomputable def codeBox (U : Finset G) : Finset ((G × G) × (G × G)) :=
  (U⁻¹ ×ˢ (U*U⁻¹)) ×ˢ ((U*U⁻¹) ×ˢ U)

private def codeValue (z : (G × G) × (G × G)) : G := z.1.1*z.1.2*z.2.1*z.2.2

omit [Fintype G] in
private theorem triple_representation_bound (U : Finset G) (s₁ s₂ s₃ : G) :
    (rightStarts U s₁).card * ((rightStarts U s₂).card*(rightStarts U s₃).card) ≤
    ((codeBox U).filter fun z => codeValue z = s₁*s₂*s₃).card := by
  let enc (x : G × (G × G)) : (G × G) × (G × G) :=
    ((x.1⁻¹, (x.1*s₁)*x.2.1⁻¹), ((x.2.1*s₂)*x.2.2⁻¹, x.2.2*s₃))
  rw [← Finset.card_product, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn enc
  · rintro ⟨u,v,z⟩ h
    obtain ⟨hu, hrest⟩ := Finset.mem_product.mp h
    obtain ⟨hv, hz⟩ := Finset.mem_product.mp hrest
    obtain ⟨huU, huS⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvU, hvS⟩ := Finset.mem_filter.mp hv
    obtain ⟨hzU, hzS⟩ := Finset.mem_filter.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨by simpa [enc] using huU,
      Finset.mul_mem_mul huS (by simpa using hvU)⟩, Finset.mem_product.mpr
      ⟨Finset.mul_mem_mul hvS (by simpa using hzU), hzS⟩⟩, ?_⟩
    dsimp [enc, codeValue]
    group
  · rintro ⟨u,v,z⟩ _ ⟨u',v',z'⟩ _ he
    have hu : u⁻¹=u'⁻¹ := congrArg (fun y => y.1.1) he
    obtain rfl : u=u' := inv_injective hu
    have hv : (u*s₁)*v⁻¹ = (u*s₁)*v'⁻¹ := congrArg (fun y => y.1.2) he
    obtain rfl : v=v' := inv_injective (mul_left_cancel hv)
    have hz : (v*s₂)*z⁻¹ = (v*s₂)*z'⁻¹ := congrArg (fun y => y.2.1) he
    obtain rfl : z=z' := inv_injective (mul_left_cancel hz)
    rfl

theorem popular_cube_count (U : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    (((popularDifferences U t)^3).card : ℝ)*t^3 ≤
      (U.card : ℝ)^2*((U*U⁻¹).card : ℝ)^2 := by
  let S := popularDifferences U t
  have hpoint (w : G) (hw : w ∈ S^3) : t^3 ≤
      (((codeBox U).filter (fun z => codeValue z = w)).card : ℝ) := by
    rw [pow_succ, pow_two] at hw
    obtain ⟨ab, hab, c, hc, rfl⟩ := Finset.mem_mul.mp hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hab
    have ha' : t ≤ ((rightStarts U a).card : ℝ) := (Finset.mem_filter.mp ha).2
    have hb' : t ≤ ((rightStarts U b).card : ℝ) := (Finset.mem_filter.mp hb).2
    have hc' : t ≤ ((rightStarts U c).card : ℝ) := (Finset.mem_filter.mp hc).2
    have hn := triple_representation_bound U a b c
    calc
      t^3 = t*(t*t) := by ring
      _ ≤ ((rightStarts U a).card : ℝ)*((rightStarts U b).card*(rightStarts U c).card) := by
        gcongr
      _ ≤ _ := by exact_mod_cast hn
  have hsum : ∑ w ∈ S^3, ((codeBox U).filter (fun z => codeValue z=w)).card ≤ (codeBox U).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (codeBox U) (S^3) codeValue]
    exact Finset.card_filter_le ..
  calc
    _ = ∑ _w ∈ S^3, t^3 := by simp [S]
    _ ≤ ∑ w ∈ S^3, (((codeBox U).filter (fun z => codeValue z=w)).card : ℝ) :=
      Finset.sum_le_sum hpoint
    _ ≤ ((codeBox U).card : ℝ) := by exact_mod_cast hsum
    _ = _ := by simp [codeBox, pow_two]; ring

omit [Fintype G] in
private theorem translate_count (U S : Finset G) (g : G) :
    (S.filter fun s => g*s ∈ U).card = (U∩({g}*S)).card := by
  apply Finset.card_bij (fun s _ => g*s)
  · intro s hs
    obtain ⟨hs, hgs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_inter.mpr ⟨hgs, Finset.mul_mem_mul (Finset.mem_singleton_self _) hs⟩
  · intro _ _ _ _ he; exact mul_left_cancel he
  · intro u hin
    obtain ⟨hu, hprod⟩ := Finset.mem_inter.mp hin
    obtain ⟨x, hx, s, hs, he⟩ := Finset.mem_mul.mp hprod
    have hxg : x=g := Finset.mem_singleton.mp hx
    subst x
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, he ▸ hu⟩, he⟩

private theorem popular_translate (U : Finset G) (hU : U.Nonempty) (K : ℝ) :
    let S := popularDifferences U ((U.card : ℝ)/(2*K))
    ∃ g ∈ U, (S.card : ℝ)/(2*K) ≤ (U∩({g}*S)).card := by
  let n : ℝ := U.card
  let t := n/(2*K)
  let S := popularDifferences U t
  let c (u : G) : ℕ := (S.filter fun s => u*s ∈ U).card
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image U c hU
  refine ⟨g, hg, ?_⟩
  have he : ∑ u ∈ U, c u = ∑ s ∈ S, (rightStarts U s).card := by
    simp only [c, rightStarts, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hs : (S.card : ℝ)*t ≤ ∑ s ∈ S, ((rightStarts U s).card : ℝ) := calc
    _ = ∑ _s ∈ S, t := by simp
    _ ≤ _ := Finset.sum_le_sum fun s hh => (Finset.mem_filter.mp hh).2
  have hi : (∑ u ∈ U, c u) ≤ U.card*c g := calc
    _ ≤ ∑ _u ∈ U, c g := Finset.sum_le_sum hmax
    _ = _ := by simp
  rw [← Nat.cast_sum, ← he] at hs
  have hhi : ((∑ u ∈ U, c u : ℕ) : ℝ) ≤ n*(c g : ℝ) := by dsimp [n]; exact_mod_cast hi
  have hpos : 0 < n := Nat.cast_pos.mpr hU.card_pos
  have hc : (S.card : ℝ)/(2*K) ≤ (c g : ℝ) := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    have h := hs.trans hhi
    dsimp [t] at h
    calc
      _ = (S.card : ℝ)*(n/(2*K)) := by ring
      _ ≤ n*(c g : ℝ) := h
      _ = _ := mul_comm _ _
  change (S.card : ℝ)/(2*K) ≤ (U∩({g}*S)).card
  rw [← translate_count]
  exact hc

/-- A symmetric popular right-difference set, with explicit size, tripling,
and a left translate containing a positive fraction of U. -/
theorem smallDifference_tripling (U : Finset G) (hU : U.Nonempty) (K : ℝ) (hK : 0<K)
    (hD : ((U*U⁻¹).card : ℝ) ≤ K*U.card) :
    ∃ (S : Finset G) (g : G), 1 ∈ S ∧ S⁻¹=S ∧ g ∈ U ∧
      (U.card : ℝ)/(2*K) ≤ S.card ∧ ((S^3).card : ℝ) ≤ 8*K^5*U.card ∧
      (S.card : ℝ)/(2*K) ≤ (U∩({g}*S)).card := by
  let n : ℝ := U.card
  let t := n/(2*K)
  let S := popularDifferences U t
  have hn : 0<n := Nat.cast_pos.mpr hU.card_pos
  have ht : 0<t := div_pos hn (by positivity)
  have hsize : t ≤ (S.card : ℝ) := popular_size U hU hK hD
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (ht.trans_le hsize))
  have hone : (1 : G) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hrep : t ≤ ((rightStarts U s).card : ℝ) := (Finset.mem_filter.mp hs).2
    have hle : ((rightStarts U s).card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_filter_le U _
    have hOne : rightStarts U (1 : G)=U := by ext u; simp [rightStarts]
    rw [hOne]
    exact hrep.trans hle
  have hsym : S⁻¹=S := by
    ext z
    simp [S, popularDifferences, rightStarts_inv]
  have hcube : ((S^3).card : ℝ) ≤ 8*K^5*n := by
    have h := popular_cube_count U ht.le
    have hD' : (U.card : ℝ)^2*((U*U⁻¹).card : ℝ)^2 ≤ n^2*(K*n)^2 := by
      gcongr
    calc
      _ ≤ (n^2*(K*n)^2)/t^3 := (le_div_iff₀ (pow_pos ht _)).mpr (h.trans hD')
      _ = _ := by dsimp [t]; field_simp [hn.ne', hK.ne']; ring
  obtain ⟨g, hg, hcos⟩ := popular_translate U hU K
  exact ⟨S, g, hone, hsym, hg, hsize, hcube, hcos⟩

end Dedekind.WeightedBSG
