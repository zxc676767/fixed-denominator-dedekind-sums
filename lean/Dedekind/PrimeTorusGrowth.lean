import Dedekind.PrimeTorusInvolved

/-! # The finite growth dichotomy for regular tori in a prime field

The argument counting maximal tori follows the growth method of H. A. Helfgott,
*Growth and generation in SL₂(ℤ/pℤ)* (Annals of Mathematics, 2008). The finite
statement below records the loss from the two scalar matrices and the word
length needed by the input trace bound. -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.PrimeTorus

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- At a one-generator boundary an actual regular element in the next two
levels has at most two square-set representatives in its centralizer. -/
theorem boundary_small {A : Finset (Group₂ K)} {j D : ℕ} (h₁ : 1∈A) (hi : A⁻¹=A) (hj : 2≤j)
    {g y : Group₂ K} (hg : g∈A) (hy : y∈A^j) (hr : Regular y)
    (hout : torus (conjOf y g)∉involved A j)
    (hcap : ∀ z∈A^(j+2),Regular z → (A.image (conjOf z)).card≤D) : A.card≤2*D := by
  let z := conjOf y g
  have hz : z∈A^(j+2) := conjugate_mem_power hi hg hy
  have hzr : Regular z := regular_conjugate hr g
  have hT : ((A^2)∩elems (torus z)).card≤2 := by
    apply (card_le_card (t:={1,negIdentity K}) ?_).trans card_le_two
    intro w hw
    obtain ⟨hwA,hwT⟩ := mem_inter.mp hw
    have hwr : ¬Regular w := by
      intro h
      exact hout (mem_involved.mpr ⟨w,pow_subset_pow_right h₁ hj hwA,h,(torus_eq_of_mem hzr h (mem_elems.mp hwT)).symm⟩)
    simpa using scalar_of_not_regular hzr (mem_elems.mp hwT) hwr
  exact (intersection_bound hi z (hcap z hz hzr)).trans ((Nat.mul_le_mul_left D hT).trans_eq (Nat.mul_comm ..))

/-- A generating symmetric set either is small compared with its largest
regular conjugacy image or its square is large on the scale of the whole
family of maximal tori. -/
theorem growth_dichotomy {p : ℕ} [Fact p.Prime] (hp : 5≤p) {A : Finset (Group₂ (ZMod p))} {j D : ℕ}
    (h₁ : 1∈A) (hi : A⁻¹=A) (hj : 2≤j) (hgen : Subgroup.closure (A:Set (Group₂ (ZMod p)))=⊤)
    {x : Group₂ (ZMod p)} (hx : x∈A^j) (hr : Regular x)
    (hcap : ∀ z∈A^(j+2),Regular z → (A.image (conjOf z)).card≤D) :
    A.card≤4*D ∨ p^2*A.card≤10*D*(A^2).card := by
  by_cases hsmall : A.card≤4*D
  · exact Or.inl hsmall
  rcases all_or_boundary hi hgen hx hr with hall|⟨g,hg,y,hy,hyr,ho⟩
  · right
    let t := (conjugateTori x).card
    have hT : p^2≤5*t := prime_tori_lower hp hr
    have h := involved_total hi hall (fun y hy => hcap y (pow_subset_pow_right h₁ (by omega : j≤j+2) hy))
    change t*A.card≤D*((A^2).card+2*t) at h
    have hlarge : 4*D≤A.card := by omega
    have htotal : t*A.card≤2*D*(A^2).card := by nlinarith only [h,Nat.mul_le_mul_left t hlarge]
    nlinarith only [Nat.mul_le_mul_right A.card hT,Nat.mul_le_mul_left 5 htotal]
  · have hs := boundary_small h₁ hi hj hg hy hyr ho hcap
    exact False.elim (hsmall (by omega))

/-- A cubic escape bound on the actual trace slices gives a closed,
denominator-free integer alternative. Its input is directly supplied by
a transverse three-factor trace count. -/
theorem growth_of_cubic_trace {p : ℕ} [Fact p.Prime] (hp : 5≤p) {A : Finset (Group₂ (ZMod p))} {j B : ℕ}
    (h₁ : 1∈A) (hi : A⁻¹=A) (hj : 2≤j) (hgen : Subgroup.closure (A:Set (Group₂ (ZMod p)))=⊤)
    {x : Group₂ (ZMod p)} (hx : x∈A^j) (hr : Regular x)
    (htrace : ∀ z∈A^(j+2),Regular z →
      (((A^(j+4)).filter (fun w => Regular w ∧ w.val.trace=z.val.trace)).card)^3≤B) :
    A.card^3≤64*B ∨ p^6*A.card^3≤1000*B*(A^2).card^3 := by
  let f (z : Group₂ (ZMod p)) := (A.image (conjOf z)).card
  let S := ((A^(j+2)).filter Regular).image f
  have hS : S.Nonempty := ⟨f x,mem_image_of_mem _ (mem_filter.mpr ⟨pow_subset_pow_right h₁ (by omega : j≤j+2) hx,hr⟩)⟩
  let D := S.max' hS
  have hcap (z : Group₂ (ZMod p)) (hz : z∈A^(j+2)) (rz : Regular z) : f z≤D :=
    le_max' _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hz,rz⟩))
  obtain ⟨z,hz,hzD⟩ := mem_image.mp (max'_mem S hS)
  obtain ⟨hz,rz⟩ := mem_filter.mp hz
  have hD : D^3≤B := by
    have hc : f z≤((A^(j+4)).filter (fun w => Regular w ∧ w.val.trace=z.val.trace)).card := by
      apply card_le_card
      intro w hw
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨conjugate_mem_power hi hg hz,regular_conjugate rz g,trace_conjugate g z⟩
    rw [←show f z=D from hzD]
    exact (Nat.pow_le_pow_left hc 3).trans (htrace z hz rz)
  rcases growth_dichotomy hp h₁ hi hj hgen hx hr hcap with ha|ha
  · left
    calc
      _ ≤ (4*D)^3 := Nat.pow_le_pow_left ha 3
      _ = 64*D^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  · right
    calc
      _ = (p^2*A.card)^3 := by ring
      _ ≤ (10*D*(A^2).card)^3 := Nat.pow_le_pow_left ha 3
      _ = 1000*D^3*(A^2).card^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)

end
end Dedekind.PrimeTorus
