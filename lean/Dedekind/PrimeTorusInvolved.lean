import Dedekind.PrimeTorusCount

/-! # Growth from centralizers of regular elements in a product set -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.PrimeTorus

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

def involved (A : Finset (Group₂ K)) (j : ℕ) : Finset (Subgroup (Group₂ K)) :=
  ((A^j).filter Regular).image torus

omit [Fintype K] in
theorem mem_involved {A : Finset (Group₂ K)} {j : ℕ} {T : Subgroup (Group₂ K)} :
    T∈involved A j ↔ ∃ y∈A^j,Regular y ∧ torus y=T := by
  simp [involved,and_assoc]

omit [Fintype K] in
theorem conjugate_mem_power {A : Finset (Group₂ K)} (hi : A⁻¹=A) {g y : Group₂ K} {j : ℕ}
    (hg : g∈A) (hy : y∈A^j) : conjOf y g∈A^(j+2) := by
  have hgi : g⁻¹∈A := by rw [←hi]; simpa using hg
  change g*y*g⁻¹∈_
  rw [show j+2=(1+j)+1 by omega,pow_succ,pow_add,pow_one]
  exact mul_mem_mul (mul_mem_mul hg hy) hgi

omit [Fintype K] in
theorem image_in_trace {A : Finset (Group₂ K)} (hi : A⁻¹=A) {j : ℕ} {x : Group₂ K}
    (hx : x∈A^j) (hr : Regular x) :
    A.image (conjOf x)⊆(A^(j+2)).filter (fun y => Regular y ∧ y.val.trace=x.val.trace) := by
  intro y hy
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨conjugate_mem_power hi hg hx,regular_conjugate hr g,trace_conjugate g x⟩

omit [Fintype K] in
theorem conjugate_torus_mem (g x z : Group₂ K) :
    z∈torus (conjOf x g) ↔ g⁻¹*z*g∈torus x := by
  simp only [mem_torus,conjOf]
  constructor
  · intro h
    calc
      (g⁻¹*z*g)*x = g⁻¹*(z*(g*x*g⁻¹))*g := by group
      _ = g⁻¹*((g*x*g⁻¹)*z)*g := by rw [h]
      _ = x*(g⁻¹*z*g) := by group
  · intro h
    calc
      z*(g*x*g⁻¹) = g*((g⁻¹*z*g)*x)*g⁻¹ := by group
      _ = g*(x*(g⁻¹*z*g))*g⁻¹ := by rw [h]
      _ = (g*x*g⁻¹)*z := by group

omit [Fintype K] in
theorem torus_conjugation (g x : Group₂ K) :
    torus (conjOf x g)=(torus x).map (MulAut.conj g).toMonoidHom := by
  ext y
  rw [conjugate_torus_mem]
  constructor
  · intro h
    refine ⟨g⁻¹*y*g,h,?_⟩
    change g*(g⁻¹*y*g)*g⁻¹=y
    group
  · rintro ⟨z,hz,rfl⟩
    change g⁻¹*(g*z*g⁻¹)*g∈torus x
    rwa [show g⁻¹*(g*z*g⁻¹)*g=z by group]

omit [Fintype K] in
theorem conjugate_torus_congr {x y : Group₂ K} (h : torus x=torus y) (g : Group₂ K) :
    torus (conjOf x g)=torus (conjOf y g) := by
  ext z
  rw [conjugate_torus_mem,conjugate_torus_mem,h]

/-- If conjugating by each generator preserves all involved tori, every
conjugate of an involved torus is involved. Otherwise there is an actual
one-generator boundary with a regular word of the stated length. -/
theorem all_or_boundary {A : Finset (Group₂ K)} {j : ℕ} (hi : A⁻¹=A)
    (hgen : Subgroup.closure (A:Set (Group₂ K))=⊤)
    {x : Group₂ K} (hx : x∈A^j) (hr : Regular x) :
    conjugateTori x⊆involved A j ∨ ∃ g∈A,∃ y∈A^j,Regular y ∧ torus (conjOf y g)∉involved A j := by
  by_cases hs : ∀ g∈A,∀ y∈A^j,Regular y → torus (conjOf y g)∈involved A j
  · left
    let P (g : Group₂ K) := ∀ y : Group₂ K, Regular y → torus y∈involved A j →
      torus (conjOf y g)∈involved A j
    have generators {g : Group₂ K} (hg : g∈A) : P g := by
      intro y _ hT
      obtain ⟨z,hz,hreg,hzy⟩ := mem_involved.mp hT
      rw [←conjugate_torus_congr hzy g]
      exact hs g hg z hz hreg
    have hmul {a b : Group₂ K} (ha : P a) (hb : P b) : P (a*b) := by
      intro y hy hT
      have he : conjOf y (a*b)=conjOf (conjOf y b) a := by dsimp [conjOf]; group
      rw [he]
      exact ha _ (regular_conjugate hy b) (hb _ hy hT)
    have hone : P 1 := by intro y _ hT; simpa [conjOf] using hT
    have hall (g : Group₂ K) : P g ∧ P g⁻¹ := by
      have hg : g∈Subgroup.closure (A:Set (Group₂ K)) := by rw [hgen]; trivial
      induction hg using Subgroup.closure_induction with
      | mem a ha =>
        exact ⟨generators ha,generators (by rw [←hi]; simpa using ha)⟩
      | one => simpa using And.intro hone hone
      | mul a b _ _ ha hb => exact ⟨hmul ha.1 hb.1,by simpa using hmul hb.2 ha.2⟩
      | inv a _ ha => exact ⟨ha.2,by simpa using ha.1⟩
    intro T hT
    obtain ⟨g,_,rfl⟩ := mem_image.mp hT
    exact (hall g).1 x hr (mem_involved.mpr ⟨x,hx,hr,rfl⟩)
  · right
    push_neg at hs
    exact hs

/-- A cap on a single conjugacy image gives a lower bound on the *actual*
square-set intersection with the torus of its representative. -/
theorem intersection_bound {A : Finset (Group₂ K)} (hi : A⁻¹=A) (x : Group₂ K) {D : ℕ}
    (hcap : (A.image (conjOf x)).card≤D) :
    A.card≤D*((A^2)∩elems (torus x)).card := by
  have h := conjugation_card A x
  rw [hi,←pow_two] at h
  exact h.trans (Nat.mul_le_mul_right _ hcap)

/-- If every torus in an orbit is involved, the regular points in its
square-set intersections are disjoint. This is the exact finite loss for
the two central elements before imposing any lower-density condition. -/
theorem involved_total {A : Finset (Group₂ K)} {j D : ℕ} {x : Group₂ K} (hi : A⁻¹=A)
    (hall : conjugateTori x⊆involved A j)
    (hcap : ∀ y∈A^j,Regular y → (A.image (conjOf y)).card≤D) :
    (conjugateTori x).card*A.card≤D*((A^2).card+2*(conjugateTori x).card) := by
  let I := conjugateTori x
  let W (T : Subgroup (Group₂ K)) := (A^2)∩elems T
  let U (T : Subgroup (Group₂ K)) := (W T).filter Regular
  have hwit (T : Subgroup (Group₂ K)) (hT : T∈I) := mem_involved.mp (hall hT)
  have hcount (T : Subgroup (Group₂ K)) (hT : T∈I) : A.card≤D*((U T).card+2) := by
    obtain ⟨y,hy,hreg,rfl⟩ := hwit T hT
    have h := intersection_bound hi y (hcap y hy hreg)
    apply h.trans (Nat.mul_le_mul_left _ ?_)
    change (W (torus y)).card≤(U (torus y)).card+2
    let V := W (torus y) \ U (torus y)
    have hV : V.card≤2 := by
      apply (card_le_card (t:=(elems (torus y)).filter fun z => ¬Regular z) ?_).trans (nonregular_card hreg)
      intro z hz
      obtain ⟨hzW,hzU⟩ := mem_sdiff.mp hz
      exact mem_filter.mpr ⟨(mem_inter.mp hzW).2,fun hr => hzU (mem_filter.mpr ⟨hzW,hr⟩)⟩
    have hsum := card_sdiff_add_card_inter (W (torus y)) (U (torus y))
    have hint : W (torus y)∩U (torus y)=U (torus y) := inter_eq_right.mpr (filter_subset _ _)
    rw [hint] at hsum
    change V.card+_=_ at hsum
    omega
  have hdisj : (↑I:Set (Subgroup (Group₂ K))).PairwiseDisjoint U := by
    intro T hT S hS hne
    apply Finset.disjoint_left.mpr
    intro z hzt hzs
    obtain ⟨y,_,hyr,rfl⟩ := hwit T hT
    obtain ⟨b,_,hbr,rfl⟩ := hwit S hS
    obtain ⟨zt,rz⟩ := mem_filter.mp hzt
    obtain ⟨zs,_⟩ := mem_filter.mp hzs
    exact hne ((torus_eq_of_mem hyr rz (mem_elems.mp (mem_inter.mp zt).2)).trans
      (torus_eq_of_mem hbr rz (mem_elems.mp (mem_inter.mp zs).2)).symm)
  have hu : ∑ T∈I,(U T).card≤(A^2).card := by
    rw [←card_biUnion hdisj]
    apply card_le_card
    intro z hz
    obtain ⟨T,_,hz⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp (mem_filter.mp hz).1).1
  calc
    _ = ∑ _T∈I,A.card := by simp [I]
    _ ≤ ∑ T∈I,D*((U T).card+2) := sum_le_sum hcount
    _ = D*((∑ T∈I,(U T).card)+2*I.card) := by rw [←Finset.mul_sum,Finset.sum_add_distrib]; simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left D (Nat.add_le_add_right hu _)

end
end Dedekind.PrimeTorus
