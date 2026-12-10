import Dedekind.PrimeTorus
import Dedekind.SLCardinality

/-! # Finite counts for regular tori, their normalizers, and their conjugates -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.PrimeTorus

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

def elems (H : Subgroup G) : Finset G := H.carrier.toFinset

@[simp] theorem mem_elems {H : Subgroup G} {x : G} : x∈elems H ↔ x∈H := by simp [elems]

@[simp] theorem card_elems (H : Subgroup G) : (elems H).card=Nat.card H := by
  simp [elems,Nat.card_eq_fintype_card,Fintype.card_subtype]

def conjOf (x g : G) := g*x*g⁻¹

/-- Each conjugation fiber translates injectively into the centralizer and
into the exact difference set of the tested sample. -/
theorem conjugation_card (A : Finset G) (x : G) :
    A.card≤(A.image (conjOf x)).card*((A⁻¹*A)∩elems (Subgroup.centralizer {x})).card := by
  let f := conjOf x
  let T := elems (Subgroup.centralizer {x})
  let R := (A⁻¹*A)∩T
  have hf (y : G) (hy : y∈A.image f) : (A.filter (fun t => f t=y)).card≤R.card := by
    obtain ⟨g,hg,hgy⟩ := mem_image.mp hy
    apply card_le_card_of_injOn (fun a => g⁻¹*a) _ (fun a _ b _ h => mul_left_cancel h)
    intro a ha
    obtain ⟨hag,hay⟩ := mem_filter.mp ha
    have he : a*x*a⁻¹=g*x*g⁻¹ := hay.trans hgy.symm
    refine mem_inter.mpr ⟨Finset.mul_mem_mul (by simpa using hg) hag,mem_elems.mpr (Subgroup.mem_centralizer_singleton_iff.mpr ?_)⟩
    calc
      (g⁻¹*a)*x = g⁻¹*(a*x*a⁻¹)*a := by group
      _ = g⁻¹*(g*x*g⁻¹)*a := by rw [he]
      _ = x*(g⁻¹*a) := by group
  calc
    A.card = ∑ y∈A.image f,(A.filter (fun t => f t=y)).card := card_eq_sum_card_image f A
    _ ≤ ∑ _y∈A.image f,R.card := sum_le_sum hf
    _ = _ := by simp [R,T,f]

variable {K : Type*} [Field K] [Fintype K]

private theorem root_bound (a b : K) :
    ((univ:Finset K).filter (fun u => u^2+a*u+b=1)).card≤2 := by
  let S := (univ:Finset K).filter (fun u => u^2+a*u+b=1)
  by_cases h : S.Nonempty
  · obtain ⟨v,hv⟩ := h
    have he := (mem_filter.mp hv).2
    apply (card_le_card (t:={v,-v-a}) ?_).trans card_le_two
    intro u hu
    have hu' := (mem_filter.mp hu).2
    have hz : (u-v)*(u+v+a)=0 := by linear_combination hu'-he
    rcases mul_eq_zero.mp hz with hz|hz
    · simp [sub_eq_zero.mp hz]
    · exact mem_insert_of_mem (mem_singleton.mpr (by linear_combination hz))
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    change S.card≤2
    simp [he]

/-- Two choices of the identity coefficient for each coefficient of the
regular matrix suffice over every finite field. -/
theorem card_torus {x : Group₂ K} (hx : Regular x) : Nat.card (torus x)≤2*Fintype.card K := by
  let R (v : K) := (univ:Finset K).filter fun u => u^2+(v*x.val.trace)*u+v^2=1
  let B (v : K) := (R v).image (fun u => affine x.val u v)
  let S := (elems (torus x)).image Subtype.val
  have hs : S⊆univ.biUnion B := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨u,v,he⟩ := affine_of_mem hx (mem_elems.mp hz)
    have hd := z.property
    rw [he,det_affine,x.property,mul_one] at hd
    have hu : u∈R v := mem_filter.mpr ⟨mem_univ _,by linear_combination hd⟩
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr ⟨u,hu,he.symm⟩⟩
  have hcard : S.card=Nat.card (torus x) :=
    (card_image_of_injective (elems (torus x)) Subtype.val_injective).trans (card_elems (torus x))
  calc
    _ = S.card := hcard.symm
    _ ≤ (univ.biUnion B).card := card_le_card hs
    _ ≤ ∑ v : K,(B v).card := card_biUnion_le
    _ ≤ ∑ _v : K,2 := sum_le_sum fun v _ => card_image_le.trans (root_bound _ _)
    _ = _ := by simp [Nat.mul_comm]

theorem prime_card_torus {p : ℕ} [Fact p.Prime] {x : Group₂ (ZMod p)} (hx : Regular x) :
    Nat.card (torus x)≤2*p := by simpa only [ZMod.card] using card_torus hx

/-- At most two elements of one regular torus fail the discriminant test. -/
theorem nonregular_card {x : Group₂ K} (hx : Regular x) :
    ((elems (torus x)).filter (fun y => ¬Regular y)).card≤2 := by
  apply (card_le_card (t:={1,negIdentity K}) ?_).trans card_le_two
  intro y hy
  obtain ⟨ht,hn⟩ := mem_filter.mp hy
  simpa using scalar_of_not_regular hx (mem_elems.mp ht) hn

omit [Fintype K] in
/-- Pointwise conjugation of a given regular element by a member of its
normalizer has only two possible values. -/
theorem conjugate_of_normalizer {x : Group₂ K} (h₂ : (2:K)≠0) (hx : Regular x)
    {g : Group₂ K} (hg : g∈(torus x).normalizer) : conjOf x g=x ∨ conjOf x g=x⁻¹ := by
  apply same_trace h₂ hx _ (trace_conjugate g x)
  exact (Subgroup.mem_normalizer_iff.mp hg x).mp (mem_torus.mpr rfl)

theorem normalizer_card {x : Group₂ K} (h₂ : (2:K)≠0) (hx : Regular x) :
    Nat.card (torus x).normalizer≤2*Nat.card (torus x) := by
  let A := elems (torus x).normalizer
  have hc : (A.image (conjOf x)).card≤2 := by
    apply (card_le_card (t:={x,x⁻¹}) ?_).trans card_le_two
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    simpa using conjugate_of_normalizer h₂ hx (mem_elems.mp hg)
  have h := conjugation_card A x
  rw [←card_elems (torus x).normalizer]
  apply h.trans (Nat.mul_le_mul hc ?_)
  exact (card_le_card inter_subset_right).trans_eq (card_elems _)

def conjugateTori (x : Group₂ K) : Finset (Subgroup (Group₂ K)) :=
  univ.image (fun g => torus (conjOf x g))

/-- Exact orbit count inequality before inserting any estimate for the order
of the group or for its maximal tori. -/
theorem conjugate_tori_card {x : Group₂ K} (h₂ : (2:K)≠0) (hx : Regular x) :
    Nat.card (Group₂ K)≤2*(conjugateTori x).card*Nat.card (torus x) := by
  rw [Nat.card_eq_fintype_card (α:=Group₂ K)]
  let C := (univ:Finset (Group₂ K)).image (conjOf x)
  have hc (y : Group₂ K) (h : y∈C) : Regular y ∧ y.val.trace=x.val.trace := by
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    exact ⟨regular_conjugate hx g,trace_conjugate g x⟩
  have H (T : Subgroup (Group₂ K)) (hT : T∈conjugateTori x) :
      (C.filter fun y => torus y=T).card≤2 := by
    obtain ⟨g,_,hg⟩ := mem_image.mp hT
    let y := conjOf x g
    have hy : Regular y := regular_conjugate hx g
    apply (card_le_card (t:={y,y⁻¹}) ?_).trans card_le_two
    intro z hz
    obtain ⟨hz,hzT⟩ := mem_filter.mp hz
    have hmem : z∈torus y := by rw [show torus y=torus z from hg.trans hzT.symm]; exact mem_torus.mpr rfl
    simpa using same_trace h₂ hy hmem ((hc z hz).2.trans (trace_conjugate g x).symm)
  have hC : C.card≤2*(conjugateTori x).card := by
    calc
      _ = ∑ T∈conjugateTori x,(C.filter fun y => torus y=T).card := card_eq_sum_card_fiberwise (by
        intro y hy; obtain ⟨g,hg,rfl⟩ := mem_image.mp hy; exact mem_image_of_mem _ hg)
      _ ≤ ∑ _T∈conjugateTori x,2 := sum_le_sum H
      _ = _ := by simp [Nat.mul_comm]
  have h := conjugation_card (univ:Finset (Group₂ K)) x
  rw [card_univ] at h
  exact h.trans (Nat.mul_le_mul hC ((card_le_card inter_subset_right).trans_eq (card_elems _)))

/-- At least one fifth of p² distinct conjugate tori, explicitly from p≥5. -/
theorem prime_tori_lower {p : ℕ} [hp : Fact p.Prime] (hp5 : 5≤p) {x : Nonsplit.SL p} (hx : Regular x) :
    p^2≤5*(conjugateTori x).card := by
  have h₂ : (2:ZMod p)≠0 := by
    have h := ZMod.natCast_eq_zero_iff 2 p
    exact fun he => (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) (h.mp he))
  have hc := conjugate_tori_card h₂ hx
  have hT := prime_card_torus hx
  have hG := SLCardinality.sl_card_lower p hp.out.pos
  rw [Nat.totient_prime hp.out] at hG
  have h := hG.trans (hc.trans (Nat.mul_le_mul_left _ hT))
  have hc' : p*(p-1)≤4*(conjugateTori x).card := by
    apply Nat.le_of_mul_le_mul_left (c:=p) _ hp.out.pos
    nlinarith only [h]
  have he : p=(p-1)+1 := by omega
  nlinarith only [hc',Nat.mul_le_mul_left p (show 4*p≤5*(p-1) by omega),he]

end
end Dedekind.PrimeTorus
