import Mathlib

/-!
# Repairing multiplication in a finite-group section

For a function `F` on a finite group put `Tₓ(y) = F(xy) F(y)⁻¹`. If fewer
than one sixth of all multiplication pairs are defective, every `Tₓ` has a
value on more than two thirds of its inputs. These values form a genuine
homomorphism, and preserve any prescribed right-inverse property.
-/

namespace Dedekind.SectionDefect

variable {G H : Type*} [Group G] [Group H]

def transfer (F : G → H) (x y : G) : H := F (x*y) * (F y)⁻¹

theorem transfer_cocycle (F : G → H) (x y z : G) :
    transfer F (x*y) z = transfer F x (y*z) * transfer F y z := by
  simp only [transfer, mul_assoc]
  group

theorem transfer_on_good_pair (F : G → H) (x y z : G)
    (hy : F (y*z) = F y * F z) (hxy : F ((x*y)*z) = F (x*y) * F z) :
    transfer F x (y*z) = transfer F x y := by
  rw [transfer, ← mul_assoc x y z, hxy, hy, transfer]
  group

section Counting

variable [Fintype G]

noncomputable def votes (F : G → H) (x : G) (v : H) : Finset G := by
  classical
  exact Finset.univ.filter (fun y => transfer F x y = v)

@[simp] theorem mem_votes {F : G → H} {x y : G} {v : H} :
    y ∈ votes F x v ↔ transfer F x y = v := by classical simp [votes]

noncomputable def badRow (F : G → H) (x : G) : Finset G := by
  classical
  exact Finset.univ.filter (fun y => F (x*y) ≠ F x*F y)

@[simp] theorem mem_badRow {F : G → H} {x y : G} :
    y ∈ badRow F x ↔ F (x*y) ≠ F x*F y := by classical simp [badRow]

/-- Total number of ordered multiplication pairs on which `F` fails. -/
noncomputable def defect (F : G → H) : ℕ := ∑ y : G, (badRow F y).card

noncomputable def changed (F φ : G → H) : Finset G := by
  classical
  exact Finset.univ.filter (fun x => F x ≠ φ x)

private def leftPreimage (a : G) (A : Finset G) : Finset G :=
  A.map (Equiv.mulLeft a).symm.toEmbedding

omit [Fintype G] in
private theorem mem_leftPreimage {a z : G} {A : Finset G} : z ∈ leftPreimage a A ↔ a*z ∈ A := by
  change z ∈ A.map (Equiv.mulLeft a).symm.toEmbedding ↔ (Equiv.mulLeft a) z ∈ A
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
    simpa using ht
  · intro h
    exact Finset.mem_map.mpr ⟨_, h, (Equiv.mulLeft a).symm_apply_apply z⟩

omit [Fintype G] in
private theorem card_leftPreimage (a : G) (A : Finset G) : (leftPreimage a A).card = A.card :=
  Finset.card_map _

private theorem three_large_events {α : Type*} [Fintype α] (A B C : Finset α)
    (ha : 2*Fintype.card α < 3*A.card) (hb : 2*Fintype.card α < 3*B.card)
    (hc : 2*Fintype.card α < 3*C.card) : ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ C := by
  classical
  by_contra hn
  have sub : (Finset.univ : Finset α) ⊆ (Aᶜ ∪ Bᶜ) ∪ Cᶜ := by
    intro x _
    simp only [Finset.mem_union, Finset.mem_compl]
    by_cases hx : x ∈ A
    · by_cases hy : x ∈ B
      · exact Or.inr (fun hz => hn ⟨x, hx, hy, hz⟩)
      · exact Or.inl (Or.inr hy)
    · exact Or.inl (Or.inl hx)
  have hncard := Finset.card_le_card sub
  rw [Finset.card_univ] at hncard
  have hab := Finset.card_union_le Aᶜ Bᶜ
  have habc := Finset.card_union_le (Aᶜ ∪ Bᶜ) Cᶜ
  have hA := Finset.card_compl_add_card A
  have hB := Finset.card_compl_add_card B
  have hC := Finset.card_compl_add_card C
  omega

/-- Three simultaneous majority events give the multiplication law. -/
theorem majority_mul (F φ : G → H)
    (hv : ∀ x, 2*Fintype.card G < 3*(votes F x (φ x)).card) (x y : G) :
    φ (x*y) = φ x*φ y := by
  have he := three_large_events (leftPreimage y (votes F x (φ x))) (votes F y (φ y))
    (votes F (x*y) (φ (x*y))) (by rw [card_leftPreimage]; exact hv x) (hv y) (hv (x*y))
  obtain ⟨z, hx, hy, hxy⟩ := he
  have hx' := mem_votes.mp (mem_leftPreimage.mp hx)
  rw [← mem_votes.mp hxy, transfer_cocycle, hx', mem_votes.mp hy]

/-- The homomorphism of majority values. -/
def majorityHom (F φ : G → H) (hv : ∀ x, 2*Fintype.card G < 3*(votes F x (φ x)).card) :
    G →* H := MonoidHom.mk' φ (majority_mul F φ hv)

/-- A fixed row has a voter whose two associated rows lose fewer than one
third of all test elements, by averaging over that voter. -/
private theorem exists_light_rows (F : G → H) (x : G)
    (hd : 6*defect F < Fintype.card G * Fintype.card G) :
    ∃ y, 3*((badRow F y).card + (badRow F (x*y)).card) < Fintype.card G := by
  classical
  by_contra! hn
  have hsum : (∑ _ : G, Fintype.card G) ≤
      ∑ y : G, 3*((badRow F y).card + (badRow F (x*y)).card) :=
    Finset.sum_le_sum (fun y _ => hn y)
  have perm : (∑ y : G, (badRow F (x*y)).card) = defect F :=
    Equiv.sum_comp (Equiv.mulLeft x) (fun y => (badRow F y).card)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, perm] at hsum
  change (∑ _ : G, Fintype.card G) ≤ 3*(defect F + defect F) at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- A global defect rate strictly below `1/6` produces a strict two-thirds
majority for each `x`, uniformly over that entire group. -/
theorem majority_of_sparse_defect (F : G → H)
    (hd : 6*defect F < Fintype.card G * Fintype.card G) (x : G) :
    ∃ v : H, 2*Fintype.card G < 3*(votes F x v).card := by
  classical
  obtain ⟨y, hy⟩ := exists_light_rows F x hd
  let B := badRow F y ∪ badRow F (x*y)
  have hsub : Bᶜ ⊆ leftPreimage y (votes F x (transfer F x y)) := by
    intro z hz
    have hz' : z ∉ badRow F y ∪ badRow F (x*y) := Finset.mem_compl.mp hz
    have h₁ : F (y*z) = F y * F z := by
      by_contra hn
      exact hz' (Finset.mem_union_left _ (mem_badRow.mpr hn))
    have h₂ : F ((x*y)*z) = F (x*y) * F z := by
      by_contra hn
      exact hz' (Finset.mem_union_right _ (mem_badRow.mpr hn))
    exact mem_leftPreimage.mpr (mem_votes.mpr (transfer_on_good_pair F x y z h₁ h₂))
  have hnum := Finset.card_le_card hsub
  rw [card_leftPreimage] at hnum
  have hB : B.card ≤ (badRow F y).card + (badRow F (x*y)).card := Finset.card_union_le _ _
  have hc := Finset.card_compl_add_card B
  exact ⟨transfer F x y, by omega⟩

/-- Voting preserves any fixed homomorphic image of the function. -/
theorem map_majority_over {P : Type*} [Group P] (π : H →* P) (ρ : G →* P)
    (F φ : G → H) (hF : ∀ x, π (F x) = ρ x)
    (hv : ∀ x, 2*Fintype.card G < 3*(votes F x (φ x)).card) (x : G) :
    π (φ x) = ρ x := by
  have h := hv x
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (votes F x (φ x)).card)
  rw [← mem_votes.mp hy]
  simp [transfer, hF]

/-- Right inverses retain their section identity on all majority values. -/
theorem map_majority (π : H →* G) (F φ : G → H) (hF : ∀ x, π (F x) = x)
    (hv : ∀ x, 2*Fintype.card G < 3*(votes F x (φ x)).card) (x : G) :
    π (φ x) = x :=
  map_majority_over π (MonoidHom.id G) F φ hF hv x

/-- A section with fewer than one sixth defective multiplication pairs yields
a homomorphic section with a strict two-thirds vote in every row. -/
theorem exists_hom_section_of_sparse_defect (π : H →* G) (F : G → H)
    (hF : ∀ x, π (F x) = x) (hd : 6*defect F < Fintype.card G * Fintype.card G) :
    ∃ ψ : G →* H, (∀ x, π (ψ x) = x) ∧
      ∀ x, 2*Fintype.card G < 3*(votes F x (ψ x)).card := by
  choose φ hv using majority_of_sparse_defect F hd
  exact ⟨majorityHom F φ hv, map_majority π F φ hF hv, hv⟩

/-- Each changed value accounts for more than two thirds of a row's pairs
among the original defects, giving a quantitative distance from `F`. -/
theorem changed_count_bound (F φ : G → H)
    (hv : ∀ x, 2*Fintype.card G < 3*(votes F x (φ x)).card) :
    2 * Fintype.card G * (changed F φ).card ≤ 3 * defect F := by
  classical
  have hr (x : G) (hx : x ∈ changed F φ) : 2*Fintype.card G ≤ 3*(badRow F x).card := by
    have hne : F x ≠ φ x := (Finset.mem_filter.mp hx).2
    have sub : votes F x (φ x) ⊆ badRow F x := by
      intro y hy
      apply mem_badRow.mpr
      intro hgood
      apply hne
      rw [← mem_votes.mp hy]
      simp [transfer, hgood]
    have hcard := Finset.card_le_card sub
    have h := hv x
    omega
  calc
    _ = ∑ _x ∈ changed F φ, 2*Fintype.card G := by simp [mul_comm]
    _ ≤ ∑ x ∈ changed F φ, 3*(badRow F x).card := Finset.sum_le_sum hr
    _ ≤ ∑ x : G, 3*(badRow F x).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := (Finset.mul_sum ..).symm

/-- The inclusive one-tenth hypothesis in particular yields a split section,
together with a bound for the number of changed inputs. -/
theorem exists_close_hom_section_of_tenth (π : H →* G) (F : G → H)
    (hF : ∀ x, π (F x) = x) (hd : 10*defect F ≤ Fintype.card G * Fintype.card G) :
    ∃ ψ : G →* H, (∀ x, π (ψ x) = x) ∧
        2 * Fintype.card G * (changed F ψ).card ≤ 3 * defect F := by
  have hpos : 0 < Fintype.card G * Fintype.card G := mul_pos Fintype.card_pos Fintype.card_pos
  obtain ⟨ψ, hψ, hv⟩ := exists_hom_section_of_sparse_defect π F hF (by omega)
  exact ⟨ψ, hψ, changed_count_bound F ψ hv⟩

/-- Every set-theoretic section of a nonsplit homomorphism fails on at least
one sixth of all ordered pairs. -/
theorem defect_lower_bound_of_nonsplit (π : H →* G) (F : G → H)
    (hF : ∀ x, π (F x) = x) (hns : ¬ ∃ ψ : G →* H, ∀ x, π (ψ x) = x) :
    Fintype.card G * Fintype.card G ≤ 6*defect F := by
  by_contra! h
  obtain ⟨ψ, hψ, _⟩ := exists_hom_section_of_sparse_defect π F hF h
  exact hns ⟨ψ, hψ⟩

/-- When the base is a product, a coordinate lift can depend on all the
other factors. A majority homomorphism would still split the local quotient
upon restriction to the inclusion of that coordinate. -/
theorem defect_lower_bound_of_nonsplit_factor {P : Type*} [Group P]
    (π : H →* P) (ρ : G →* P) (ι : P →* G) (hρι : ∀ x, ρ (ι x) = x)
    (F : G → H) (hF : ∀ x, π (F x) = ρ x)
    (hns : ¬ ∃ ψ : P →* H, ∀ x, π (ψ x) = x) :
    Fintype.card G * Fintype.card G ≤ 6 * defect F := by
  by_contra! hd
  choose φ hv using majority_of_sparse_defect F hd
  let ψ := majorityHom F φ hv
  apply hns
  refine ⟨ψ.comp ι, fun x => ?_⟩
  change π (φ (ι x)) = x
  exact (map_majority_over π ρ F φ hF hv (ι x)).trans (hρι x)

end Counting

end Dedekind.SectionDefect
