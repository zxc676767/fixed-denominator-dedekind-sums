import Mathlib

/-!
# Removing simultaneous shifts from modular inverse counts

The joint law of a unit and its inverse is supported on a graph whose two coordinate
projections are injective. A changed residue on either side can affect at most one
edge. The last theorem combines that fact with a supplied estimate for an averaged
count of solutions to `(x+c)(y+c)=1`.
-/

namespace Dedekind.InverseMixing

section Graph

variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The elements whose membership changes when replacing the first set by the second. -/
def boundary (A A' : Finset α) : Finset α := (A \ A') ∪ (A' \ A)

theorem boundary_comm (A A' : Finset α) : boundary A A' = boundary A' A :=
  Finset.union_comm _ _

theorem card_sdiff_le_boundary (A A' : Finset α) :
    (A \ A').card ≤ (boundary A A').card :=
  Finset.card_le_card Finset.subset_union_left

def events (D : Finset ι) (l : ι → α) (r : ι → β) (A : Finset α) (B : Finset β) :
    Finset ι := D.filter (fun i => l i ∈ A ∧ r i ∈ B)

def graphCount (D : Finset ι) (l : ι → α) (r : ι → β) (A : Finset α) (B : Finset β) :
    ℕ := (events D l r A B).card

/-- Dropping residues can remove at most one edge per dropped residue. The two
maps need only be injective on the finite domain. -/
theorem graphCount_le_of_delete (D : Finset ι) (l : ι → α) (r : ι → β)
    (hl : Set.InjOn l (D : Set ι)) (hr : Set.InjOn r (D : Set ι))
    (A A' : Finset α) (B B' : Finset β) :
    graphCount D l r A B ≤ graphCount D l r A' B' + (A \ A').card + (B \ B').card := by
  classical
  let X := D.filter (fun i => l i ∈ A \ A')
  let Y := D.filter (fun i => r i ∈ B \ B')
  have hx : X.card ≤ (A \ A').card := by
    apply Finset.card_le_card_of_injOn l
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · exact hl.mono (fun _ hi => (Finset.mem_filter.mp hi).1)
  have hy : Y.card ≤ (B \ B').card := by
    apply Finset.card_le_card_of_injOn r
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · exact hr.mono (fun _ hi => (Finset.mem_filter.mp hi).1)
  have hsub : events D l r A B ⊆ (events D l r A' B' ∪ X) ∪ Y := by
    intro i hi
    simp only [events, X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at *
    tauto
  have hcard := Finset.card_le_card hsub
  have hxunion := Finset.card_union_le (events D l r A' B') X
  have hyunion := Finset.card_union_le (events D l r A' B' ∪ X) Y
  unfold graphCount
  omega

/-- Two-sided stability of a graph count under replacement of both tests. -/
theorem graphCount_abs_sub (D : Finset ι) (l : ι → α) (r : ι → β)
    (hl : Set.InjOn l (D : Set ι)) (hr : Set.InjOn r (D : Set ι))
    (A A' : Finset α) (B B' : Finset β) :
    |(graphCount D l r A B : ℝ) - graphCount D l r A' B'| ≤
      ((boundary A A').card : ℝ) + (boundary B B').card := by
  have h1 := graphCount_le_of_delete D l r hl hr A A' B B'
  have h2 := graphCount_le_of_delete D l r hl hr A' A B' B
  have r1 := card_sdiff_le_boundary A A'
  have r2 := card_sdiff_le_boundary A' A
  have r3 := card_sdiff_le_boundary B B'
  have r4 := card_sdiff_le_boundary B' B
  rw [boundary_comm A' A] at r2
  rw [boundary_comm B' B] at r4
  have v1 : graphCount D l r A B ≤ graphCount D l r A' B' +
      (boundary A A').card + (boundary B B').card := by omega
  have v2 : graphCount D l r A' B' ≤ graphCount D l r A B +
      (boundary A A').card + (boundary B B').card := by omega
  have w1 : (graphCount D l r A B : ℝ) ≤ graphCount D l r A' B' +
      (boundary A A').card + (boundary B B').card := by exact_mod_cast v1
  have w2 : (graphCount D l r A' B' : ℝ) ≤ graphCount D l r A B +
      (boundary A A').card + (boundary B B').card := by exact_mod_cast v2
  rw [abs_le]
  constructor <;> linarith

/-- Equal-sized replacement tests have as many gains as losses on each axis.
Only the deleted residues on one side are needed in the absolute bound. -/
theorem graphCount_abs_sub_of_card_eq (D : Finset ι) (l : ι → α) (r : ι → β)
    (hl : Set.InjOn l (D : Set ι)) (hr : Set.InjOn r (D : Set ι))
    (A A' : Finset α) (B B' : Finset β) (ha : A.card = A'.card) (hb : B.card = B'.card) :
    |(graphCount D l r A B : ℝ) - graphCount D l r A' B'| ≤
      ((A \ A').card : ℝ) + (B \ B').card := by
  have h₁ := graphCount_le_of_delete D l r hl hr A A' B B'
  have h₂ := graphCount_le_of_delete D l r hl hr A' A B' B
  rw [Finset.card_sdiff_comm ha.symm, Finset.card_sdiff_comm hb.symm] at h₂
  have h₁' : (graphCount D l r A B : ℝ) ≤ graphCount D l r A' B' +
      (A \ A').card + (B \ B').card := by exact_mod_cast h₁
  have h₂' : (graphCount D l r A' B' : ℝ) ≤ graphCount D l r A B +
      (A \ A').card + (B \ B').card := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

end Graph

section Modular

variable {N : ℕ} [NeZero N]

/-- Addition of a residue to every member of a test set. -/
def translate (A : Finset (ZMod N)) (c : ZMod N) : Finset (ZMod N) :=
  A.image (fun x => x + c)

omit [NeZero N] in
@[simp] theorem mem_translate {A : Finset (ZMod N)} {c x : ZMod N} :
    x ∈ translate A c ↔ x - c ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x-c, hx, sub_add_cancel _ _⟩

/-- Number of units lying in `A` whose inverse lies in `B`. -/
def inverseCount (A B : Finset (ZMod N)) : ℕ :=
  graphCount (Finset.univ : Finset (ZMod N)ˣ) (fun u => u.val) (fun u => (u⁻¹).val) A B

theorem inverseCount_abs_sub (A A' B B' : Finset (ZMod N)) :
    |(inverseCount A B : ℝ) - inverseCount A' B'| ≤
      ((boundary A A').card : ℝ) + (boundary B B').card := by
  apply graphCount_abs_sub
  · exact Units.val_injective.injOn
  · exact (Units.val_injective.comp inv_injective).injOn

/-- Pairs of residues satisfying the shifted product equation, including at
composite moduli. The equation forces both shifted factors to be units. -/
def shiftedPairs (A B : Finset (ZMod N)) (c : ZMod N) : Finset (ZMod N × ZMod N) :=
  (A.product B).filter (fun p => (p.1+c)*(p.2+c) = 1)

theorem shiftedPairs_card (A B : Finset (ZMod N)) (c : ZMod N) :
    (shiftedPairs A B c).card = inverseCount (translate A c) (translate B c) := by
  symm
  unfold inverseCount graphCount
  apply Finset.card_bij (fun (u : (ZMod N)ˣ) _ => (u.val - c, (u⁻¹).val - c))
  · intro u hu
    have he := (Finset.mem_filter.mp hu).2
    obtain ⟨ha, hb⟩ := he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨mem_translate.mp ha, mem_translate.mp hb⟩, ?_⟩
    change (u.val - c + c) * ((u⁻¹).val - c + c) = 1
    simpa only [sub_add_cancel] using u.mul_inv
  · intro u _ v _ he
    apply Units.ext
    have hfst : u.val - c = v.val - c := congrArg Prod.fst he
    simpa only [sub_add_cancel] using congrArg (fun x : ZMod N => x+c) hfst
  · rintro ⟨x,y⟩ hp
    obtain ⟨hxy, hprod⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    let u : (ZMod N)ˣ := ⟨x+c, y+c, hprod, (mul_comm (y+c) (x+c)).trans hprod⟩
    refine ⟨u, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, mem_translate.mpr ?_, mem_translate.mpr ?_⟩
      · simpa [u] using hx
      · simpa [u] using hy
    · change (x+c-c, y+c-c) = (x,y)
      simp

/-- Pointwise removal of a shift, allowing discretization errors in the original
tests `A₀, B₀` at the same time. -/
theorem deshift (A B A₀ B₀ : Finset (ZMod N)) (c : ZMod N) :
    |(inverseCount A B : ℝ) - (shiftedPairs A₀ B₀ c).card| ≤
      ((boundary A (translate A₀ c)).card : ℝ) + (boundary B (translate B₀ c)).card := by
  rw [shiftedPairs_card]
  exact inverseCount_abs_sub _ _ _ _

/-- A union of cyclic intervals, specified by a starting residue and a length.
The intervals may overlap, wrap around zero, or run for an entire modulus. -/
def intervalUnion (pieces : Finset (ZMod N × ℕ)) : Finset (ZMod N) :=
  pieces.biUnion (fun s => (Finset.range s.2).image (fun i : ℕ => s.1 + (i : ZMod N)))

omit [NeZero N] in
theorem card_translate (A : Finset (ZMod N)) (c : ZMod N) :
    (translate A c).card = A.card :=
  Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)

omit [NeZero N] in
/-- A right translation by `k` can delete at most the first `k` residues of
each interval. This also applies to non-disjoint intervals. -/
theorem card_sdiff_intervalUnion_translate (pieces : Finset (ZMod N × ℕ)) (k : ℕ) :
    (intervalUnion pieces \ translate (intervalUnion pieces) (k : ZMod N)).card ≤ pieces.card * k := by
  let F := (pieces.product (Finset.range k)).image
    (fun si : (ZMod N × ℕ) × ℕ => si.1.1 + (si.2 : ZMod N))
  have cover : intervalUnion pieces \ translate (intervalUnion pieces) (k : ZMod N) ⊆ F := by
    intro x hx
    obtain ⟨hU, hV⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨s, hs, hin⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hin
    have hi' : i < s.2 := Finset.mem_range.mp hi
    have hist : i < k := by
      by_contra! hk
      apply hV
      apply Finset.mem_image.mpr
      refine ⟨s.1 + ((i-k : ℕ) : ZMod N), ?_, ?_⟩
      · apply Finset.mem_biUnion.mpr
        exact ⟨s, hs, Finset.mem_image.mpr ⟨i-k, Finset.mem_range.mpr (by omega), rfl⟩⟩
      · rw [add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hk]
    exact Finset.mem_image.mpr ⟨(s, i), Finset.mem_product.mpr ⟨hs, Finset.mem_range.mpr hist⟩, rfl⟩
  calc
    _ ≤ F.card := Finset.card_le_card cover
    _ ≤ (pieces.product (Finset.range k)).card := Finset.card_image_le
    _ = _ := by simp

/-- For a pair of interval unions, removing one joint shift costs at most `k`
times the total number of intervals. Both coordinate tests may wrap modulo `N`. -/
theorem deshift_intervalUnions (A B : Finset (ZMod N × ℕ)) (k : ℕ) :
    |(inverseCount (intervalUnion A) (intervalUnion B) : ℝ) -
        (shiftedPairs (intervalUnion A) (intervalUnion B) (k : ZMod N)).card| ≤
      ((A.card : ℝ) + B.card) * k := by
  rw [shiftedPairs_card]
  have hgraph := graphCount_abs_sub_of_card_eq (Finset.univ : Finset (ZMod N)ˣ)
    (fun u => u.val) (fun u => (u⁻¹).val) Units.val_injective.injOn
    (Units.val_injective.comp inv_injective).injOn
    (intervalUnion A) (translate (intervalUnion A) (k : ZMod N))
    (intervalUnion B) (translate (intervalUnion B) (k : ZMod N))
    (card_translate _ _).symm (card_translate _ _).symm
  apply hgraph.trans
  have ha := card_sdiff_intervalUnion_translate A k
  have hb := card_sdiff_intervalUnion_translate B k
  exact_mod_cast (by simpa [Nat.add_mul] using Nat.add_le_add ha hb)

end Modular

/-- Integral triangle inequality for averaging a known shifted asymptotic.
The estimate can have an arbitrary real main term and uneven pointwise errors. -/
theorem remove_average {ι : Type*} (I : Finset ι) (base main err : ℝ)
    (observed cost : ι → ℝ) (hcost : ∀ j ∈ I, |base - observed j| ≤ cost j)
    (hmean : |(∑ j ∈ I, observed j) - (I.card : ℝ) * main| ≤ err) :
    (I.card : ℝ) * |base - main| ≤ err + ∑ j ∈ I, cost j := by
  have hid : (I.card : ℝ) * (base-main) =
      (∑ j ∈ I, (base-observed j)) + ((∑ j ∈ I, observed j) - (I.card : ℝ)*main) := by
    rw [Finset.sum_sub_distrib]
    simp
    ring
  have hsum : |∑ j ∈ I, (base-observed j)| ≤ ∑ j ∈ I, cost j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcost)
  calc
    _ = |(I.card : ℝ) * (base-main)| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (I.card : ℝ))]
    _ ≤ _ := by
      rw [hid]
      exact (abs_add_le _ _).trans (by linarith)

/-- A shifted count, such as the one in Zhang's Theorem 3.6, transfers to an
unshifted inverse count after dividing by the number of shifts. Taking `shift j = 2*j`
specializes the shifted-pair equation to the one in that theorem. -/
theorem inverseCount_from_shifted_average {N : ℕ} [NeZero N] {ι : Type*}
    (I : Finset ι) (hI : I.Nonempty) (shift : ι → ZMod N)
    (A B A₀ B₀ : Finset (ZMod N)) (main err : ℝ)
    (hmean : |(∑ j ∈ I, ((shiftedPairs A₀ B₀ (shift j)).card : ℝ)) -
        (I.card : ℝ)*main| ≤ err) :
    |(inverseCount A B : ℝ) - main| ≤
      (err + ∑ j ∈ I, (((boundary A (translate A₀ (shift j))).card : ℝ) +
        (boundary B (translate B₀ (shift j))).card)) / I.card := by
  have hpos : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm]
  exact remove_average I _ _ _ _ _ (fun j _ => deshift A B A₀ B₀ (shift j)) hmean

/-- For cyclic interval tests the de-averaging error is at most the number
of intervals multiplied by the mean shift length. -/
theorem inverseCount_intervalUnions_from_shifted_average {N : ℕ} [NeZero N] {ι : Type*}
    (I : Finset ι) (hI : I.Nonempty) (shift : ι → ℕ)
    (A B : Finset (ZMod N × ℕ)) (main err : ℝ)
    (hmean : |(∑ j ∈ I, ((shiftedPairs (intervalUnion A) (intervalUnion B)
        (shift j : ZMod N)).card : ℝ)) - (I.card : ℝ)*main| ≤ err) :
    |(inverseCount (intervalUnion A) (intervalUnion B) : ℝ) - main| ≤
      (err + ((A.card : ℝ) + B.card) * ∑ j ∈ I, (shift j : ℝ)) / I.card := by
  have hpos : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm, Finset.mul_sum]
  exact remove_average I _ _ _ _ _ (fun j _ => deshift_intervalUnions A B (shift j)) hmean

end Dedekind.InverseMixing
