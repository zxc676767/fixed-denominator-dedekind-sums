import Dedekind.DeepLiftProjection

/-! # A word-length bound independent of the number of local factors -/

open scoped Pointwise
namespace Dedekind.DeepLift

noncomputable section

def next (n m : ℕ) : ℕ := min n (max m (m-1+(m-1)/2))

def precision (n s : ℕ) : ℕ → ℕ
  | 0 => s
  | r+1 => next n (precision n s r)

theorem precision_le (n s r : ℕ) (hs : s≤n) : precision n s r ≤ n := by
  cases r with
  | zero => exact hs
  | succ r => exact min_le_left _ _

theorem precision_mono (n s r : ℕ) (hs : s≤n) : precision n s r ≤ precision n s (r+1) :=
  le_min (precision_le n s r hs) (le_max_left _ _)

theorem initial_le_precision (n s r : ℕ) (hs : s≤n) : s≤precision n s r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (precision_mono n s r hs)

/-- Non-saturated factors start sufficiently far from the bottom for one
relative commutator step. Already complete factors may have any base or depth. -/
def Ready (p h s n : ℕ) : Prop := s=n ∨ (p.Prime ∧ 8 ≤ s ∧ h ≤ (s-1)/2)

private theorem precision_step {p h s n : ℕ} (hs : s≤n) (hr : Ready p h s n) (r : ℕ) :
    Step p h (precision n s r) (precision n s (r+1)) := by
  let m := precision n s r
  have hm : s ≤ m := initial_le_precision n s r hs
  have hmn : m ≤ n := precision_le n s r hs
  by_cases hn : m=n
  · apply Step.fixed
    change m=min n (max m _)
    rw [hn,min_eq_left (le_max_left _ _)]
  · obtain h | ⟨hp,h8,hh⟩ := hr
    · exact (hn (by omega)).elim
    · change Step p h m (min n (max m (m-1+(m-1)/2)))
      rw [max_eq_right (by omega)]
      exact manuscript_step hp (by omega) (by omega)

/-- The growth lower bound retains the last partial step and all integer floors. -/
theorem precision_growth {n s : ℕ} (hs : s≤n) (h8 : 8≤s) (r : ℕ) :
    min n (s+r*(s/4)) ≤ precision n s r := by
  induction r with
  | zero => simp [precision,hs]
  | succ r ih =>
    let m := precision n s r
    have hm : s ≤ m := initial_le_precision n s r hs
    have hmn : m≤n := precision_le n s r hs
    change min n (s+(r+1)*(s/4)) ≤ min n (max m (m-1+(m-1)/2))
    change min n (s+r*(s/4)) ≤ m at ih
    rw [Nat.succ_mul]
    by_cases hf : n≤s+r*(s/4)
    · rw [min_eq_left hf] at ih
      exact (min_le_left _ _).trans (le_min le_rfl (ih.trans (le_max_left _ _)))
    · rw [min_eq_right (by omega)] at ih
      apply min_le_min_left
      exact (show s+(r*(s/4)+s/4) ≤ m-1+(m-1)/2 by omega).trans (le_max_right _ _)

/-- Six times the largest initial depth ratio always suffices, regardless
of the number of factors or how their top levels are interspersed. -/
theorem precision_full {p h s n C : ℕ} (hs : s≤n) (hr : Ready p h s n)
    (hC : n≤C*s) : precision n s (6*C)=n := by
  apply le_antisymm (precision_le _ _ _ hs)
  obtain h | ⟨_,h8,_⟩ := hr
  · simpa only [h] using initial_le_precision n s (6*C) hs
  · have hfrac : s≤6*(s/4) := by omega
    have hbig := Nat.mul_le_mul_left C hfrac
    have hmul : C*(6*(s/4))=(6*C)*(s/4) := by ring
    rw [hmul] at hbig
    have hn : n≤s+(6*C)*(s/4) := by omega
    simpa only [min_eq_left hn] using precision_growth hs h8 (6*C)

private theorem inv_closed_power {G : Type*} [Group G] (P : Set G) (hs : P⁻¹=P) (n : ℕ) :
    ∀x∈P^n,x⁻¹∈P^n := by
  intro x hx
  have hinv : (P^n)⁻¹=P^n := by rw [←inv_pow,hs]
  rw [←hinv]
  simpa using hx

theorem iterate_cover {ι : Type*} (p n h s : ι→ℕ) (hp : ∀i,0<p i) (hs : ∀i,s i≤n i)
    (hr : ∀i,Ready (p i) (h i) (s i) (n i)) (P : Set (ProductGroup p n)) (hP : P⁻¹=P)
    (hc : coversAt p n h s hs P) (r : ℕ) :
    coversAt p n h (fun i => precision (n i) (s i) r) (fun i => precision_le _ _ _ (hs i)) (P^(9^r)) := by
  induction r with
  | zero => simpa [precision] using hc
  | succ r ih =>
    have H := lift_projected_by_nine p n h (fun i => precision (n i) (s i) r)
      (fun i => precision (n i) (s i) (r+1)) hp (fun i => precision_mono _ _ _ (hs i))
      (fun i => precision_le _ _ _ (hs i)) (fun i => precision_step (hs i) (hr i) r)
      (P^(9^r)) (inv_closed_power P hP _) ih
    rw [←pow_mul] at H
    rw [pow_succ (9:ℕ) r]
    exact H

theorem project_self {ι : Type*} (p n : ι→ℕ) (u : ProductGroup p n) :
    project p (fun i => le_refl (n i)) u=u := by
  funext i
  apply Subtype.ext
  ext a b
  change ZMod.castHom (dvd_refl (p i^n i)) (ZMod (p i^n i)) ((u i).val a b)=(u i).val a b
  rw [ZMod.castHom_self]
  rfl

/-- Full synchronized kernel coverage in the original product of special
linear groups. If `nᵢ ≤ C sᵢ` at all active coordinates, the same word
length `9^(6C)` covers the whole product kernel, with no dependence on the
number of active or fixed coordinates. -/
theorem full_kernel_cover {ι : Type*} (p n h s : ι→ℕ) (hp : ∀i,0<p i) (hs : ∀i,s i≤n i)
    (hr : ∀i,Ready (p i) (h i) (s i) (n i)) (C : ℕ) (hC : ∀i,s i≠n i → n i≤C*s i)
    (P : Set (ProductGroup p n)) (hP : P⁻¹=P) (hc : coversAt p n h s hs P)
    (u : ProductGroup p n) (hu : ∀ i, depth (p i : ZMod (p i^n i)) (h i) (u i)) :
    u ∈ P^(9^(6*C)) := by
  have heq : (fun i => precision (n i) (s i) (6*C))=n := by
    funext i
    by_cases he : s i=n i
    · apply le_antisymm (precision_le _ _ _ (hs i))
      exact he.ge.trans (initial_le_precision _ _ _ (hs i))
    · exact precision_full (hs i) (hr i) (hC i he)
  have H := iterate_cover p n h s hp hs hr P hP hc (6*C)
  have transfer {t t' : ι→ℕ} (e : t=t') (ht : ∀i,t i≤n i) (ht' : ∀i,t' i≤n i) :
      coversAt p n h t ht (P^(9^(6*C))) → coversAt p n h t' ht' (P^(9^(6*C))) := by
    subst t'
    exact id
  have H' := transfer heq _ (fun i => le_refl (n i)) H
  obtain ⟨v,hv,he⟩ := H' u hu
  rw [project_self] at he
  exact he ▸ hv

end
end Dedekind.DeepLift
