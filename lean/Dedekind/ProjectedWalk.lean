import Dedekind.WeightedBSGReduction

/-! # Projection, convolution, and the size of a projected heavy set -/

open Finset
open scoped Classical

namespace Dedekind.ProjectedWalk

open WeightedBSG

noncomputable section

variable {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]

def push (φ : G →* H) (f : G → ℝ) (y : H) : ℝ :=
  ∑ x ∈ univ.filter (fun x => φ x = y), f x

theorem push_test (φ : G →* H) (f : G → ℝ) (v : H → ℝ) :
    (∑ y, push φ f y*v y) = ∑ x, f x*v (φ x) := by
  unfold push
  simp_rw [sum_mul]
  have he (y : H) : (∑ x ∈ univ.filter (fun x => φ x = y), f x*v y) =
      ∑ x ∈ univ.filter (fun x => φ x = y), f x*v (φ x) := by
    exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  simp_rw [he]
  exact sum_fiberwise_of_maps_to (fun x _ => mem_univ (φ x)) _

theorem conv_test (f g v : G → ℝ) :
    (∑ z, conv f g z*v z) = ∑ x, f x*∑ y, g y*v (x*y) := by
  unfold conv
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  have he := Equiv.sum_comp (Equiv.mulLeft x) (fun z => f x*g (x⁻¹*z)*v z)
  simpa [mul_assoc] using he.symm

/-- Exact pushforward for arbitrary finite group homomorphisms and even signed weights. -/
theorem push_conv (φ : G →* H) (f g : G → ℝ) :
    push φ (conv f g) = conv (push φ f) (push φ g) := by
  have ht (v : H → ℝ) : (∑ z, push φ (conv f g) z*v z) =
      ∑ z, conv (push φ f) (push φ g) z*v z := by
    rw [push_test, conv_test, conv_test, push_test]
    apply sum_congr rfl
    intro x _
    congr 1
    rw [push_test]
    simp only [map_mul]
  funext y
  simpa using ht (fun z => if z = y then 1 else 0)

theorem conv_total (f g : G → ℝ) :
    (∑ x, conv f g x) = (∑ x, f x)*(∑ x, g x) := by
  simpa [sum_mul] using conv_test f g (fun _ => 1)

def doubles (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | k+1 => conv (doubles f k) (doubles f k)

theorem push_doubles (φ : G →* H) (f : G → ℝ) (k : ℕ) :
    push φ (doubles f k) = doubles (push φ f) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [doubles, push_conv, ih, doubles]

theorem doubles_probability {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : ∑ x, f x = 1) (k : ℕ) :
    (∀ x, 0 ≤ doubles f k x) ∧ ∑ x, doubles f k x = 1 := by
  induction k with
  | zero => exact ⟨hf,hs⟩
  | succ k ih =>
    exact ⟨fun z => sum_nonneg (fun x _ => mul_nonneg (ih.1 x) (ih.1 (x⁻¹*z))),
      (conv_total _ _).trans (by rw [ih.2,one_mul])⟩

theorem doubles_l2_le {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : ∑ x, f x = 1) (k : ℕ) :
    l2 (doubles f k) ≤ l2 f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := doubles_probability hf hs k
    exact ((young_left (doubles f k) (doubles f k) h.1).trans_eq (by rw [h.2,one_mul])).trans ih

/-- A heavy set forces a large projection, measured in the counting convention
used by the flattening estimate. This uses no independence of the coordinates. -/
theorem mass_sq_le_projected_card (φ : G →* H) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (A : Finset G) : (∑ a ∈ A, f a)^2 ≤ ((A.image φ).card : ℝ)*(l2 (push φ f))^2 := by
  let B := A.image φ
  have he : (∑ y ∈ B, push φ f y) = ∑ x ∈ univ.filter (fun x => φ x ∈ B), f x := by
    have ht := push_test φ f (fun y => if y ∈ B then 1 else 0)
    simpa [mul_ite,← Finset.sum_filter] using ht
  have hs : (∑ a ∈ A, f a) ≤ ∑ y ∈ B, push φ f y := by
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg (fun a ha => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ ha⟩)
    exact fun a _ _ => hf a
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ : H => (1:ℝ)) (push φ f)
  calc
    _ ≤ (∑ y ∈ B, push φ f y)^2 := pow_le_pow_left₀ (sum_nonneg (fun a _ => hf a)) hs _
    _ ≤ (B.card:ℝ)*(∑ y ∈ B, (push φ f y)^2) := by simpa using hcs
    _ ≤ _ := by
      rw [l2_sq]
      exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)

/-- A single density bound on the coarse law controls the image of any heavy
set at all subsequent doubling times. -/
theorem mass_sq_le_initial_projection (φ : G →* H) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ∑ x, f x = 1) (k : ℕ) (A : Finset G) :
    (∑ a ∈ A, doubles f k a)^2 ≤ ((A.image φ).card:ℝ)*(l2 (push φ f))^2 := by
  have h := mass_sq_le_projected_card φ (doubles_probability hf hs k).1 A
  rw [push_doubles] at h
  have hp : ∀ y, 0 ≤ push φ f y := fun _ => sum_nonneg (fun x _ => hf x)
  have ht : ∑ y, push φ f y = 1 := by simpa [hs] using push_test φ f (fun _ => 1)
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (l2_nonneg _) (doubles_l2_le hp ht k) _) (Nat.cast_nonneg _))

omit [Group G] in
theorem l2_le_one {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : ∑ x, f x = 1) : l2 f ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [l2_sq,one_pow,←hs]
  apply sum_le_sum
  intro x _
  have hx : f x ≤ 1 := hs ▸ single_le_sum (fun y _ => hf y) (mem_univ x)
  rw [sq]
  exact mul_le_of_le_one_right (hf x) hx

/-- A power-scale drop while the walk is above its target gives a bounded
number of doublings. Once the target is reached, convolution preserves it. -/
theorem doubling_exponent {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : ∑ x, f x = 1)
    (q δ β : ℝ) (hq : 1 ≤ q) (k : ℕ) (hk : β ≤ (k:ℝ)*δ)
    (hstep : ∀ i < k, q^(-β) < l2 (doubles f i) →
      l2 (doubles f (i+1)) ≤ q^(-δ)*l2 (doubles f i)) :
    l2 (doubles f k) ≤ q^(-β) := by
  have hpos : 0 < q := zero_lt_one.trans_le hq
  have hh (n : ℕ) (hn : n ≤ k) :
      l2 (doubles f n) ≤ q^(-β) ∨ l2 (doubles f n) ≤ (q^(-δ))^n := by
    induction n with
    | zero => exact Or.inr (by simpa [doubles] using l2_le_one hf hs)
    | succ n ih =>
      have hind := ih (by omega)
      by_cases hlow : l2 (doubles f n) ≤ q^(-β)
      · left
        have h := doubles_probability hf hs n
        exact ((young_left _ _ h.1).trans_eq (by rw [h.2,one_mul])).trans hlow
      · right
        calc
          _ ≤ q^(-δ)*l2 (doubles f n) := hstep n (by omega) (lt_of_not_ge hlow)
          _ ≤ q^(-δ)*(q^(-δ))^n := mul_le_mul_of_nonneg_left (hind.resolve_left hlow) (by positivity)
          _ = _ := (pow_succ' _ _).symm
  rcases hh k le_rfl with h|h
  · exact h
  · apply h.trans
    rw [← Real.rpow_natCast (q^(-δ)) k, ← Real.rpow_mul hpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

end
end Dedekind.ProjectedWalk
