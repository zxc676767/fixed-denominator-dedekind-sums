import Dedekind.SpectralShortWalk

/-! # Transferring the energy of the actual short walk to a multiple of its modulus -/

open Finset Filter
open scoped Classical Topology

namespace Dedekind.MixedWalk

open Nonsplit (SL)
open WeightedBSG (l2)
open CoarseWalk (empirical shortWalk shears)
open ProjectedWalk (push doubles)

noncomputable section

/-- Merging nonnegative weights in fibers only increases their counting ℓ² norm. -/
theorem l2_le_push {G K : Type*} [Group G] [Fintype G] [Group K] [Fintype K]
    (φ : G →* K) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) : l2 f ≤ l2 (push φ f) := by
  have hpoint (x : G) : f x ≤ push φ f (φ x) :=
    single_le_sum (fun y _ => hf y) (mem_filter.mpr ⟨mem_univ x,rfl⟩)
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ x, f x * push φ f (φ x) := sum_le_sum (fun x _ => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (hpoint x) (hf x))
    _ = _ := by simpa only [pow_two] using (ProjectedWalk.push_test φ f (push φ f)).symm

theorem push_empirical {I G K : Type*} [Fintype I] [Group G] [Fintype G]
    [Group K] [Fintype K] (φ : G →* K) (f : I → G) :
    push φ (empirical f) = empirical (fun x => φ (f x)) := by
  have ht (v : K → ℝ) : (∑ z, push φ (empirical f) z * v z) =
      ∑ z, empirical (fun x => φ (f x)) z * v z := by
    rw [ProjectedWalk.push_test,CoarseWalk.empirical_test,CoarseWalk.empirical_test]
  funext y
  simpa using ht (fun z => if z=y then 1 else 0)

private theorem reduce_shears {N M : ℕ} (h : N ∣ M) (a b c : ZMod M) :
    DenseGroup.reduction h (shears (a,b,c)) = shears (ZMod.castHom h (ZMod N) a,
      ZMod.castHom h (ZMod N) b,ZMod.castHom h (ZMod N) c) := by
  apply Subtype.ext
  change (ZMod.castHom h (ZMod N)).mapMatrix (CoarseLayer.shearProduct (a,b,c)) = _
  change _ = CoarseLayer.shearProduct (_,_,_)
  rw [CoarseLayer.shearProduct_entries,CoarseLayer.shearProduct_entries]
  ext i j
  let e := ZMod.castHom h (ZMod N)
  fin_cases i <;> fin_cases j
  · change e (1+a*b) = 1+e a*e b
    rw [map_add,map_one,map_mul]
  · change e (a+c+a*b*c) = e a+e c+e a*e b*e c
    rw [map_add,map_add,map_mul,map_mul]
  · rfl
  · change e (1+b*c) = 1+e b*e c
    rw [map_add,map_one,map_mul]

/-- The four integer parameters are unchanged under every modulus reduction. -/
theorem reduce_walk {N M : ℕ} (h : N ∣ M) (H : ℕ) (x : CoarseWalk.Triple H × ZMod H) :
    DenseGroup.reduction h (shortWalk H M x) = shortWalk H N x := by
  simp only [shortWalk,reduce_shears,map_neg,map_sub,map_natCast]

/-- Domination at every doubling level, with the same shift length and depth. -/
theorem l2_lift {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M) (H k : ℕ) [NeZero H] :
    l2 (doubles (empirical (shortWalk H M)) k) ≤ l2 (doubles (empirical (shortWalk H N)) k) := by
  have hh (g : SL M) : 0 ≤ empirical (shortWalk H M) g := by unfold empirical; positivity
  have hp := (ProjectedWalk.doubles_probability hh (CoarseWalk.empirical_total _) k).1
  have he := l2_le_push (DenseGroup.reduction h) _ hp
  simpa only [ProjectedWalk.push_doubles,push_empirical,reduce_walk] using he

/-- A single doubling depth applies to every multiple of `7^n` at each sufficiently
large `n`. The norm is with respect to counting measure on the full group. -/
theorem eventual_flattening_multiples (L : ℕ) (hL : 0 < L) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, [NeZero M] → 7^n ∣ M →
      l2 (doubles (empirical (shortWalk (7^(n/L)) M)) k) ≤ ((7:ℝ)^n)^(-(3/2:ℝ)+ζ) := by
  obtain ⟨k,hk⟩ := PrimePowerFlattening.eventual_flattening L hL ζ hζ
  refine ⟨k, ?_⟩
  filter_upwards [hk] with n hn
  intro M _ h
  exact (l2_lift h (7^(n/L)) k).trans hn

end
end Dedekind.MixedWalk
