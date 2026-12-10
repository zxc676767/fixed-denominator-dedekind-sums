import Dedekind.DeepLiftCRT
import Dedekind.SquarefreeBlockPartition

/-! # Integral coarse depths for smooth, unrestricted prime-power factors -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.SmoothDepth
noncomputable section

/-- Shallow factors retain their full exponent. All deep factors retain
the same fixed fraction up to an integer part. -/
def cut (L e : ℕ) := if 8*L≤e then e/L else e

def good (L e h : ℕ) : Prop := cut L e=e ∨ h≤cut L e/4

theorem cut_le (L e : ℕ) : cut L e≤e := by
  unfold cut; split <;> first | exact Nat.div_le_self .. | exact le_rfl

theorem cut_cases {L : ℕ} (hL : 0<L) (e : ℕ) :
    cut L e=e ∨ (8≤cut L e ∧ e/L≤cut L e) := by
  unfold cut
  split
  · rename_i h
    exact Or.inr ⟨(Nat.le_div_iff_mul_le hL).mpr h,le_rfl⟩
  · exact Or.inl rfl

theorem full_le (L e : ℕ) (hL : 0<L) : e≤(2*L)*cut L e := by
  rcases cut_cases hL e with he|⟨h8,hdiv⟩
  · rw [he]; exact Nat.le_mul_of_pos_left e (by positivity)
  · have ht : e<(cut L e+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    calc
      _ ≤ (cut L e+1)*L := ht.le
      _ ≤ (cut L e+cut L e)*L := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem bad_le (L e h : ℕ) (hL : 0<L) (hg : ¬good L e h) : e≤8*L*h := by
  have hn : ¬h≤cut L e/4 := fun hle => hg (Or.inr hle)
  have hc : cut L e≤4*h := by omega
  calc
    _ ≤ (2*L)*cut L e := full_le L e hL
    _ ≤ (2*L)*(4*h) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

variable {ι : Type*} [Fintype ι]

/-- Even if an entire unbounded prime power must be discarded, its cost is
charged to the actual bad level itself, with exponent independent of q. -/
theorem discarded_product (L : ℕ) (hL : 0<L) (p n h : ι→ℕ) (hp : ∀i,0<p i) :
    (∏ i∈univ.filter (fun i => ¬good L (n i) (h i)),p i^n i)≤
      (∏ i,p i^h i)^(8*L) := by
  rw [prod_filter,←Finset.prod_pow]
  apply prod_le_prod'
  intro i _
  by_cases hg : good L (n i) (h i)
  · simp only [if_neg (not_not_intro hg)]
    exact pow_pos (pow_pos (hp i) _) _
  · simp only [if_pos hg,←pow_mul]
    apply Nat.pow_le_pow_right (hp i)
    simpa only [Nat.mul_comm (h i) (8*L)] using bad_le L (n i) (h i) hL hg

/-- A single deep block is small enough for every two-block projection. -/
def deep (L : ℕ) (p n : ι→ℕ) : ℕ := ∏ i∈univ.filter (fun i => 8*L≤n i),p i^(n i/L)

theorem deep_power_le (L : ℕ) (p n : ι→ℕ) (hp : ∀i,0<p i) :
    (deep L p n)^L≤∏ i,p i^n i := by
  unfold deep
  rw [←Finset.prod_pow,prod_filter]
  apply prod_le_prod'
  intro i _
  by_cases he : 8*L≤n i
  · rw [if_pos he,←pow_mul]
    exact Nat.pow_le_pow_right (hp i) (Nat.div_mul_le_self ..)
  · rw [if_neg he]
    exact pow_pos (hp i) _

theorem deep_fourth_le {L H : ℕ} (hL : 0<L) (p n : ι→ℕ) (hp : ∀i,0<p i)
    (hsize : (∏ i,p i^n i)^4≤H^L) : (deep L p n)^4≤H := by
  apply (Nat.pow_le_pow_iff_left hL.ne').mp
  calc
    ((deep L p n)^4)^L = ((deep L p n)^L)^4 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 4 L]
    _ ≤ (∏ i,p i^n i)^4 := Nat.pow_le_pow_left (deep_power_le L p n hp) _
    _ ≤ _ := hsize

theorem shallow_fourth_le {L H p n : ℕ} (hp : 0<p) (hsmooth : p^(32*L)≤H)
    (hshallow : ¬8*L≤n) : (p^n)^4≤H := by
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right hp (by omega)).trans hsmooth

end
end Dedekind.SmoothDepth
