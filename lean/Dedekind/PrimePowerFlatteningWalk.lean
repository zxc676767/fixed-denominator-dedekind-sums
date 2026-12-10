import Dedekind.CoarseWalk
import Dedekind.DeepLiftCRT

/-! # Symmetry of the short walk and lifting at a single prime power -/

open scoped Pointwise Classical

namespace Dedekind.PrimePowerFlattening

open Nonsplit (SL)
open WeightedBSG (conv)
open ProjectedWalk (doubles)
open CoarseWalk (empirical shortWalk)

noncomputable section

private def reverseSample (N : ℕ) : CoarseWalk.Triple N × ZMod N ≃ CoarseWalk.Triple N × ZMod N where
  toFun s := ((s.1.2.2,s.2,s.1.1),s.1.2.1)
  invFun s := ((s.1.2.2,s.2,s.1.1),s.1.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reverse_walk (N M : ℕ) (s : CoarseWalk.Triple N × ZMod N) :
    shortWalk N M (reverseSample N s) = (shortWalk N M s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change CoarseLayer.shearProduct (_,_,_) * CoarseLayer.shearProduct (_,_,_) = 1
  simp only [CoarseLayer.shearProduct_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reverseSample,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem short_walk_symmetric {N M : ℕ} [NeZero N] [NeZero M] (g : SL M) :
    empirical (shortWalk N M) g⁻¹ = empirical (shortWalk N M) g := by
  unfold empirical
  congr 2
  apply Finset.card_equiv (reverseSample N)
  intro u
  simp [reverse_walk,inv_eq_iff_eq_inv]

theorem doubles_symmetric {G : Type*} [Group G] [Fintype G] {f : G → ℝ}
    (hf : ∀ g, f g⁻¹ = f g) (k : ℕ) (g : G) :
    doubles f k g⁻¹ = doubles f k g := by
  induction k generalizing g with
  | zero => exact hf g
  | succ k ih =>
    change (∑ x, doubles f k x*doubles f k (x⁻¹*g⁻¹)) =
      ∑ y, doubles f k y*doubles f k (y⁻¹*g)
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro x
    rw [show x⁻¹*g⁻¹=(g*x)⁻¹ by simp, ih]
    simp [ih,mul_comm]

/-- The synchronized congruence lifting theorem on one actual prime power. -/
theorem lift_single {p n s h L : ℕ} (hp : p.Prime) (hs : s ≤ n) (hh : h ≤ s) (hL : 0<L)
    (hReady : s=n ∨ 8≤s ∧ h≤s/4 ∧ n/L≤s)
    (P : Set (SL (p^n))) (hP : P⁻¹=P)
    (hc : (DenseGroup.reduction (pow_dvd_pow p hh)).ker.carrier ⊆
      DenseGroup.reduction (pow_dvd_pow p hs) '' P) :
    (DenseGroup.reduction (pow_dvd_pow p (hh.trans hs))).ker.carrier ⊆ P^(9^(12*L)) := by
  let diag : SL (p^n) →* (Unit → SL (p^n)) :=
    { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let Q := diag '' P
  have hQ : Q⁻¹=Q := by change (diag '' P)⁻¹=diag '' P; rw [←Set.image_inv,hP]
  have cover : DeepLift.coversAt (ι:=Unit) (fun _ => p) (fun _ => n) (fun _ => h)
      (fun _ => s) (fun _ => hs) Q := by
    intro t ht
    obtain ⟨y,hy,he⟩ := hc ((DeepLift.depth_iff_reduction_one p hp.pos hh _).mp (ht ()))
    refine ⟨diag y,⟨y,hy,rfl⟩,?_⟩
    funext i
    cases i
    exact he
  have hr : DeepLift.Ready p h s n := by
    rcases hReady with he | ⟨h8,h4,_⟩
    · exact Or.inl he
    · exact Or.inr ⟨hp,h8,by omega⟩
  have hf (hne : s≠n) : n≤(2*L)*s := by
    obtain ⟨h8,_,hfrac⟩ := hReady.resolve_left hne
    have hlim : n<(s+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    calc
      _ ≤ (s+1)*L := hlim.le
      _ ≤ (s+s)*L := Nat.mul_le_mul_right L (by omega)
      _ = _ := by ring
  intro x hx
  have hd := (DeepLift.depth_iff_reduction_one p hp.pos (hh.trans hs) x).mpr hx
  have H := DeepLift.full_kernel_cover (ι:=Unit) (fun _ => p) (fun _ => n) (fun _ => h)
    (fun _ => s) (fun _ => hp.pos) (fun _ => hs) (fun _ => hr) (2*L) (fun _ => hf)
    Q hQ cover (diag x) (fun _ => hd)
  change diag x ∈ (diag '' P)^(9^(6*(2*L))) at H
  rw [←Set.image_pow,show 6*(2*L)=12*L by ring] at H
  obtain ⟨y,hy,he⟩ := H
  exact (show y=x from congrFun he ()) ▸ hy

end
end Dedekind.PrimePowerFlattening
