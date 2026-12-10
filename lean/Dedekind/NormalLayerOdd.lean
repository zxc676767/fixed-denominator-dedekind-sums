import Dedekind.DeepLiftCRT
import Dedekind.PrimeConductorReduction

/-! # Advancing from any full odd-prime level of depth at least two -/

open scoped Pointwise Classical
namespace Dedekind.NormalLayer
open DeepLift

private def single (p m : ℕ) : Local p m→*ProductGroup (fun _ : Unit => p) (fun _ => m) where
  toFun g _ := g
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem depth_zero {p m : ℕ} (u : Local p m) : depth (p:ZMod (p^m)) 0 u := by
  refine ⟨u.val-1,?_⟩
  simp only [_root_.pow_zero,one_smul]
  abel

private theorem advance {p e m : ℕ} (hp : p.Prime) (ho : p≠2) (hm : 2 ≤ m) (he : m+1≤e)
    (P : Set (Local p e)) (hs : P⁻¹=P)
    (onto : ∀ x : Local p m,∃ z∈P,localRed p (by omega : m≤e) z=x) (u : Local p (m+1)) :
    ∃ z∈P^9,localRed p he z=u := by
  let ps := fun _ : Unit => p
  let S := single p e '' P
  have hS : S⁻¹=S := by change (_ '' P)⁻¹=_; rw [←Set.image_inv,hs]
  have hc : coversAt ps (fun _ => e) (fun _ => 0) (fun _ => m) (fun _ => (Nat.le_succ m).trans he) S := by
    intro y _
    obtain ⟨z,hz,hred⟩ := onto (y ())
    refine ⟨single p e z,⟨z,hz,rfl⟩,?_⟩
    funext i
    cases i
    exact hred
  have hstep : Step p 0 m (m+1) := by
    simpa only [min_eq_left (show m+1 ≤ m+m/2 by omega)] using
      (odd_step (p:=p) (h:=0) (m:=m) (n:=m+1) hp ho (Nat.zero_le _))
  have h := lift_projected_by_nine ps (fun _ => e) (fun _ => 0) (fun _ => m)
    (fun _ => m+1) (fun _ => hp.pos) (fun _ => Nat.le_succ m) (fun _ => he) (fun _ => hstep)
    S (fun z hz => hS ▸ (show z⁻¹∈S⁻¹ by simpa using hz)) hc (single p (m+1) u) (fun _ => depth_zero u)
  obtain ⟨v,hv,hz⟩ := h
  change v∈(single p e '' P)^9 at hv
  rw [←Set.image_pow] at hv
  obtain ⟨z,hw,rfl⟩ := hv
  exact ⟨z,hw,congrFun hz ()⟩

/-- Full coverage at depth two propagates to any higher depth in a
number of words depending only on that depth. -/
theorem from_square {p e : ℕ} (hp : p.Prime) (ho : p≠2) (he : 2≤e)
    (P : Set (Local p e)) (hs : P⁻¹=P) {N : ℕ}
    (onto : ∀ x : Local p 2,∃ z∈P^N,localRed p he z=x) (u : Local p e) :
    u∈P^(N*9^(e-2)) := by
  have aux (j : ℕ) (hj : j+2≤e) :
      ∀ x : Local p (j+2),∃ z∈P^(N*9^j),localRed p hj z=x := by
    induction j with
    | zero => simpa only [zero_add,_root_.pow_zero,mul_one] using onto
    | succ j ih =>
      intro x
      have hv : (P^(N*9^j))⁻¹=P^(N*9^j) := by rw [←inv_pow,hs]
      have h := advance hp ho (show 2≤j+2 by omega) (by omega : j+2+1≤e) (P^(N*9^j)) hv (ih (by omega)) x
      simpa only [←pow_mul,pow_succ (9:ℕ) j,mul_assoc] using h
  have aux' (m : ℕ) (hm : m=e) (h : ∀ x : Local p m,∃ z∈P^(N*9^(e-2)),localRed p hm.le z=x) :
      u∈P^(N*9^(e-2)) := by
    subst m
    obtain ⟨z,hz,heq⟩ := h u
    exact ((PrimeConductorReduction.reduction_self z).symm.trans heq) ▸ hz
  exact aux' _ (by omega : e-2+2=e) (aux (e-2) (by omega))

end Dedekind.NormalLayer
