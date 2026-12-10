import Dedekind.MixedWalkProjection
import Dedekind.DenseGroup

/-! # Coarse two-block energy for arbitrary lengths of the true short walk -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk shears Triple)
open WeightedBSG (l2)
open ProjectedWalk (doubles)

noncomputable section

private theorem recover {H d : ℕ} [NeZero H] [NeZero d] {i j : ZMod H}
    (hr : (i.val:ZMod d)=(j.val:ZMod d)) (hb : i.val/d=j.val/d) : i=j := by
  apply ZMod.val_injective H
  have hm : i.val%d=j.val%d := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hr
  have hi := Nat.mod_add_div i.val d
  rw [hm,hb] at hi
  exact hi.symm.trans (Nat.mod_add_div j.val d)

/-- Three coarse remainders and their block numbers determine the three
free inputs after fixing the subtracted middle parameter. -/
theorem fiber_le (H d : ℕ) [NeZero H] [NeZero d] (g : SL d) :
    Nat.card {s : Triple H × ZMod H // shortWalk H d s=g} ≤
      H * Nat.card {z : Triple d // shears z=g} * (H/d+1)^3 := by
  let A := {s : Triple H × ZMod H // shortWalk H d s=g}
  let B := {z : Triple d // shears z=g}
  let R := H/d+1
  let block (i : ZMod H) : Fin R := ⟨i.val/d,Nat.lt_succ_of_le (Nat.div_le_div_right i.val_lt.le)⟩
  let enc (s : A) : ZMod H × B × Fin R × Fin R × Fin R :=
    (s.val.1.2.1,⟨(-(s.val.1.1.val:ZMod d),s.val.2.val-(s.val.1.2.1.val:ZMod d),s.val.1.2.2.val),s.property⟩,
      block s.val.1.1,block s.val.2,block s.val.1.2.2)
  have hinj : Function.Injective enc := by
    intro s t h
    let X := ZMod H × B × Fin R × Fin R × Fin R
    have hu : s.val.1.2.1=t.val.1.2.1 := congrArg (fun u : X => u.1) h
    have ha := congrArg (fun u : X => u.2.1.val.1) h
    have hb := congrArg (fun u : X => u.2.1.val.2.1) h
    have hc := congrArg (fun u : X => u.2.1.val.2.2) h
    have hz : (s.val.2.val:ZMod d)=(t.val.2.val:ZMod d) := by
      change (s.val.2.val:ZMod d)-s.val.1.2.1.val=t.val.2.val-t.val.1.2.1.val at hb
      rw [hu] at hb; exact sub_left_inj.mp hb
    exact Subtype.ext (Prod.ext (Prod.ext
      (recover (neg_inj.mp ha) (congrArg (fun u : X => u.2.2.1.val) h))
      (Prod.ext hu (recover hc (congrArg (fun u : X => u.2.2.2.2.val) h))))
      (recover hz (congrArg (fun u : X => u.2.2.2.1.val) h)))
  calc
    _ ≤ Nat.card (ZMod H × B × Fin R × Fin R × Fin R) := Nat.card_le_card_of_injective enc hinj
    _ = _ := by simp only [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card (α:=ZMod H),ZMod.card]; dsimp [R,B]; ring

/-- For `d ≤ H` the complete shear law dominates the true projected law
pointwise up to eight. This does not require `d` to divide `H`. -/
theorem empirical_domination (H d : ℕ) [NeZero H] [NeZero d] (hd : d≤H) (g : SL d) :
    empirical (shortWalk H d) g ≤ 8*empirical (shears (N:=d)) g := by
  let A := Nat.card {s : Triple H × ZMod H // shortWalk H d s=g}
  let B := Nat.card {z : Triple d // shears z=g}
  have hA := fiber_le H d g
  have hD : (H/d+1)*d≤2*H := by
    rw [Nat.add_mul,one_mul]; have hh := Nat.div_mul_le_self H d; omega
  have hh : A*d^3≤8*B*H^4 := calc
    _ ≤ (H*B*(H/d+1)^3)*d^3 := Nat.mul_le_mul_right _ hA
    _ = (H*B)*((H/d+1)*d)^3 := by ring
    _ ≤ (H*B)*(2*H)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 3)
    _ = _ := by ring
  have he {I Y : Type} [Fintype I] [Fintype Y] (f : I → Y) (y : Y) :
      empirical f y = ((Nat.card {i : I // f i=y}):ℝ)/Fintype.card I := by
    simp [empirical,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [he (shortWalk H d) g,he (shears (N:=d)) g]
  simp only [Triple,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  change (A:ℝ)/(((H:ℝ)*(H*H))*H) ≤ 8*((B:ℝ)/(d*(d*d)))
  have hHp : (0:ℝ)<H := Nat.cast_pos.mpr (NeZero.pos H)
  have hdp : (0:ℝ)<d := Nat.cast_pos.mpr (NeZero.pos d)
  have hh' : (A:ℝ)*(d:ℝ)^3≤8*(B:ℝ)*(H:ℝ)^4 := by exact_mod_cast hh
  field_simp
  nlinarith only [hh']

theorem coarse_l2_sq (H d : ℕ) [NeZero H] [NeZero d] (hd : d≤H) :
    (l2 (empirical (shortWalk H d)))^2 ≤ 64*((d.divisors.card:ℝ)/(d:ℝ)^3) := by
  have hb : l2 (empirical (shortWalk H d)) ≤ 8*l2 (empirical (shears (N:=d))) := by
    have h := WeightedBSG.l2_mono (f:=empirical (shortWalk H d)) (fun _ => by unfold empirical; positivity)
      (empirical_domination H d hd)
    simpa only [WeightedBSG.l2_const_mul 8 (by norm_num)] using h
  apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2).trans
  rw [mul_pow]; norm_num
  exact CoarseWalk.shear_l2_le (N:=d)

theorem heavy_projection {M d : ℕ} [NeZero M] [NeZero d] (h : d∣M) (H k : ℕ) [NeZero H] (hd : d≤H)
    (A : Finset (SL M)) (g : SL M) :
    (∑ x ∈ ({g}*A : Finset _), doubles (empirical (shortWalk H M)) k x)^2 ≤
      ((A.image (DenseGroup.reduction h)).card:ℝ)*(64*((d.divisors.card:ℝ)/(d:ℝ)^3)) := by
  let π := DenseGroup.reduction h
  have hp := ProjectedWalk.mass_sq_le_initial_projection π (f:=empirical (shortWalk H M))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) k ({g}*A)
  simp only [Finset.image_mul,Finset.image_singleton,Finset.card_singleton_mul,MixedWalk.push_empirical,
    π,MixedWalk.reduce_walk] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (coarse_l2_sq H d hd) (Nat.cast_nonneg _))

end
end Dedekind.BlockGrowth
