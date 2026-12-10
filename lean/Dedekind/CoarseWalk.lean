import Dedekind.ProjectedWalk
import Dedekind.CoarseLayer
import Dedekind.DenseGroupElimination

/-! # The projected energy of the short-translation walk on the actual matrix group -/

open Finset
open scoped Classical

namespace Dedekind.CoarseWalk

open Nonsplit (SL)
open WeightedBSG (l2)
open ProjectedWalk

noncomputable section

variable {I Y : Type*} [Fintype I] [Fintype Y]

def empirical (f : I → Y) (y : Y) : ℝ :=
  ((univ.filter (fun i => f i=y)).card:ℝ)/Fintype.card I

theorem empirical_test (f : I → Y) (v : Y → ℝ) :
    (∑ y, empirical f y*v y) = (∑ i, v (f i))/Fintype.card I := by
  simp only [empirical,div_mul_eq_mul_div,Finset.sum_div]
  rw [←Finset.sum_div, ←Finset.sum_div]
  congr 1
  rw [←sum_fiberwise_of_maps_to (fun i _ => mem_univ (f i)) (fun i => v (f i))]
  apply sum_congr rfl
  intro y _
  have he : (∑ i ∈ univ.filter (fun i => f i=y), v (f i)) =
      ∑ _i ∈ univ.filter (fun i => f i=y), v y :=
    sum_congr rfl (fun i h => congrArg v (mem_filter.mp h).2)
  rw [he,sum_const,nsmul_eq_mul]

theorem empirical_total [Nonempty I] (f : I → Y) : ∑ y, empirical f y = 1 := by
  simpa using empirical_test f (fun _ => 1)

abbrev Triple (N : ℕ) := ZMod N × ZMod N × ZMod N

def shears {N : ℕ} (u : Triple N) : SL N :=
  ⟨CoarseLayer.shearProduct u,CoarseLayer.shearProduct_det u.1 u.2.1 u.2.2⟩

theorem matrix_group_energy {N : ℕ} [NeZero N] :
    (∑ g : SL N, (Nat.card {t : Triple N // shears t = g})^2) =
      ∑ M : Matrix (Fin 2) (Fin 2) (ZMod N), (Nat.card {t : Triple N // CoarseLayer.shearProduct t=M})^2 := by
  rw [CoarseLayer.sum_squared_fibers,CoarseLayer.sum_squared_fibers]
  apply sum_congr rfl
  intro t _
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff))

theorem shear_l2_le {N : ℕ} [NeZero N] :
    (l2 (empirical (shears (N:=N))))^2 ≤ (N.divisors.card:ℝ)/(N:ℝ)^3 := by
  have hN := (Nat.pos_of_ne_zero (NeZero.ne N))
  have hpos : 0 < (N:ℝ)^6 := by positivity
  have hI : (Fintype.card (Triple N):ℝ) = (N:ℝ)^3 := by
    simp only [Triple,Fintype.card_prod,ZMod.card,Nat.cast_mul]; ring
  have he : (l2 (empirical (shears (N:=N))))^2 =
      ((∑ g : SL N, (Nat.card {t : Triple N // shears t=g})^2 : ℕ):ℝ)/(N:ℝ)^6 := by
    rw [WeightedBSG.l2_sq, Nat.cast_sum, Finset.sum_div]
    apply sum_congr rfl
    intro g _
    simp only [empirical,hI, Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.cast_pow,div_pow]
    ring
  rw [he,matrix_group_energy]
  calc
    _ ≤ (((N^3*N.divisors.card : ℕ):ℝ))/(N:ℝ)^6 :=
      div_le_div_of_nonneg_right (by exact_mod_cast CoarseLayer.shear_energy_le_tau N) hpos.le
    _ = _ := by push_cast; field_simp

/-- An independent four-parameter short walk. The middle shear is the
difference of two independent short translation parameters. -/
def shortWalk (N M : ℕ) (s : Triple N × ZMod N) : SL M :=
  shears (-(s.1.1.val : ZMod M), (s.2.val : ZMod M)-(s.1.2.1.val : ZMod M),
    (s.1.2.2.val : ZMod M))

private theorem reduce_shears {N M : ℕ} (h : N ∣ M) (a b c : ZMod M) :
    DenseGroup.reduction h (shears (a,b,c)) = shears (ZMod.castHom h (ZMod N) a,
      ZMod.castHom h (ZMod N) b,ZMod.castHom h (ZMod N) c) := by
  apply Subtype.ext
  change (ZMod.castHom h (ZMod N)).mapMatrix (CoarseLayer.shearProduct (a,b,c)) = _
  change _ = CoarseLayer.shearProduct (_,_,_)
  rw [CoarseLayer.shearProduct_entries, CoarseLayer.shearProduct_entries]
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

private def reparametrize (N : ℕ) : Triple N × ZMod N ≃ Triple N × ZMod N where
  toFun s := ((-s.1.1,s.2-s.1.2.1,s.1.2.2),s.2)
  invFun s := ((-s.1.1,s.2-s.1.2.1,s.1.2.2),s.2)
  left_inv s := by simp
  right_inv s := by simp

theorem projected_short_law {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M) :
    push (DenseGroup.reduction h) (empirical (shortWalk N M)) = empirical (shears (N:=N)) := by
  have he (s : Triple N × ZMod N) :
      DenseGroup.reduction h (shortWalk N M s) = shears ((reparametrize N s).1) := by
    rw [shortWalk,reduce_shears]
    simp only [map_neg,map_sub,map_natCast,ZMod.natCast_zmod_val]
    rfl
  have ht (v : SL N → ℝ) : (∑ g, push (DenseGroup.reduction h) (empirical (shortWalk N M)) g*v g) =
      ∑ g, empirical (shears (N:=N)) g*v g := by
    rw [push_test,empirical_test,empirical_test]
    simp_rw [he]
    have hsum := Equiv.sum_comp (reparametrize N) (fun s : Triple N × ZMod N => v (shears s.1))
    rw [hsum]
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_prod,ZMod.card,Nat.cast_mul,← Finset.mul_sum]
    field_simp
  funext y
  simpa using ht (fun z => if z=y then 1 else 0)

/-- Every heavy set at every convolution doubling time must have a large
image modulo N. In particular the bound applies to a heavy subgroup coset. -/
theorem short_walk_projection_bound {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (k : ℕ) (A : Finset (SL M)) :
    (∑ a ∈ A, doubles (empirical (shortWalk N M)) k a)^2 ≤
      ((A.image (DenseGroup.reduction h)).card:ℝ)*((N.divisors.card:ℝ)/(N:ℝ)^3) := by
  have hg := mass_sq_le_initial_projection (DenseGroup.reduction h)
    (f := empirical (shortWalk N M)) (fun _ => by unfold empirical; positivity)
    (empirical_total _) k A
  rw [projected_short_law] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left shear_l2_le (Nat.cast_nonneg _))

end
end Dedekind.CoarseWalk
