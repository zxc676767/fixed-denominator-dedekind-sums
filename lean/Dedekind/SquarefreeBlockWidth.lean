import Dedekind.SquarefreeBlockGrowth

/-! # Seven commutators suffice away from two and three -/

open scoped Pointwise Classical

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open DenseGroup

noncomputable section

/-- A single commutator realizes every elementary shear when two and three
are units. The ring may have arbitrarily many prime factors and nilpotents. -/
theorem shear_comm (M : ℕ) (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M)
    (side : Bool) (x : ZMod M) : shear side M x∈commutators (SL M) := by
  let u := ZMod.unitOfCoprime 2 h₂
  let v := ZMod.unitOfCoprime 3 h₃
  let y := x*(v⁻¹: (ZMod M)ˣ).val
  let a := if side then torusHom M u⁻¹ else torusHom M u
  have hu : (u:ZMod M)=2 := by simp [u,ZMod.coe_unitOfCoprime]
  have hv : (v:ZMod M)=3 := by simp [v,ZMod.coe_unitOfCoprime]
  have hxy : y*(u:ZMod M)^2-y=x := by
    calc
      _ = y*(3:ZMod M) := by rw [hu]; ring
      _ = x := by rw [←hv]; dsimp only [y]; rw [mul_assoc,Units.inv_mul,mul_one]
  have hconj : a*shear side M y*a⁻¹=shear side M (y*(u:ZMod M)^2) := by
    cases side with
    | false => simpa [a,map_inv] using (torus_shear false M u y).symm
    | true => simpa [a,map_inv] using (torus_shear true M u y).symm
  refine ⟨a,shear side M y,?_⟩
  rw [comm,hconj,←shear_neg,←shear_add,←sub_eq_add_neg,hxy]

/-- Uniform commutator width on the actual determinant-one residue group. -/
theorem sl_width (M : ℕ) [NeZero M] (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M) (g : SL M) :
    g∈(commutators (SL M))^7 := by
  have hsub : Subsingleton (SL (M.gcd (1^2))) := by
    rw [show M.gcd (1^2)=1 by simp]
    refine ⟨fun a b => Subtype.ext ?_⟩; ext i j; exact Subsingleton.elim _ _
  apply kernel_subset_seven_shears (M:=M) 1 (commutators (SL M))
    (fun x => by simpa only [Nat.cast_one,one_mul] using shear_comm M h₂ h₃ true x)
    (fun x => by simpa only [Nat.cast_one,one_mul] using shear_comm M h₂ h₃ false x)
  exact @Subsingleton.elim _ hsub _ _

end
end Dedekind.BlockGrowth
