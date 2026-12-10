import Dedekind.NormalLayerOrbit
import Dedekind.SevenLayer
import Dedekind.DenseGroupWord

/-! # From full reduction modulo a prime to full reduction modulo its square -/

open scoped Classical Pointwise
namespace Dedekind.NormalLayer
open Nonsplit (Mat SL scalarReduction reduction)
open PrimeOrbit (adjoint)
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "R" => ZMod (p^2)

omit [Fact p.Prime] in
private theorem scalar_square : (p:R)*p=0 := by
  rw [←pow_two,←Nat.cast_pow,ZMod.natCast_self]

private theorem scale_congr {a b : R} (h : scalarReduction p a=scalarReduction p b) :
    (p:R)*a=p*b := by
  have hzero : ((a-b).val:F)=0 := by
    rw [←map_natCast (scalarReduction p),ZMod.natCast_zmod_val,map_sub,h,sub_self]
  obtain ⟨t,ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hz : (p:R)*(a-b)=0 := by
    rw [←(a-b).natCast_zmod_val,←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact ⟨t,by rw [ht,pow_two,mul_assoc]⟩
  linear_combination hz

omit [Fact p.Prime] in
private theorem nat_scale (C : Mat R) : p • C=(p:R) • C := by
  ext i j
  exact nsmul_eq_mul _ _

def Represents (P : Set (SL (p^2))) (n : ℕ) (y : Mat F) :=
  ∃ g∈P^n,∃ C : Mat R,g.val=1+(p:R) • C ∧ (scalarReduction p).mapMatrix C=y

omit [Fact p.Prime] in
private theorem rep_add (P : Set (SL (p^2))) {n m : ℕ} {x y : Mat F}
    (hx : Represents P n x) (hy : Represents P m y) : Represents P (n+m) (x+y) := by
  obtain ⟨g,hg,C,hC,rfl⟩ := hx
  obtain ⟨v,hv,D,hD,rfl⟩ := hy
  exact ⟨g*v,pow_add P n m ▸ Set.mul_mem_mul hg hv,C+D,by
    rw [Matrix.SpecialLinearGroup.coe_mul,hC,hD,SevenLayer.mul_same_layer _ _ _ scalar_square],map_add _ _ _⟩

private theorem rep_neg (P : Set (SL (p^2))) (hs : P⁻¹=P) {n : ℕ} {x : Mat F}
    (hx : Represents P n x) : Represents P n (-x) := by
  obtain ⟨g,hg,C,hC,rfl⟩ := hx
  have hv : g.val*(1+(p:R) • (-C))=1 := by
    rw [hC,SevenLayer.mul_same_layer _ _ _ scalar_square,add_neg_cancel,smul_zero,add_zero]
  refine ⟨g⁻¹,DenseGroup.inv_mem_word hs hg,-C,?_,map_neg _ _⟩
  calc
    _ = (g⁻¹).val*1 := (mul_one _).symm
    _ = (g⁻¹).val*(g.val*(1+(p:R) • (-C))) := by rw [hv]
    _ = _ := by rw [←mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
                       Matrix.SpecialLinearGroup.coe_one,one_mul]

private theorem rep_conj (P : Set (SL (p^2))) (hs : P⁻¹=P)
    (onto : ∀ u : SL p,∃ z∈P,reduction p z=u) {n : ℕ} {x : Mat F} (hx : Represents P n x)
    (s : SL p) : Represents P (1+n+1) (adjoint s x) := by
  obtain ⟨g,hg,C,hC,rfl⟩ := hx
  obtain ⟨u,hu,he⟩ := onto s
  have hi : u⁻¹∈P := hs ▸ (show u⁻¹∈P⁻¹ by simpa using hu)
  have hf : (scalarReduction p).mapMatrix u.val=s.val := congrArg Subtype.val he
  have hfi : (scalarReduction p).mapMatrix (u⁻¹).val=(s⁻¹).val :=
    congrArg Subtype.val (show reduction p u⁻¹=s⁻¹ by rw [map_inv,he])
  refine ⟨u*g*u⁻¹,?_,u.val*C*(u⁻¹).val,?_,?_⟩
  · rw [pow_add,pow_add,pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul hu hg) hi
  · rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,hC,
       mul_add,mul_one,add_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
       ←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one]
  · rw [map_mul,map_mul,hf,hfi]; rfl

private theorem evaluate (P : Set (SL (p^2))) (hs : P⁻¹=P)
    (onto : ∀ u : SL p,∃ z∈P,reduction p z=u) {x : Mat F} (seed : Represents P 3 x)
    {n : ℕ} {y : Mat F} (h : Expr x n y) (g : SL p) : Represents P (5*n) (adjoint g y) := by
  induction h generalizing g with
  | seed => exact rep_conj P hs onto seed g
  | neg h ih => rw [map_neg]; exact rep_neg P hs (ih g)
  | add h h' ih ih' => rw [map_add,Nat.mul_add]; exact rep_add P (ih g) (ih' g)
  | conj u h ih => rw [←PrimeOrbit.adjoint_mul]; exact ih (g*u)

/-- Every first-layer element is obtained in 200 original letters and
one additional letter reaches its prescribed residue class. -/
theorem square_full (h5 : 5≤p) (P : Set (SL (p^2))) (h1 : 1∈P) (hs : P⁻¹=P)
    (onto : ∀ u : SL p,∃ z∈P,reduction p z=u) (u : SL (p^2)) : u∈P^201 := by
  obtain ⟨v,hv,_,_,C,hvC,htr,hne⟩ := Nonsplit.exists_first_layer_in_cube h5 P
    (fun z hz => hs ▸ (show z⁻¹∈P⁻¹ by simpa using hz)) onto
  have seed : Represents P 3 ((scalarReduction p).mapMatrix C) :=
    ⟨v,by simpa only [pow_succ,pow_zero,one_mul] using hv,C,by simpa only [nat_scale] using hvC,rfl⟩
  have h2 : (2:F)≠0 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have hker (w : SL (p^2)) (hw : reduction p w=1) : w∈P^200 := by
    by_cases h : w=1
    · rw [h]; simpa only [one_pow] using (Set.pow_mem_pow h1 : (1:SL (p^2))^200∈P^200)
    obtain ⟨D,hD,ht,_⟩ := Nonsplit.first_layer_trace_zero w hw h
    have expr := traceless_orbit htr hne h2 _ ht
    obtain ⟨g,hg,B,hB,hcoef⟩ := evaluate P hs onto seed expr 1
    have hc : (scalarReduction p).mapMatrix B=(scalarReduction p).mapMatrix D := by
      simpa only [PrimeOrbit.adjoint_apply,Matrix.SpecialLinearGroup.coe_one,inv_one,one_mul,mul_one] using hcoef
    have he : g=w := by
      apply Subtype.ext
      rw [hB,hD,nat_scale]
      congr 1
      ext i j
      exact scale_congr (congrArg (fun A : Mat F => A i j) hc)
    exact he ▸ hg
  obtain ⟨a,ha,har⟩ := onto (reduction p u)
  have hword := Set.mul_mem_mul (hker (u*a⁻¹) (by rw [map_mul,map_inv,har,mul_inv_cancel])) ha
  simpa only [pow_succ P 200,inv_mul_cancel_right] using hword

end Dedekind.NormalLayer
