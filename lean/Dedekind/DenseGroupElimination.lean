import Dedekind.DenseGroupWord

/-! # Relative Gaussian elimination in the residue ring -/

open scoped Classical Pointwise
namespace Dedekind.DenseGroup
open Dedekind.Nonsplit

noncomputable section

abbrev reduction {k M : ℕ} (h : k ∣ M) : SL M →* SL k :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod k))

private theorem reduce_eq_zero {k M : ℕ} [NeZero M] (h : k ∣ M) (a : ZMod M) :
    ZMod.castHom h (ZMod k) a = 0 ↔ k ∣ a.val := by
  conv_lhs => rw [← a.natCast_zmod_val]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

/-- First choose a linear combination giving a unit pivot. The coefficient
is a multiple of the input off-diagonal entry, which preserves its ideal. -/
theorem exists_unit_pivot {M : ℕ} [NeZero M] (a b c d : ZMod M) (hdet : a*d-b*c=1) :
    ∃ s : ZMod M, IsUnit (a-b*s*c) := by
  let P := M.primeFactors.filter (fun p => ¬p∣a.val)
  let S := P.prod id
  let z := a-b*(S : ZMod M)*c
  refine ⟨(S : ZMod M), ?_⟩
  change IsUnit z
  rw [← z.natCast_zmod_val, ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpz hpM
  letI : Fact p.Prime := ⟨hp⟩
  let red := ZMod.castHom hpM (ZMod p)
  have hz := (reduce_eq_zero hpM z).mpr hpz
  change red z = 0 at hz
  have hr : red a-red b*(S : ZMod p)*red c=0 := by
    simpa only [z, map_sub, map_mul, map_natCast] using hz
  by_cases hpa : p ∣ a.val
  · have ha : red a = 0 := (reduce_eq_zero hpM a).mpr hpa
    have hd := congrArg red hdet
    simp only [map_sub, map_mul, map_one, ha, zero_mul, zero_sub] at hd
    have hs : ¬ p ∣ S := by
      intro hd'
      obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finset_prod_iff id).mp hd'
      obtain ⟨hqm, hqa⟩ := Finset.mem_filter.mp hq
      have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqm)).mp hpq
      exact hqa (he ▸ hpa)
    apply hs
    apply (ZMod.natCast_eq_zero_iff S p).mp
    calc
      (S : ZMod p) = (-(red b * red c))*(S : ZMod p) := by rw [hd,one_mul]
      _ = red a-red b*(S : ZMod p)*red c := by rw [ha]; ring
      _ = 0 := hr
  · have hmem : p ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpM,NeZero.ne M⟩,hpa⟩
    have hS : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr (Finset.dvd_prod_of_mem id hmem)
    apply hpa
    apply (reduce_eq_zero hpM a).mp
    simpa [hS] using hr

private theorem kernel_scalar_multiple {M : ℕ} [NeZero M] (j : ℕ) (x : ZMod M)
    (hz : ZMod.castHom (Nat.gcd_dvd_left M j) (ZMod (M.gcd j)) x = 0) :
    ∃ y : ZMod M, x = (j : ZMod M)*y := by
  obtain ⟨v,hv⟩ := (reduce_eq_zero _ x).mp hz
  have hx := congrArg (fun w : ℕ => (w : ZMod M)) hv
  push_cast at hx
  rw [ZMod.natCast_zmod_val] at hx
  have hb := congrArg (fun w : ℤ => (w : ZMod M)) (Nat.gcd_eq_gcd_ab M j)
  push_cast at hb
  rw [ZMod.natCast_self, zero_mul, zero_add] at hb
  exact ⟨((M.gcdB j : ℤ) : ZMod M)*(v : ZMod M), by rw [hx,hb,mul_assoc]⟩

private theorem gauss_factor {M : ℕ} (g : SL M) (v : (ZMod M)ˣ)
    (a b c d t : ZMod M) (hg : g.val = !![a,b; c,d])
    (hp : a+t*c=v) (hdet : a*d-b*c=1) :
    g = U M (-t) * V M (c*(v⁻¹ : (ZMod M)ˣ)) * Conductor.diagonal v⁻¹ *
      U M ((b+t*d)*(v⁻¹ : (ZMod M)ˣ)) := by
  have hi : (v : ZMod M)*(v⁻¹ : (ZMod M)ˣ) = 1 := v.mul_inv
  have hj : (v : ZMod M)*d-(b+t*d)*c=1 := by rw [←hp]; linear_combination hdet
  have hd : (b+t*d)*c*(v⁻¹ : (ZMod M)ˣ)+(v⁻¹ : (ZMod M)ˣ)=d := by
    calc
      _ = ((b+t*d)*c+1)*(v⁻¹ : (ZMod M)ˣ) := by ring
      _ = (v : ZMod M)*d*(v⁻¹ : (ZMod M)ˣ) := by rw [show (b+t*d)*c+1=(v : ZMod M)*d by linear_combination -hj]
      _ = d := by calc
        _ = d*((v : ZMod M)*(v⁻¹ : (ZMod M)ˣ)) := by ring
        _ = d := by rw [hi,mul_one]
  have hleft : U M t * g = V M (c*(v⁻¹ : (ZMod M)ˣ)) * Conductor.diagonal v⁻¹ *
      U M ((b+t*d)*(v⁻¹ : (ZMod M)ˣ)) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,upperElement,upper,V,Conductor.diagonal,Matrix.mul_apply,Fin.sum_univ_two,hg]
    · exact hp
    · calc
        _ = (b+t*d)*((v : ZMod M)*(v⁻¹ : (ZMod M)ˣ)) := by rw [hi,mul_one]
        _ = _ := by ring
    · linear_combination -hd
  calc
    g = (U M (-t)*U M t)*g := by
      rw [Conductor.upper_mul, neg_add_cancel, show upperElement M 0 = 1 from shear_zero true M, one_mul]
    _ = U M (-t)*(U M t*g) := mul_assoc _ _ _
    _ = _ := by rw [hleft]; simp only [mul_assoc]

private theorem diagonal_factor {M : ℕ} (v : (ZMod M)ˣ) (x y : ZMod M)
    (hv : 1+x*y=(v : ZMod M)) :
    Conductor.diagonal v⁻¹ = V M (-y*(v⁻¹ : (ZMod M)ˣ)) * U M x * V M y *
      U M (-x*(v⁻¹ : (ZMod M)ˣ)) := by
  have hi : (v : ZMod M)*(v⁻¹ : (ZMod M)ˣ) = 1 := v.mul_inv
  have h : (1+x*y)*(v⁻¹ : (ZMod M)ˣ)=1 := hv ▸ hi
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U,upperElement,upper,V,Conductor.diagonal,Matrix.mul_apply,Fin.sum_univ_two]
  · exact hv.symm
  · linear_combination x*h
  · linear_combination y*h
  · linear_combination (-x*y*(v⁻¹ : (ZMod M)ˣ)+1)*h

/-- Elements which are the identity modulo `gcd(M,h²)` are products of
seven elementary matrices, each with its parameter in the ideal `h R`. -/
theorem kernel_subset_seven_shears {M : ℕ} [NeZero M] (h : ℕ) (P : Set (SL M))
    (hU : ∀ x : ZMod M, U M ((h : ZMod M)*x) ∈ P)
    (hV : ∀ x : ZMod M, V M ((h : ZMod M)*x) ∈ P) :
    (reduction (Nat.gcd_dvd_left M (h^2))).ker.carrier ⊆ P^7 := by
  intro g hg
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have hmat : g.val = !![a,b; c,d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : a*d-b*c=1 := by
    exact (Matrix.det_fin_two g.val).symm.trans g.property
  let red := ZMod.castHom (Nat.gcd_dvd_left M (h^2)) (ZMod (M.gcd (h^2)))
  have hred : reduction (Nat.gcd_dvd_left M (h^2)) g = 1 := hg
  have hdiag : red (a-1)=0 := by
    rw [map_sub,map_one,sub_eq_zero]
    exact congrArg (fun w : SL (M.gcd (h^2)) => w.val 0 0) hred
  have hb0 : red b = 0 := congrArg (fun w : SL (M.gcd (h^2)) => w.val 0 1) hred
  have hc0 : red c = 0 := congrArg (fun w : SL (M.gcd (h^2)) => w.val 1 0) hred
  obtain ⟨A,hA⟩ := kernel_scalar_multiple (h^2) (a-1) hdiag
  obtain ⟨B,hB⟩ := kernel_scalar_multiple (h^2) b hb0
  obtain ⟨C,hC⟩ := kernel_scalar_multiple (h^2) c hc0
  push_cast at hA hB hC
  obtain ⟨s,hs⟩ := exists_unit_pivot a b c d hdet
  let t := -b*s
  let v := hs.unit
  have hp : a+t*c=(v : ZMod M) := by rw [hs.unit_spec]; dsimp [t]; ring
  let j := A+t*C
  have hv : 1+(h : ZMod M)*((h : ZMod M)*j)=(v : ZMod M) := by
    rw [←hp,hC]
    dsimp [j]
    linear_combination -hA
  have hq := gauss_factor g v a b c d t hmat hp hdet
  rw [diagonal_factor v (h : ZMod M) ((h : ZMod M)*j) hv] at hq
  have ht : -t = (h : ZMod M)*((h : ZMod M)*B*s) := by dsimp [t]; rw [hB]; ring
  have hc : c*(v⁻¹ : (ZMod M)ˣ)=(h : ZMod M)*((h : ZMod M)*C*(v⁻¹ : (ZMod M)ˣ)) := by rw [hC]; ring
  have hu₁ : U M (-t) ∈ P := ht ▸ hU _
  have hv₁ : V M (c*(v⁻¹ : (ZMod M)ˣ)) ∈ P := hc ▸ hV _
  have hv₂ : V M (-((h : ZMod M)*j)*(v⁻¹ : (ZMod M)ˣ)) ∈ P := by
    convert hV (-j*(v⁻¹ : (ZMod M)ˣ)) using 2
    ring
  have hu₂ : U M (h : ZMod M) ∈ P := by simpa only [mul_one] using hU 1
  have hv₃ := hV j
  have hu₃ : U M (-(h : ZMod M)*(v⁻¹ : (ZMod M)ˣ)) ∈ P := by
    simpa only [mul_neg, neg_mul] using hU (-((v⁻¹ : (ZMod M)ˣ) : ZMod M))
  have hu₄ : U M ((b+t*d)*(v⁻¹ : (ZMod M)ˣ)) ∈ P := by
    have eqn : (b+t*d)*(v⁻¹ : (ZMod M)ˣ) =
        (h : ZMod M) * (((h : ZMod M)*B-(h : ZMod M)*B*s*d)*(v⁻¹ : (ZMod M)ˣ)) := by
      dsimp [t]; rw [hB]; ring
    exact eqn ▸ hU _
  have hfour := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hv₂ hu₂) hv₃) hu₃
  have hall := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hu₁ hv₁) hfour) hu₄
  rw [hq]
  convert hall using 1
  simp only [← pow_two, ← pow_succ, ← pow_add]

end
end Dedekind.DenseGroup
