import Dedekind.SevenJointBounded

/-! # Independent Poisson variables and finite complex generating functions -/

open Finset
open scoped Classical
namespace Dedekind.JointDiscrete
open FixedDenominator (poissonMass)
noncomputable section

private theorem hasSum_product_fin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (f : Fin n → ℕ → 𝕜) (s : Fin n → 𝕜) (hs : ∀ i,HasSum (f i) (s i)) :
    HasSum (fun v : Fin n → ℕ => ∏ i,f i (v i)) (∏ i,s i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := fun v : Fin n → ℕ => ∏ i,f i.succ (v i)
    have ht : HasSum g (∏ i : Fin n,s i.succ) := ih (fun i => f i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℕ)
    apply e.hasSum_iff.mp
    rw [Fin.prod_univ_succ s]
    have hh := (hs 0).mul ht (summable_mul_of_summable_norm (hs 0).summable.norm ht.summable.norm)
    apply hh.congr_fun
    intro p
    change (∏ i,f i (Fin.cons (α:=fun _ : Fin (n+1) => ℕ) p.1 p.2 i))=f 0 p.1*g p.2
    rw [Fin.prod_univ_succ]
    simp [g]

theorem hasSum_product {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (f : ι → ℕ → 𝕜) (s : ι → 𝕜) (hs : ∀ i,HasSum (f i) (s i)) :
    HasSum (fun v : ι → ℕ => ∏ i,f i (v i)) (∏ i,s i) := by
  let e := Fintype.equivFin ι
  let E := e.symm.arrowCongr (Equiv.refl ℕ)
  apply E.hasSum_iff.mp
  rw [←e.symm.prod_comp s]
  apply (hasSum_product_fin (fun j => f (e.symm j)) (fun j => s (e.symm j)) (fun j => hs (e.symm j))).congr_fun
  intro v
  change (∏ i,f i ((E v) i))=∏ j,f (e.symm j) (v j)
  rw [←e.symm.prod_comp (fun i => f i ((E v) i))]
  simp [E]

def poissonVector {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i,0≤μ i) : Law (ι → ℕ) where
  mass v := ∏ i,poissonMass (μ i) (v i)
  nonneg v := by
    apply prod_nonneg
    intro i _
    have hh := hμ i
    unfold poissonMass
    positivity
  total := 1
  total_le := le_rfl
  hasSum := by
    have h (i : ι) : HasSum (poissonMass (μ i)) 1 := by
      simpa using SevenEntire.poisson_pgf (μ i) 1
    simpa using hasSum_product (fun i => poissonMass (μ i)) (fun _ => 1) h

theorem poisson_pgf_complex (μ : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ => (poissonMass μ k:ℂ)*z^k) (Complex.exp ((μ:ℂ)*(z-1))) := by
  have h : HasSum (fun i : ℕ => ((μ:ℂ)*z)^i/(i.factorial:ℂ)) (Complex.exp ((μ:ℂ)*z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ _
  rw [show (μ:ℂ)*(z-1) = -(μ:ℂ)+(μ:ℂ)*z by ring,Complex.exp_add]
  apply (h.mul_left (Complex.exp (-(μ:ℂ)))).congr_fun
  intro k
  unfold poissonMass
  push_cast
  rw [mul_pow]
  ring

theorem poisson_complex {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i,0≤μ i) (Z : ι → ℂ) :
    complexExpect (poissonVector μ hμ) (fun v => ∏ i,Z i^(v i))=Complex.exp (∑ i,(μ i:ℂ)*(Z i-1)) := by
  have h := hasSum_product (fun i k => (poissonMass (μ i) k:ℂ)*Z i^k)
    (fun i => Complex.exp ((μ i:ℂ)*(Z i-1))) (fun i => poisson_pgf_complex (μ i) (Z i))
  rw [Complex.exp_sum,←h.tsum_eq]
  apply tsum_congr
  intro v
  change ((∏ i,poissonMass (μ i) (v i):ℝ):ℂ)*(∏ i,Z i^v i)=_
  rw [Complex.ofReal_prod,prod_mul_distrib]

theorem poisson_real {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i,0≤μ i) (z : ι → ℝ) :
    expect (poissonVector μ hμ) (joint z)=Real.exp (∑ i,μ i*(z i-1)) := by
  have h := hasSum_product (fun i k => poissonMass (μ i) k*z i^k)
    (fun i => Real.exp (-(1-z i)*μ i)) (fun i => SevenEntire.poisson_pgf (μ i) (z i))
  have he (i : ι) : μ i*(z i-1)=-(1-z i)*μ i := by ring
  simp_rw [he]
  rw [Real.exp_sum,←h.tsum_eq]
  exact tsum_congr fun v => (prod_mul_distrib).symm

end
end Dedekind.JointDiscrete
