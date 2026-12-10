import Dedekind.ConductorMixed
import Dedekind.PrimeConductorReduction

/-! # A dimension bound at the minimal conductor, for every positive modulus -/

open Finset

namespace Dedekind.Conductor

open Nonsplit (SL)
open DenseGroup (reduction)
open PrimeConductorReduction (reduction_comp reduction_surjective descends)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem crt_coordinate (Q : ι → ℕ) (hc : Pairwise (fun i j => (Q i).Coprime (Q j)))
    (i : ι) (g : SL (∏ j, Q j)) :
    finiteSLCRT Q hc g i = reduction (Finset.dvd_prod_of_mem Q (mem_univ i)) g := by
  let π := (Pi.evalRingHom (fun j => ZMod (Q j)) i).comp (ZMod.prodEquivPi Q hc).toRingHom
  change Matrix.SpecialLinearGroup.map π g = Matrix.SpecialLinearGroup.map _ g
  rw [show π = ZMod.castHom (Finset.dvd_prod_of_mem Q (mem_univ i)) (ZMod (Q i)) from
    RingHom.ext_zmod _ _]

/-- A primitive representation detects the kernel at every proper divisor. -/
def PrimitiveAt (q : ℕ) (ρ : Representation ℂ (SL q) V) : Prop :=
  ∀ d < q, ∀ h : d ∣ q, ∃ g : SL q, reduction h g = 1 ∧ ρ g ≠ 1

private theorem primitive_detects (p n : ι → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1))))
    (ρ : Representation ℂ (SL (∏ i, p i ^ (n i+1))) V)
    (hprim : PrimitiveAt _ ρ) (i : ι) :
    ∃ g, lastReduction (p i) (n i) g = 1 ∧ ρ (arithmeticFactor p n hc i g) ≠ 1 := by
  classical
  let Q := fun j => p j ^ (n j+1)
  let q := ∏ j, Q j
  have hQ (j) : 0 < Q j := pow_pos (Fact.out : (p j).Prime).pos _
  letI : NeZero q := ⟨ne_of_gt (prod_pos (fun j _ => hQ j))⟩
  let R := ∏ j ∈ univ.erase i, Q j
  let d := p i ^ n i * R
  have hR : 0 < R := prod_pos (fun j _ => hQ j)
  have hd : 0 < d := Nat.mul_pos (pow_pos (Fact.out : (p i).Prime).pos _) hR
  have he : q = d * p i := by
    change ∏ j, Q j = (p i ^ n i * R) * p i
    rw [← Finset.mul_prod_erase univ Q (mem_univ i)]
    change (p i)^(n i+1)*R = _
    rw [pow_succ]; ring
  have hdq : d ∣ q := ⟨p i,he⟩
  have hlt : d < q := he ▸ lt_mul_of_one_lt_right hd (Fact.out : (p i).Prime).one_lt
  obtain ⟨g,hg,hne⟩ := hprim d hlt hdq
  let e := finiteSLCRT Q hc
  have hj (j) (hji : j≠i) : e g j=1 := by
    have h := Finset.dvd_prod_of_mem Q (mem_erase.mpr ⟨hji, mem_univ j⟩ : j ∈ univ.erase i)
    have hjd : Q j ∣ d := dvd_trans h (dvd_mul_left R (p i ^ n i))
    rw [crt_coordinate, ← reduction_comp hjd hdq, hg, map_one]
  have hl : lastReduction (p i) (n i) (e g i) = 1 := by
    have hpd : p i ^ n i ∣ d := dvd_mul_right _ _
    change reduction (pow_dvd_pow (p i) (Nat.le_succ _)) (e g i) = 1
    rw [crt_coordinate, reduction_comp, ← reduction_comp hpd hdq, hg, map_one]
  have ha : arithmeticFactor p n hc i (e g i) = g := by
    apply e.injective
    change e (e.symm (Pi.mulSingle i (e g i))) = e g
    rw [e.apply_symm_apply]
    funext j
    by_cases hj' : j=i
    · subst j; simp
    · rw [Pi.mulSingle_eq_of_ne hj', hj j hj']
  exact ⟨e g i,hl,by rwa [ha]⟩

private theorem primitive_power_product (p n : ι → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1))))
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL (∏ i, p i ^ (n i+1))) V)
    (hi : IrreducibleAction ρ) (hp : PrimitiveAt _ ρ) (k : ℕ) :
    (∏ i, p i ^ (n i+1))^k ≤ (8^(k+1))^(8^(k+1)) * Module.finrank ℂ V^(k+1) :=
  high_conductor_power p n hc ρ hi univ (fun i _ => primitive_detects p n hc ρ hp i) k

theorem primitive_dimension_power (q : ℕ) [NeZero q] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (SL q) V) (hi : IrreducibleAction ρ) (hp : PrimitiveAt q ρ) (k : ℕ) :
    q^k ≤ (8^(k+1))^(8^(k+1)) * Module.finrank ℂ V^(k+1) := by
  classical
  let I := {p // p ∈ q.primeFactors}
  let p (i : I) := i.val
  let n (i : I) := q.factorization i.val - 1
  letI (i : I) : Fact (p i).Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have hen (i : I) : n i+1=q.factorization i.val := by
    have hpos := (Fact.out : (p i).Prime).factorization_pos_of_dvd (NeZero.ne q)
      (Nat.dvd_of_mem_primeFactors i.property)
    change q.factorization i.val-1+1 = _
    exact Nat.sub_add_cancel hpos
  have hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1))) := by
    intro i j hij
    exact Nat.coprime_pow_primes _ _ (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)
      (fun h => hij (Subtype.ext h))
  have hq : (∏ i, p i ^ (n i+1))=q := by
    simp_rw [hen]
    change (∏ i : I, i.val ^ q.factorization i.val) = q
    have hn := Nat.factorization_prod_pow_eq_self (NeZero.ne q)
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hn
    exact (Finset.prod_coe_sort q.primeFactors (fun t : ℕ => t ^ q.factorization t)).trans hn
  let claim (m : ℕ) := ∀ τ : Representation ℂ (SL m) V, IrreducibleAction τ → PrimitiveAt m τ →
    m ^ k ≤ (8^(k+1))^(8^(k+1)) * Module.finrank ℂ V^(k+1)
  have hfull : claim (∏ i, p i ^ (n i+1)) := fun τ ht hs => primitive_power_product p n hc τ ht hs k
  exact (hq ▸ hfull : claim q) ρ hi hp

/-- Every irreducible representation factors through a divisor whose size is
bounded in terms of its dimension alone, independently of the ambient modulus. -/
theorem exists_conductor_power (q : ℕ) [NeZero q] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (SL q) V) (hi : IrreducibleAction ρ) (k : ℕ) :
    ∃ (d : ℕ) (hd : d ∣ q), d^k ≤ (8^(k+1))^(8^(k+1)) * Module.finrank ℂ V^(k+1) ∧
      ∀ g : SL q, reduction hd g = 1 → ρ g = 1 := by
  classical
  let F (d : ℕ) := ∃ (h : d ∣ q) (τ : Representation ℂ (SL d) V), ρ = τ.comp (reduction h)
  have hex : ∃ d, F d := ⟨q,dvd_refl _,ρ,by ext g x; rw [MonoidHom.comp_apply,PrimeConductorReduction.reduction_self]⟩
  let d := Nat.find hex
  obtain ⟨hd,τ,heq⟩ := Nat.find_spec hex
  letI : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  have hiτ : IrreducibleAction τ := by
    intro W hW
    apply hi W
    intro g
    simpa only [heq, MonoidHom.comp_apply] using hW (reduction hd g)
  have hpτ : PrimitiveAt d τ := by
    intro a ha had
    by_contra! hno
    letI : NeZero a := ⟨(Nat.pos_of_dvd_of_pos had (NeZero.pos d)).ne'⟩
    obtain ⟨σ, hσ⟩ := descends (reduction had) (reduction_surjective had) τ hno
    apply Nat.find_min hex ha
    refine ⟨had.trans hd, σ, ?_⟩
    ext g x
    rw [heq,hσ,MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,reduction_comp]
  exact ⟨d,hd,primitive_dimension_power d τ hiτ hpτ k,fun g hg => by
    rw [heq,MonoidHom.comp_apply,hg,map_one]⟩

end Dedekind.Conductor
