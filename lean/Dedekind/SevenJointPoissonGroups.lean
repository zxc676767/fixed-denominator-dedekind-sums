import Dedekind.SevenJointPoisson

/-! # Disjoint groupings of a finite independent Poisson vector -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.JointDiscrete
noncomputable section

def grouped {I J : Type*} (S : J→Finset I) (v : I→ℕ) (j : J) := ∑ i∈S j,v i

def groupedMean {I J : Type*} (S : J→Finset I) (μ : I→ℝ) (j : J) := ∑ i∈S j,μ i

private theorem grouped_monomial {I J : Type*} [Fintype I] [Fintype J]
    (S : J→Finset I) (z : J→ℝ) (v : I→ℕ) : joint z (grouped S v) =
      joint (fun i => ∏ j,if i∈S j then z j else 1) v := by
  unfold joint grouped
  simp only [←prod_pow_eq_pow_sum,←prod_pow]
  have he (j : J) : (∏ i∈S j,z j^v i)=∏ i,(if i∈S j then z j else 1)^v i := by
    simp [ite_pow]
  simp_rw [he]
  rw [Finset.prod_comm]

private theorem product_linear {I J : Type*} [Fintype J] (S : J→Finset I)
    (hS : ∀ j k : J,j≠k → Disjoint (S j) (S k)) (z : J→ℝ) (i : I) :
    (∏ j,if i∈S j then z j else 1)-1 = ∑ j,if i∈S j then z j-1 else 0 := by
  by_cases h : ∃ j,i∈S j
  · obtain ⟨j,hj⟩ := h
    have he (k : J) (hk : k≠j) : i∉S k := fun hi => disjoint_left.mp (hS k j hk) hi hj
    rw [prod_eq_single j (fun k _ hk => if_neg (he k hk)) (fun hn => (hn (mem_univ _)).elim),
      sum_eq_single j (fun k _ hk => if_neg (he k hk)) (fun hn => (hn (mem_univ _)).elim)]
    simp [hj]
  · push_neg at h
    simp [h]

theorem grouped_pgf {I J : Type*} [Fintype I] [Fintype J] (μ : I→ℝ) (hμ : ∀ i,0≤μ i)
    (S : J→Finset I) (hS : ∀ j k : J,j≠k → Disjoint (S j) (S k)) (z : J→ℝ) :
    expect (poissonVector μ hμ) (fun v => joint z (grouped S v)) =
      expect (poissonVector (groupedMean S μ) (fun _ => sum_nonneg fun i _ => hμ i)) (joint z) := by
  simp_rw [grouped_monomial]
  rw [poisson_real,poisson_real]
  congr 1
  simp_rw [product_linear S hS z,mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  unfold groupedMean
  rw [sum_mul]
  simp [mul_ite]

theorem complexExpect_ofReal {I : Type*} (D : Law I) (F : I→ℝ) :
    complexExpect D (fun i => (F i:ℂ))=(expect D F:ℂ) := by
  unfold complexExpect expect
  rw [Complex.ofReal_tsum]
  simp

theorem expect_single {I : Type*} (D : Law I) (k : I) :
    expect D (fun v => isAtom v k)=D.mass k := by
  unfold expect isAtom
  simp only [mul_ite,mul_one,mul_zero]
  calc
    _ = ∑' a : I,if a=k then D.mass k else 0 := tsum_congr (fun a => by by_cases ha : a=k <;> simp [ha])
    _ = _ := (hasSum_ite_eq k (D.mass k)).tsum_eq

theorem grouped_atom {I J : Type*} [Fintype I] [Fintype J] (μ : I→ℝ) (hμ : ∀ i,0≤μ i)
    (S : J→Finset I) (hS : ∀ j k : J,j≠k → Disjoint (S j) (S k)) (k : J→ℕ) :
    expect (poissonVector μ hμ) (fun v => isAtom (grouped S v) k)=
      ∏ j,FixedDenominator.poissonMass (groupedMean S μ j) (k j) := by
  let D := poissonVector μ hμ
  let D' := poissonVector (groupedMean S μ) (fun _ => sum_nonneg fun i _ => hμ i)
  have h := atoms_of_pgf (fun _ => D) D' (fun _ => grouped S) id
    (fun z _ => by
      change Tendsto (fun _ : ℕ => expect D (fun v => joint z (grouped S v))) atTop (𝓝 (expect D' (joint z)))
      rw [grouped_pgf μ hμ S hS]
      exact tendsto_const_nhds) k
  have he : expect D (fun v => isAtom (grouped S v) k)=expect D' (fun v => isAtom v k) :=
    tendsto_nhds_unique tendsto_const_nhds h
  exact he.trans (expect_single D' k)

theorem empirical_atoms {A J : Type*} (D : Finset A) (C : A→J→ℕ) (k : J→ℕ) :
    expect (empirical D) (fun a => isAtom (C a) k)=
      PricingMedian.sampleMass D (fun a => ∀ j,C a j=k j) := by
  rw [expect_empirical,PricingMedian.sampleMass]
  congr 1
  unfold isAtom
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply congrArg (fun s : Finset A => (s.card:ℝ))
  ext a
  simp only [mem_filter,funext_iff]

end
end Dedekind.JointDiscrete
