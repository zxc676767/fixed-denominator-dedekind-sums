import Dedekind.WeightedBSGGraph

/-! # Restricted products and four alternating paths in a general group -/

open scoped Classical Pointwise

namespace Dedekind.WeightedBSG

variable {G : Type*} [Group G]

private def pathValue (w : G × G × G × G) : G :=
  w.1*w.2.1⁻¹*w.2.2.1*w.2.2.2⁻¹

private noncomputable def pathFiber (P : Finset G) (d : G) : Finset (G × G × G × G) :=
  (P ×ˢ P ×ˢ P ×ˢ P).filter fun w => pathValue w = d

private theorem path_bound (A P : Finset G) (x y : G) (t : ℝ) (ht : 0 ≤ t) :
    let E := fun a b : G => a*b ∈ P
    let Z := A.filter (fun z => t ≤ ((common A E x z).card : ℝ) ∧
      t ≤ ((common A E y z).card : ℝ))
    (Z.card : ℝ)*t^2 ≤ (pathFiber P (x*y⁻¹)).card := by
  classical
  intro E Z
  let U := Z.sigma fun z => common A E x z ×ˢ common A E y z
  let code (w : Σ _z : G, G × G) : G × G × G × G :=
    (x*w.2.1,w.1*w.2.1,w.1*w.2.2,y*w.2.2)
  have hc : U.card ≤ (pathFiber P (x*y⁻¹)).card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨z,b,c⟩ hw
      have hm := Finset.mem_product.mp (Finset.mem_sigma.mp hw).2
      have hb := (mem_common.mp hm.1).2
      have hd := (mem_common.mp hm.2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb.1,Finset.mem_product.mpr
        ⟨hb.2,Finset.mem_product.mpr ⟨hd.2,hd.1⟩⟩⟩, by dsimp [code,pathValue]; group⟩
    · rintro ⟨z,b,c⟩ _ ⟨z',b',c'⟩ _ he
      change (x*b,z*b,z*c,y*c) = (x*b',z'*b',z'*c',y*c') at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1,h2,_,h4⟩ := he
      have hb : b = b' := mul_left_cancel h1
      have hc : c = c' := mul_left_cancel h4
      subst b'; subst c'
      have hz : z = z' := mul_right_cancel h2
      subst z'; rfl
  have hsum : (U.card : ℝ) = ∑ z ∈ Z, ((common A E x z).card : ℝ)*(common A E y z).card := by
    simp [U, Finset.card_sigma, Finset.card_product]
  calc
    _ = ∑ _z ∈ Z, t^2 := by simp
    _ ≤ ∑ z ∈ Z, ((common A E x z).card : ℝ)*(common A E y z).card := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp hz).2
      rw [pow_two]
      exact mul_le_mul hx hy ht (ht.trans hx)
    _ = _ := hsum.symm
    _ ≤ _ := Nat.cast_le.mpr hc

/-- A graph with `ρ n²` restricted-product edges has a large subset with a
small quotient set. The proof counts four alternating product labels and
decodes all three intermediate vertices for each ordered pair of endpoints. -/
theorem restricted_products_small_quotients (A P : Finset G) (hA : A.Nonempty) (ρ : ℝ)
    (hρ : 0 < ρ) (hEdges : ρ*(A.card : ℝ)^2 ≤ (restrictedPairs A A P).card) :
    ∃ V ⊆ A, ρ*A.card ≤ 4*(V.card : ℝ) ∧
      ((V*V⁻¹).card : ℝ) * (ρ^5*A.card^3) ≤ 16384*(P.card : ℝ)^4 := by
  classical
  let n : ℝ := A.card
  let t := ρ^2*n/64
  have ht : 0 ≤ t := by dsimp [t,n]; positivity
  let E := fun a b : G => a*b ∈ P
  have heq : graphEdges A E = restrictedPairs A A P := by
    ext w; simp [graphEdges,E,restrictedPairs]
  obtain ⟨V,hVA,hbig,hpaths⟩ := dense_graph_neighborhood A hA E ρ hρ (by simpa only [heq] using hEdges)
  refine ⟨V,hVA,hbig,?_⟩
  let D := V*V⁻¹
  have fiber (d) (hd : d ∈ D) : ρ^5*n^3 ≤ 16384*((pathFiber P d).card : ℝ) := by
    obtain ⟨x,hx,u,hu,rfl⟩ := Finset.mem_mul.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_inv.mp hu
    have hp := hpaths x hx y hy
    let Z := A.filter (fun z => t ≤ ((common A E x z).card : ℝ) ∧
      t ≤ ((common A E y z).card : ℝ))
    change ρ*n ≤ 4*(Z.card : ℝ) at hp
    have hc : (Z.card : ℝ)*t^2 ≤ (pathFiber P (x*y⁻¹)).card := path_bound A P x y t ht
    have hm := mul_le_mul_of_nonneg_right hp (sq_nonneg t)
    dsimp [t] at hc hm
    nlinarith only [hm,hc]
  have hsum := Finset.sum_le_sum (s := D) (fun d hd => fiber d hd)
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hsum
  have hcount : ∑ d ∈ D, ((pathFiber P d).card : ℝ) ≤ (P.card : ℝ)^4 := by
    have hn := Finset.sum_card_fiberwise_eq_card_filter (P ×ˢ P ×ˢ P ×ˢ P) D pathValue
    have hc := hn.le.trans (Finset.card_filter_le _ _)
    simp only [Finset.card_product] at hc
    dsimp [pathFiber]
    norm_cast
    simpa [pow_succ,mul_assoc] using hc
  exact hsum.trans (mul_le_mul_of_nonneg_left hcount (by norm_num))

/-- An explicit finite noncommutative Balog–Szemerédi–Gowers conclusion
for the one-sided quotient set of a subset of the high-energy input. -/
theorem high_energy_small_quotients [Fintype G] (A : Finset G) (hA : A.Nonempty)
    (K : ℝ) (hK : 0 < K) (hE : (A.card : ℝ)^3 ≤ K*(A.mulEnergy A : ℝ)) :
    ∃ V ⊆ A, (A.card : ℝ) ≤ 8*K*V.card ∧
      ((V*V⁻¹).card : ℝ) ≤ 2^26*K^10*V.card := by
  classical
  let L := 2*K
  have hL : 0 < L := by dsimp [L]; positivity
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  obtain ⟨P,hP,hpair⟩ := popular_products A hA K hK hE
  have edge : L⁻¹*(A.card : ℝ)^2 ≤ (restrictedPairs A A P).card := by
    rw [← div_eq_inv_mul, div_le_iff₀ hL]
    simpa [L,mul_comm] using hpair
  obtain ⟨V,hVA,hv,hd⟩ := restricted_products_small_quotients A P hA L⁻¹ (inv_pos.mpr hL) edge
  have hv' : (A.card : ℝ) ≤ 8*K*V.card := by
    rw [← div_eq_inv_mul, div_le_iff₀ hL] at hv
    dsimp [L] at hv
    nlinarith only [hv]
  have hd' := mul_le_mul_of_nonneg_right hd (pow_nonneg hL.le 5)
  have hcancel : (L⁻¹)^5*L^5 = 1 := by rw [← mul_pow,inv_mul_cancel₀ hL.ne',one_pow]
  have hd'' : ((V*V⁻¹).card : ℝ) * (A.card : ℝ)^3 ≤ 16384*L^5*(P.card : ℝ)^4 := by
    calc
      _ = ((V*V⁻¹).card : ℝ)*((L⁻¹)^5*(A.card : ℝ)^3)*L^5 := by
        linear_combination -((V*V⁻¹).card : ℝ)*(A.card : ℝ)^3*hcancel
      _ ≤ _ := by nlinarith only [hd']
  have hP4 : (P.card : ℝ)^4 ≤ (L*A.card)^4 := pow_le_pow_left₀ (by positivity) hP 4
  have hq : ((V*V⁻¹).card : ℝ) ≤ 16384*L^9*A.card := by
    apply (mul_le_mul_iff_left₀ (pow_pos hn 3)).mp
    nlinarith only [hd'',mul_le_mul_of_nonneg_left hP4 (show 0 ≤ 16384*L^5 by positivity)]
  refine ⟨V,hVA,hv',?_⟩
  have hx := mul_le_mul_of_nonneg_left hv' (show 0 ≤ 16384*L^9 by positivity)
  dsimp [L] at hq hx
  nlinarith only [hq,hx]

/-- A nonflattening counting probability has, unconditionally, a subset
of high-mass points of the right size with polynomially small quotient set. -/
theorem weighted_small_quotients [Fintype G] (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hprob : ∑ x, μ x = 1) (hsymm : ∀ x, μ x⁻¹ = μ x) (K : ℝ) (hK : 1 ≤ K)
    (hflat : l2 μ ≤ K*l2 (conv μ μ)) :
    let L : ℝ := 2^32*K^12
    ∃ V : Finset G, (∀ x ∈ V, (l2 μ/(8*K))^2 < μ x) ∧
      1 ≤ 128*K^2*L*(V.card*(l2 μ)^2) ∧
      V.card*(l2 μ)^2 ≤ 64*K^2 ∧ ((V*V⁻¹).card : ℝ) ≤ 2^26*L^10*V.card := by
  classical
  intro L
  obtain ⟨A,_,hAtom,hLo,hHi,hE⟩ := high_energy_block μ hμ hprob hsymm K hK hflat
  have hA : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hLo
    norm_num at hLo
  have hL : 0 < L := by
    dsimp [L]
    have hKp : 0 < K := by linarith
    positivity
  obtain ⟨V,hVA,hv,hq⟩ := high_energy_small_quotients A hA L hL hE
  refine ⟨V,fun x hx => (hAtom x (hVA hx)).1,?_,?_,hq⟩
  · nlinarith only [hLo,mul_le_mul_of_nonneg_left hv (show 0 ≤ 16*K^2*(l2 μ)^2 by positivity)]
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hVA)) (sq_nonneg _)).trans hHi

end Dedekind.WeightedBSG
