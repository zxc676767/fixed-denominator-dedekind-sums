import Dedekind.SquarefreeBlockFlattening

/-! # High-dimensional spectral decay on every sufficiently smooth squarefree modulus -/

open Filter
open scoped Topology

namespace Dedekind.BlockGrowth

open Nonsplit (SL)
open CoarseWalk (empirical shortWalk)
open ProjectedWalk (doubles)
open WeightedBSG (l2)
open SpectralFlattening (Unitary Irreducible)
open SpectralShortWalk (operator sigma)

universe u

noncomputable section

theorem absorb_positive_cofactor {q d ζ K : ℝ} (hK : 0<K) (hq : 0<q) (hd : 0<d) (hle : d≤q) (hqd : q≤K*d)
    (hζ : 0<ζ) (hbig : K^(3/2:ℝ)≤q^(ζ/2)) : d^(-(3/2:ℝ)+ζ/2)≤q^(-(3/2:ℝ)+ζ) := by
  have h₀ : d^(-(3/2:ℝ))≤K^(3/2:ℝ)*q^(-(3/2:ℝ)) := by
    rw [Real.rpow_neg hd.le,Real.rpow_neg hq.le,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hq _)).mpr
    rw [inv_mul_eq_div,div_le_iff₀ (Real.rpow_pos_of_pos hd _)]
    exact (Real.rpow_le_rpow hq.le hqd (by norm_num)).trans_eq (Real.mul_rpow hK.le hd.le)
  rw [Real.rpow_add hd,Real.rpow_add hq]
  calc
    _ ≤ (K^(3/2:ℝ)*q^(-(3/2:ℝ)))*q^(ζ/2) := mul_le_mul h₀
      (Real.rpow_le_rpow hd.le hle (by positivity)) (Real.rpow_nonneg hd.le _) (by positivity)
    _ = q^(-(3/2:ℝ))*(K^(3/2:ℝ)*q^(ζ/2)) := by ring
    _ ≤ q^(-(3/2:ℝ))*(q^(ζ/2)*q^(ζ/2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbig (by positivity)) (by positivity)
    _ = _ := by rw [←Real.rpow_add hq,show ζ/2+ζ/2=ζ by ring]

/-- All factors at 2 and 3 contribute at most `6^L` to a modulus of multiplicity at most `L`. -/
theorem eventual_flattening_power (L r : ℕ) (hr : 0<r) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (H : ℕ) [NeZero H],
      SquarefreeBlocks.bounded L q → q^4≤H^r → (∀ p∈q.primeFactors,(p^q.factorization p)^4≤H) →
      l2 (doubles (empirical (shortWalk H q)) k)≤(q:ℝ)^(-(3/2:ℝ)+ζ) := by
  obtain ⟨k,hk⟩ := eventual_flattening_bounded L r hr (ζ/2) (by positivity)
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp hk
  let K := 6^L
  have hK : 0<K := by dsimp [K]; positivity
  have ht := (tendsto_rpow_atTop (show 0<ζ/2 by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨k,?_⟩
  filter_upwards [ht.eventually_ge_atTop ((K:ℝ)^(3/2:ℝ)),eventually_ge_atTop (K*q₀)] with q hbig hq
  intro _ H _ hb hsize hsmooth
  obtain ⟨d,hd,hc,hdm⟩ := SquarefreeBlocks.clean_factor (NeZero.pos q) (by decide : 0<6) hb
  have hdp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  letI : NeZero d := ⟨hdp.ne'⟩
  have hqd : q≤K*d := by simpa only [K,Nat.mul_comm d] using hdm
  have hlarge : q₀≤d := by
    by_contra! hh
    exact (not_lt_of_ge (hq.trans hqd)) (Nat.mul_lt_mul_of_pos_left hh hK)
  have h2 := hc.symm.coprime_dvd_left (by decide : 2∣6)
  have h3 := hc.symm.coprime_dvd_left (by decide : 3∣6)
  have hdq := Nat.le_of_dvd (NeZero.pos q) hd
  have hsm (p : ℕ) (hp : p∈d.primeFactors) : (p^d.factorization p)^4≤H := by
    have hle := (Nat.factorization_le_iff_dvd hdp.ne' (NeZero.ne q)).mpr hd p
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos hle) 4).trans
      (hsmooth p (Nat.primeFactors_mono hd (NeZero.ne q) hp))
  have he := hq₀ d hlarge H (SquarefreeBlocks.bounded_of_dvd (NeZero.ne q) hd hb) h2 h3
    ((Nat.pow_le_pow_left hdq 4).trans hsize) hsm
  apply (MixedWalk.l2_lift hd H k).trans (he.trans ?_)
  exact absorb_positive_cofactor (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr (NeZero.pos q))
    (Nat.cast_pos.mpr hdp) (by exact_mod_cast hdq) (by exact_mod_cast hqd) hζ hbig

/-- A polynomial norm saving for the actual double short translation in every
large-dimensional irreducible unitary representation. -/
theorem eventual_dimension_decay_power (L r : ℕ) (hr : 0<r) (θ : ℝ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (H : ℕ) [NeZero H],
      SquarefreeBlocks.bounded L q → q^4≤H^r → (∀ p∈q.primeFactors,(p^q.factorization p)^4≤H) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL q) V),
        Unitary ρ → Irreducible ρ → (q:ℝ)^θ≤Module.finrank ℂ V →
        ‖operator ρ (sigma H q)‖≤(q:ℝ)^(-ε) := by
  obtain ⟨k,hk⟩ := eventual_flattening_power L r hr (θ/4) (by positivity)
  let P := 2^(k+1)
  have hP : 0<P := by dsimp [P]; positivity
  let ε := (θ/4)/(P:ℝ)
  refine ⟨ε,by dsimp [ε]; positivity,?_⟩
  filter_upwards [hk] with q hn
  intro _ H _ hsq hsize hsmooth V _ _ _ _ ρ hu hi hdim
  have hp : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hs : Real.sqrt ((q:ℝ)^θ)=(q:ℝ)^(θ/2) := by rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]; congr 1; ring
  have hcard : (Fintype.card (SL q):ℝ)≤(q:ℝ)^3 := by
    exact_mod_cast (Nat.card_eq_fintype_card (α:=SL q)).symm.trans_le (SLCardinality.sl_card_upper q (NeZero.pos q))
  have hroot : Real.sqrt ((q:ℝ)^3)=(q:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul hp.le]; norm_num
  have hpow : ‖operator ρ (sigma H q)‖^P ≤ (q:ℝ)^(θ/4)/Real.sqrt (Module.finrank ℂ V:ℝ) := by
    rw [show P=2^(k+1) by rfl,←SpectralShortWalk.norm_shortWalk_doubles H q ρ hu]
    apply SpectralFlattening.fourierOperator_norm_le_of_flattening ρ hu hi _ (Nat.cast_pos.mpr Module.finrank_pos) le_rfl
    rw [SpectralShortWalk.countingL2_real]
    calc
      _ ≤ Real.sqrt ((q:ℝ)^3)*(q:ℝ)^(-(3/2:ℝ)+θ/4) := mul_le_mul (Real.sqrt_le_sqrt hcard)
        (hn H hsq hsize hsmooth) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [hroot,←Real.rpow_add hp]; congr 1; ring
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hp.le _) hP.ne').mp
  apply hpow.trans
  calc
    _ ≤ (q:ℝ)^(θ/4)/Real.sqrt ((q:ℝ)^θ) := div_le_div_of_nonneg_left (Real.rpow_nonneg hp.le _)
      (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)) (Real.sqrt_le_sqrt hdim)
    _ = ((q:ℝ)^(-ε))^P := by
      rw [hs,←Real.rpow_sub hp,←Real.rpow_mul_natCast hp.le]
      congr 1; dsimp [ε]; field_simp; ring

/-- With shifts from `0` through `floor(q^κ)`, the only arithmetic restriction on
a modulus with exponents at most `L` is a bound on each complete prime power. -/
theorem eventual_dimension_short_power (L : ℕ) (κ θ : ℝ) (hκ : 0<κ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q],
      SquarefreeBlocks.bounded L q → (∀ p∈q.primeFactors,((p^q.factorization p:ℕ):ℝ)≤(q:ℝ)^(κ/4)) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL q) V),
        Unitary ρ → Irreducible ρ → (q:ℝ)^θ≤Module.finrank ℂ V →
        ‖operator ρ (sigma (⌊(q:ℝ)^κ⌋₊+1) q)‖≤(q:ℝ)^(-ε) := by
  obtain ⟨r,hr⟩ := exists_nat_ge (4/κ)
  have hrp : 0<r := Nat.cast_pos.mp ((div_pos (by norm_num) hκ).trans_le hr)
  have hk : 4≤κ*(r:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hκ).mp hr
  obtain ⟨ε,hε,h⟩ := eventual_dimension_decay_power.{u} L r hrp θ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with q hn hq
  intro _ hsq hsmooth
  let H := ⌊(q:ℝ)^κ⌋₊+1
  have hQ : (1:ℝ)≤q := by exact_mod_cast hq
  have hp : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hf : (q:ℝ)^κ≤(H:ℝ) := by dsimp [H]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hsize : q^4≤H^r := by
    have he : (q:ℝ)^4≤(H:ℝ)^r := calc
      _ = (q:ℝ)^(4:ℝ) := (Real.rpow_ofNat _ 4).symm
      _ ≤ (q:ℝ)^(κ*(r:ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ hk
      _ = ((q:ℝ)^κ)^r := Real.rpow_mul_natCast hp.le κ r
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hf r
    exact_mod_cast he
  have hprime (p : ℕ) (hmem : p∈q.primeFactors) : (p^q.factorization p)^4≤H := by
    have he : ((p^q.factorization p:ℕ):ℝ)^4≤(H:ℝ) := calc
      _ ≤ ((q:ℝ)^(κ/4))^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hsmooth p hmem) 4
      _ = (q:ℝ)^κ := by rw [←Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
      _ ≤ _ := hf
    exact_mod_cast he
  intro V _ _ _ _ ρ hu hi hdim
  exact hn H hsq hsize hprime ρ hu hi hdim

private theorem squarefree_atom_le {q p : ℕ} (hs : Squarefree q) (hp : p∈q.primeFactors) : p^q.factorization p≤p := by
  simpa using Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hs.natFactorization_le_one p)

theorem eventual_flattening_squarefree (r : ℕ) (hr : 0<r) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (H : ℕ) [NeZero H],
      Squarefree q → q^4≤H^r → (∀ p∈q.primeFactors,p^4≤H) →
      l2 (doubles (empirical (shortWalk H q)) k)≤(q:ℝ)^(-(3/2:ℝ)+ζ) := by
  obtain ⟨k,h⟩ := eventual_flattening_power 1 r hr ζ hζ
  refine ⟨k,?_⟩
  filter_upwards [h] with q he
  intro _ H _ hs hsize hsm
  exact he H hs.natFactorization_le_one hsize (fun p hp => (Nat.pow_le_pow_left (squarefree_atom_le hs hp) 4).trans (hsm p hp))

theorem eventual_dimension_decay (r : ℕ) (hr : 0<r) (θ : ℝ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (H : ℕ) [NeZero H],
      Squarefree q → q^4≤H^r → (∀ p∈q.primeFactors,p^4≤H) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL q) V),
        Unitary ρ → Irreducible ρ → (q:ℝ)^θ≤Module.finrank ℂ V →
        ‖operator ρ (sigma H q)‖≤(q:ℝ)^(-ε) := by
  obtain ⟨ε,hε,h⟩ := eventual_dimension_decay_power.{u} 1 r hr θ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with q he
  intro _ H _ hs hsize hsm V _ _ _ _ ρ hu hi hd
  exact he H hs.natFactorization_le_one hsize (fun p hp => (Nat.pow_le_pow_left (squarefree_atom_le hs hp) 4).trans (hsm p hp)) ρ hu hi hd

theorem eventual_dimension_short (κ θ : ℝ) (hκ : 0<κ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q],
      Squarefree q → (∀ p∈q.primeFactors,(p:ℝ)≤(q:ℝ)^(κ/4)) →
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (SL q) V),
        Unitary ρ → Irreducible ρ → (q:ℝ)^θ≤Module.finrank ℂ V →
        ‖operator ρ (sigma (⌊(q:ℝ)^κ⌋₊+1) q)‖≤(q:ℝ)^(-ε) := by
  obtain ⟨ε,hε,h⟩ := eventual_dimension_short_power.{u} 1 κ θ hκ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with q he
  intro _ hs hsm V _ _ _ _ ρ hu hi hd
  apply he hs.natFactorization_le_one _ ρ hu hi hd
  intro p hp
  exact (Nat.cast_le.mpr (squarefree_atom_le hs hp)).trans (hsm p hp)

end
end Dedekind.BlockGrowth
