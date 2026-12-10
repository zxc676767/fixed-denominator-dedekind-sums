import Dedekind.DenseRingConductor

/-! # The sixteenth convolution has full support -/

open scoped ComplexConjugate
namespace Dedekind.DenseRing

variable {M : ℕ} [NeZero M]

private theorem freq_class_card (d : ℕ) :
    ((Finset.univ : Finset (ZMod M)).filter (fun r => addOrderOf r = d)).card ≤ d := by
  by_cases hd : d ∣ M
  · have hc := IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod M) (by simpa only [ZMod.card] using hd)
    exact hc.le.trans (Nat.totient_le _)
  · have he : ((Finset.univ : Finset (ZMod M)).filter (fun r => addOrderOf r = d)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact hd ((Finset.mem_filter.mp hr).2 ▸ conductor_dvd r)
    simp [he]

private theorem reciprocal_telescope (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 2 N, ((1 : ℝ)/((d : ℝ)-1) - 1/d)) = 1 - 1/(N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Summing over exact conductors uses the cyclic group cardinality at each
order. The comparison is with a finite telescoping sum, uniformly in `M`. -/
theorem conductor_tail_lt_one (a : ZMod M → ℝ)
    (ha : ∀ r ≠ 0, (addOrderOf r : ℝ)^4 * a r ≤ 1) :
    (∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0, a r) < 1 := by
  let S := (Finset.univ : Finset (ZMod M)).erase 0
  have maps : ∀ r ∈ S, addOrderOf r ∈ Finset.Icc 2 M := by
    intro r hr
    have hn : r ≠ 0 := (Finset.mem_erase.mp hr).1
    have hord : addOrderOf r ≠ 1 := by
      intro h
      have hzero := addOrderOf_nsmul_eq_zero r
      rw [h, one_nsmul] at hzero
      exact hn hzero
    exact Finset.mem_Icc.mpr ⟨by have := addOrderOf_pos r; omega, Nat.le_of_dvd (NeZero.pos M) (conductor_dvd r)⟩
  have groupBound (d : ℕ) (hd : d ∈ Finset.Icc 2 M) :
      (∑ r ∈ S.filter (fun r => addOrderOf r = d), a r) ≤ 1/((d : ℝ)-1) - 1/d := by
    have hd₂ := (Finset.mem_Icc.mp hd).1
    have hp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hm : (0 : ℝ) < (d : ℝ)-1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd₂
      linarith
    have hc : (S.filter (fun r => addOrderOf r = d)).card ≤ d := by
      refine (Finset.card_le_card ?_).trans (freq_class_card d)
      exact Finset.filter_subset_filter _ (Finset.subset_univ S)
    calc
      _ ≤ ∑ _r ∈ S.filter (fun r => addOrderOf r = d), 1/(d : ℝ)^4 := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp hr
        have hh := ha r (Finset.mem_erase.mp hs).1
        rw [he] at hh
        apply (le_div_iff₀ (pow_pos hp 4)).mpr
        simpa only [mul_comm] using hh
      _ ≤ (d : ℝ) * (1/(d : ℝ)^4) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith [sq_nonneg ((d : ℝ)-1), sq_nonneg (d : ℝ), mul_self_nonneg (d : ℝ)]
  calc
    _ = ∑ d ∈ Finset.Icc 2 M, ∑ r ∈ S.filter (fun r => addOrderOf r = d), a r :=
      (Finset.sum_fiberwise_of_maps_to maps a).symm
    _ ≤ ∑ d ∈ Finset.Icc 2 M, ((1 : ℝ)/((d : ℝ)-1) - 1/d) := Finset.sum_le_sum groupBound
    _ = 1 - 1/(M : ℝ) := reciprocal_telescope M (NeZero.pos M)
    _ < 1 := by
      have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
      linarith [one_div_pos.mpr hM]

private theorem inverse_nonzero (f : ZMod M → ℂ) (hzero : transform ZMod.stdAddChar f 0 = 1)
    (htail : (∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0, ‖transform ZMod.stdAddChar f r‖) < 1)
    (t : ZMod M) : f t ≠ 0 := by
  intro ht
  let c (r : ZMod M) := transform ZMod.stdAddChar f r * conj (ZMod.stdAddChar (r*t))
  have delta (r : ZMod M) : transform ZMod.stdAddChar (fun z => if z = t then (1 : ℂ) else 0) r =
      ZMod.stdAddChar (r*t) := by simp [transform]
  have gram := transform_gram ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar M) f
    (fun z => if z = t then (1 : ℂ) else 0)
  simp_rw [delta] at gram
  have hs : (∑ r : ZMod M, c r) = 0 := by simpa [c, ht] using gram
  have h0 : c 0 = 1 := by simp [c, hzero]
  have h := Finset.sum_erase_add (Finset.univ : Finset (ZMod M)) c (Finset.mem_univ 0)
  rw [hs, h0] at h
  have heq : (∑ r ∈ (Finset.univ : Finset (ZMod M)).erase 0, c r) = -1 := eq_neg_of_add_eq_zero_left h
  have hnorm := norm_sum_le ((Finset.univ : Finset (ZMod M)).erase 0) c
  rw [heq] at hnorm
  simp only [norm_neg, norm_one, c, norm_mul, RCLike.norm_conj, AddChar.norm_apply, mul_one] at hnorm
  linarith

noncomputable def walk {ι : Type*} (S : Finset ι) (X : ι → ZMod M) : ℕ → ZMod M → ℂ
  | 0, t => if t = 0 then 1 else 0
  | n+1, t => (S.card : ℂ)⁻¹ * ∑ i ∈ S, walk S X n (t-X i)

private theorem transform_shift (χ : AddChar (ZMod M) ℂ) (f : ZMod M → ℂ) (r v : ZMod M) :
    transform χ (fun z => f (z-v)) r = χ (r*v) * transform χ f r := by
  have h := Equiv.sum_comp (Equiv.addRight v) (fun z : ZMod M => χ (r*z)*f (z-v))
  unfold transform
  calc
    _ = ∑ z : ZMod M, χ (r*(z+v))*f z := by simpa using h.symm
    _ = _ := by
      simp only [Finset.mul_sum, mul_add, AddChar.map_add_eq_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem walk_transform {ι : Type*} (S : Finset ι) (X : ι → ZMod M) (r : ZMod M) (n : ℕ) :
    transform ZMod.stdAddChar (walk S X n) r =
      (transform ZMod.stdAddChar (fun z => (empirical S X z : ℂ)) r)^n := by
  let χ : AddChar (ZMod M) ℂ := ZMod.stdAddChar
  have base := empirical_integral S X (fun z => χ (r*z))
  have mass : transform χ (fun z => (empirical S X z : ℂ)) r = (S.card : ℂ)⁻¹ * ∑ i ∈ S, χ (r*X i) := by
    simpa only [transform, mul_comm (χ _)] using base
  induction n with
  | zero => simp [transform, walk]
  | succ n ih =>
    change transform χ (walk S X (n+1)) r = (transform χ (fun z => (empirical S X z : ℂ)) r)^(n+1)
    calc
      _ = (S.card : ℂ)⁻¹ * ∑ i ∈ S, transform χ (fun z => walk S X n (z-X i)) r := by
        unfold transform
        simp only [walk, mul_left_comm (χ _) (S.card : ℂ)⁻¹, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        simp_rw [transform_shift, ← Finset.sum_mul]
        rw [← mul_assoc, ← mass, ih, pow_succ']

omit [NeZero M] in
private theorem walk_witness {ι : Type*} (S : Finset ι) (X : ι → ZMod M) (n : ℕ) (t : ZMod M)
    (h : walk S X n t ≠ 0) : ∃ l : List ι, l.length = n ∧ (∀ i ∈ l, i ∈ S) ∧ (l.map X).sum = t := by
  induction n generalizing t with
  | zero =>
    have ht : t = 0 := by by_contra hn; simp [walk, hn] at h
    exact ⟨[], rfl, by simp, by simp [ht]⟩
  | succ n ih =>
    have hs : (∑ i ∈ S, walk S X n (t-X i)) ≠ 0 := by
      intro hz; exact h (by simp [walk, hz])
    obtain ⟨i, hi, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨l, hl, hmem, hval⟩ := ih (t-X i) hv
    refine ⟨i::l, by simp [hl], ?_, ?_⟩
    · simpa using And.intro hi hmem
    · simp [hval]

/-- The Fourier estimates at the exact conductors force every residue to be
represented by a sum of exactly sixteen samples. -/
theorem sixteen_samples_cover {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (X : ι → ZMod M)
    (hfreq : ∀ r ≠ 0, (addOrderOf r : ℝ)^4 *
      ‖transform ZMod.stdAddChar (fun z => (empirical S X z : ℂ)) r‖^16 ≤ 1) (t : ZMod M) :
    ∃ l : List ι, l.length = 16 ∧ (∀ i ∈ l, i ∈ S) ∧ (l.map X).sum = t := by
  apply walk_witness
  apply inverse_nonzero
  · rw [walk_transform]
    have hs : (∑ z : ZMod M, (empirical S X z : ℂ)) = 1 := by exact_mod_cast empirical_total S hS X
    simp [transform, hs]
  · simp_rw [walk_transform, norm_pow]
    exact conductor_tail_lt_one _ hfreq

end Dedekind.DenseRing
