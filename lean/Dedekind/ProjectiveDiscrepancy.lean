import Dedekind.ProjectiveFibers

/-! # Low-conductor conditional means of affine interval tests -/

open Finset
open scoped Classical

namespace Dedekind.ProjectiveFibers

noncomputable section

private def meshPrefix (N : ℕ) (u z : ℝ) : Finset (Fin N) :=
  univ.filter fun t => (t.val:ℝ)+u < z

private theorem prefix_error {N : ℕ} {u z : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hz : 0 ≤ z) (hN : z ≤ N) : |((meshPrefix N u z).card:ℝ)-z| ≤ 1 := by
  have hc (m : ℕ) (hm : m ≤ N) : ((univ : Finset (Fin N)).filter (fun t => t.val < m)).card=m := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_fin_lt_of_le hm
  have hlo : ⌊z⌋₊ ≤ (meshPrefix N u z).card := by
    rw [←hc ⌊z⌋₊ (by exact_mod_cast (Nat.floor_le hz).trans hN)]
    apply card_le_card
    intro t ht
    have hi : t.val < ⌊z⌋₊ := (mem_filter.mp ht).2
    have hh : (t.val:ℝ)+1 ≤ (⌊z⌋₊:ℝ) := by exact_mod_cast hi
    exact mem_filter.mpr ⟨mem_univ _,by linarith [Nat.floor_le hz]⟩
  have hhi : (meshPrefix N u z).card ≤ ⌈z⌉₊ := by
    rw [←hc ⌈z⌉₊ (Nat.ceil_le.mpr hN)]
    apply card_le_card
    intro t ht
    have hi := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,Nat.lt_ceil.mpr (by linarith)⟩
  have lo : (⌊z⌋₊:ℝ) ≤ (meshPrefix N u z).card := by exact_mod_cast hlo
  have hi : ((meshPrefix N u z).card:ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith [Nat.ceil_lt_add_one hz,Nat.lt_floor_add_one z]

private def meshInterval (N : ℕ) (u l r : ℝ) : Finset (Fin N) :=
  univ.filter fun t => (N:ℝ)*l ≤ (t.val:ℝ)+u ∧ (t.val:ℝ)+u < (N:ℝ)*r

private theorem mesh_error (N : ℕ) {u l r : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |((meshInterval N u l r).card:ℝ)-(N:ℝ)*(r-l)| ≤ 2 := by
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have ll := prefix_error (N:=N) hu hu' (mul_nonneg hn hl)
    (mul_le_of_le_one_right hn (hlr.trans hr))
  have rr := prefix_error (N:=N) hu hu' (mul_nonneg hn (hl.trans hlr)) (mul_le_of_le_one_right hn hr)
  have sub : meshPrefix N u ((N:ℝ)*l) ⊆ meshPrefix N u ((N:ℝ)*r) := fun _ ht =>
    mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).trans_le (mul_le_mul_of_nonneg_left hlr hn)⟩
  have he : meshInterval N u l r = meshPrefix N u ((N:ℝ)*r) \ meshPrefix N u ((N:ℝ)*l) := by
    ext t
    simp [meshInterval, meshPrefix, and_comm]
  rw [he,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),abs_le]
  obtain ⟨ll₁,ll₂⟩ := abs_le.mp ll
  obtain ⟨rr₁,rr₂⟩ := abs_le.mp rr
  constructor <;> linarith

abbrev AffineLifts {M k : ℕ} (h : k ∣ M) (P : Line k) :=
  {x : ZMod M // reduce h (affine x)=P}

abbrev AllLifts {M k : ℕ} (h : k ∣ M) (P : Line k) :=
  {Q : Line M // reduce h Q=P}

def fiberInterval {M k : ℕ} [NeZero M] (h : k ∣ M) (P : Line k) (l r : ℝ) :
    Finset (AffineLifts h P) :=
  univ.filter fun x => l ≤ (x.val.val:ℝ)/M ∧ (x.val.val:ℝ)/M < r

private theorem mesh_coordinate {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M)
    (y : ZMod k) (t : Fin (M/k)) :
    ((((affineFiberEquiv h y t).val.val:ℕ):ℝ)/(M:ℝ))*((M/k:ℕ):ℝ) =
      (t.val:ℝ)+(y.val:ℝ)/k := by
  have hm : y.val+k*t.val < M := calc
    _ < k*(t.val+1) := by rw [Nat.mul_add_one]; have hy:=y.val_lt; omega
    _ ≤ k*(M/k) := Nat.mul_le_mul_left k t.isLt
    _ = M := Nat.mul_div_cancel' h
  change (((((y.val+k*t.val:ℕ):ZMod M).val:ℕ):ℝ)/(M:ℝ))*_ = _
  rw [ZMod.val_cast_of_lt hm,Nat.cast_div h (Nat.cast_ne_zero.mpr (NeZero.ne k))]
  push_cast
  have hM : (M:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hk : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp [hM,hk]
  ring

theorem affine_interval_error {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M)
    (y : ZMod k) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |((fiberInterval h (affine y) l r).card:ℝ)-((M/k:ℕ):ℝ)*(r-l)| ≤ 2 := by
  have hT : (0:ℝ) < (M/k:ℕ) := Nat.cast_pos.mpr (Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos M) h) (NeZero.pos k))
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have he : (meshInterval (M/k) ((y.val:ℝ)/k) l r).card =
      (fiberInterval h (affine y) l r).card := by
    apply Finset.card_equiv (affineFiberEquiv h y)
    intro t
    simp only [meshInterval,fiberInterval,mem_filter,mem_univ,true_and]
    rw [←mesh_coordinate h y t, mul_comm ((M/k:ℕ):ℝ) l, mul_comm ((M/k:ℕ):ℝ) r,
      mul_le_mul_iff_left₀ hT,mul_lt_mul_iff_left₀ hT]
  rw [←he]
  exact mesh_error _ (by positivity) ((div_lt_one hk).mpr (by exact_mod_cast y.val_lt)) hl hlr hr

/-- Uniform mean on the full projective reduction fiber of the centered
indicator of [l,r) on the affine chart, extended by zero elsewhere. -/
def centeredFiberMean {M k : ℕ} [NeZero M] (h : k ∣ M) (P : Line k) (l r : ℝ) : ℝ :=
  (((fiberInterval h P l r).card:ℝ)-(Nat.card (AffineLifts h P):ℝ)*(r-l))/
    Nat.card (AllLifts h P)

/-- An observable on the affine chart, extended by zero to the whole line. -/
def affineExtension {M : ℕ} (f : ZMod M → ℝ) (Q : Line M) : ℝ :=
  if h : Q ∈ Set.range affine then f (Classical.choose h) else 0

@[simp] theorem extension_affine {M : ℕ} (f : ZMod M → ℝ) (x : ZMod M) :
    affineExtension f (affine x) = f x := by
  have h : affine x ∈ Set.range affine := ⟨x,rfl⟩
  rw [affineExtension,dif_pos h,affine_injective M (Classical.choose_spec h)]

private def fiberEmbedding {k M : ℕ} (h : k ∣ M) (P : Line k) : AffineLifts h P ↪ AllLifts h P where
  toFun x := ⟨affine x.val,x.property⟩
  inj' _ _ hxy := Subtype.ext (affine_injective M (congrArg Subtype.val hxy))

private theorem sum_fiber_extension {M k : ℕ} [NeZero M] (h : k ∣ M) (P : Line k)
    (f : ZMod M → ℝ) :
    ∑ Q : AllLifts h P, affineExtension f Q.val = ∑ x : AffineLifts h P, f x.val := by
  let e := fiberEmbedding h P
  let S := (univ : Finset (AffineLifts h P)).map e
  calc
    _ = ∑ Q ∈ S, affineExtension f Q.val := by
      symm
      apply sum_subset (subset_univ _)
      intro Q _ hQ
      have hn : Q.val ∉ Set.range affine := by
        rintro ⟨x,hx⟩
        apply hQ
        refine mem_map.mpr ⟨⟨x,hx ▸ Q.property⟩,mem_univ _,?_⟩
        exact Subtype.ext hx
      simp [affineExtension,hn]
    _ = _ := by
      simp only [S,Finset.sum_map, e, fiberEmbedding,Function.Embedding.coeFn_mk, extension_affine]

/-- The expression defining the centered mean is the actual uniform
conditional average on the entire projective fiber. -/
theorem centeredFiberMean_eq_average {M k : ℕ} [NeZero M] (h : k ∣ M) (P : Line k)
    (l r : ℝ) :
    centeredFiberMean h P l r =
      (∑ Q : AllLifts h P, affineExtension (fun x : ZMod M =>
        (if l ≤ (x.val:ℝ)/M ∧ (x.val:ℝ)/M < r then 1 else 0)-(r-l)) Q.val)/
        Nat.card (AllLifts h P) := by
  rw [sum_fiber_extension,Finset.sum_sub_distrib]
  simp [centeredFiberMean,fiberInterval,Nat.card_eq_fintype_card,Finset.sum_boole,nsmul_eq_mul,mul_sub]

theorem centered_fiber_bound {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M)
    (P : Line k) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    |centeredFiberMean h P l r| ≤ 2*(k:ℝ)/M := by
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  by_cases he : P ∈ Set.range affine
  · obtain ⟨y,rfl⟩ := he
    let A := AllLifts h (affine y)
    let e (x : AffineLifts h (affine y)) : A := ⟨affine x.val,x.property⟩
    have he' : Function.Injective e := fun x y hxy =>
      Subtype.ext (affine_injective M (congrArg Subtype.val hxy))
    have hcard := Nat.card_le_card_of_injective e he'
    rw [affine_fiber_card] at hcard
    have hT : (0:ℝ) < (M/k:ℕ) := Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) h) (NeZero.pos k))
    have hle : ((M/k:ℕ):ℝ) ≤ Nat.card A := by exact_mod_cast hcard
    rw [centeredFiberMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.card A)),affine_fiber_card]
    calc
      _ ≤ 2/((M/k:ℕ):ℝ) := div_le_div₀ (by norm_num) (affine_interval_error h y hl hlr hr) hT hle
      _ = _ := by rw [Nat.cast_div h hk.ne']; field_simp
  · letI := nonaffine_fiber_empty h he
    simp [centeredFiberMean, fiberInterval,show 0 ≤ 2*(k:ℝ)/M by positivity]

/-- Finite linear combinations of interval indicators. The cost is the
sum of absolute coefficients, so overlapping intervals are allowed. -/
theorem centered_test_bound {M k : ℕ} [NeZero M] [NeZero k] (h : k ∣ M) (P : Line k)
    {ι : Type*} (S : Finset ι) (w l r : ι → ℝ)
    (hi : ∀ i ∈ S, 0 ≤ l i ∧ l i ≤ r i ∧ r i ≤ 1) :
    |∑ i ∈ S, w i*centeredFiberMean h P (l i) (r i)| ≤ (∑ i ∈ S, |w i|)*(2*(k:ℝ)/M) := by
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hI
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (centered_fiber_bound h P (hi i hI).1 (hi i hI).2.1 (hi i hI).2.2)
    (abs_nonneg _)

end
end Dedekind.ProjectiveFibers
