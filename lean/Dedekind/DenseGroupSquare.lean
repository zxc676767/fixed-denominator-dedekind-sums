import Dedekind.DenseGroupWord

/-! # The cost of squares in the diagonal torus at arbitrary modulus -/

open scoped Classical Pointwise
namespace Dedekind.DenseGroup
open Dedekind.Nonsplit

noncomputable section

abbrev squareHom (G : Type*) [CommGroup G] : G →* G := powMonoidHom 2

abbrev unitSquareCount (M : ℕ) : ℕ := Nat.card (squareHom (ZMod M)ˣ).range

private theorem square_order_le_range {G : Type*} [CommGroup G] [Finite G] (u : G) :
    orderOf (u^2) ≤ Nat.card (squareHom G).range := by
  let f (i : Fin (orderOf (u^2))) : (squareHom G).range :=
    ⟨(u^2)^i.val, u^i.val, by change (u^i.val)^2=(u^2)^i.val; rw [← pow_mul, ← pow_mul, Nat.mul_comm]⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (pow_injOn_Iio_orderOf (x:=u^2) i.isLt j.isLt (congrArg Subtype.val hij))
  simpa using Nat.card_le_card_of_injective f hf

private theorem unitSquareCount_mul {a b : ℕ} (hab : a.Coprime b) [NeZero a] [NeZero b] :
    unitSquareCount a * unitSquareCount b ≤ unitSquareCount (a*b) := by
  let e : (ZMod (a*b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans MulEquiv.prodUnits
  let f (t : (squareHom (ZMod a)ˣ).range × (squareHom (ZMod b)ˣ).range) :
      (squareHom (ZMod (a*b))ˣ).range := ⟨e.symm (t.1.1,t.2.1), by
    obtain ⟨w,hw⟩ := t.1.property
    obtain ⟨z,hz⟩ := t.2.property
    refine ⟨e.symm (w,z), ?_⟩
    change (e.symm (w,z))^2 = _
    rw [← map_pow]
    exact congrArg e.symm (Prod.ext hw hz)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h := e.symm.injective (congrArg Subtype.val hxy)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hf

/-- A lower bound for the entire square image. Each distinct prime, including
the prime two, costs at most a factor eight. -/
theorem modulus_le_unitSquareCount (M : ℕ) : M ≤ 8^M.primeFactors.card * unitSquareCount M := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => exact Nat.zero_le _
  | one => simpa using (Nat.card_pos : 0 < Nat.card (squareHom (ZMod 1)ˣ).range)
  | prime_pow p n hp hn =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨u,hu⟩ := Conductor.exists_long_square (p:=p) k
    simpa [Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp] using
      hu.trans (Nat.mul_le_mul_left 8 (square_order_le_range u))
  | coprime a b ha hb hab ia ib =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    letI : NeZero a := ⟨ha0⟩
    letI : NeZero b := ⟨hb0⟩
    rw [Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint ((Nat.disjoint_primeFactors ha0 hb0).mpr hab),
      pow_add]
    calc
      a*b ≤ (8^a.primeFactors.card * unitSquareCount a)*(8^b.primeFactors.card * unitSquareCount b) :=
        Nat.mul_le_mul ia ib
      _ = _ * (unitSquareCount a * unitSquareCount b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (unitSquareCount_mul hab)

/-- A subset loses no more than the kernel size under a group homomorphism.
The proof builds the actual injection into the image times the kernel. -/
theorem hom_image_proportion {G H : Type*} [Group G] [Group H] [Fintype G] [DecidableEq H]
    (f : G →* H) (C : Finset G) :
    C.card * Nat.card f.range ≤ (C.image f).card * Fintype.card G := by
  let I := C.image f
  have pre (y : I) : ∃ w : G, f w = y.val := by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp y.property
    exact ⟨w,hw⟩
  let g (x : C) : I := ⟨f x.val,Finset.mem_image_of_mem f x.property⟩
  let embed (x : C) : I × f.ker :=
    ⟨g x, (pre (g x)).choose⁻¹ * x.val, by
      change f ((pre (g x)).choose⁻¹ * x.val) = 1
      rw [map_mul, map_inv, (pre (g x)).choose_spec]
      exact inv_mul_cancel _⟩
  have hinj : Function.Injective embed := by
    intro x y h
    have h₁ : g x = g y := congrArg Prod.fst h
    have h₂ := congrArg (fun z : I × f.ker => z.2.val) h
    change (pre (g x)).choose⁻¹*x.val = (pre (g y)).choose⁻¹*y.val at h₂
    rw [h₁] at h₂
    exact Subtype.ext (mul_left_cancel h₂)
  have h := Nat.card_le_card_of_injective embed hinj
  rw [Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard] at h
  have hk := f.ker.card_mul_index
  rw [Subgroup.index_ker] at hk
  calc
    _ ≤ (I.card * Nat.card f.ker) * Nat.card f.range := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_assoc, hk, Nat.card_eq_fintype_card]

theorem square_density {M : ℕ} [NeZero M] (B : Finset (SL M)) (hb : B.Nonempty) :
    B.card*M ≤ (squareParams B).card * Fintype.card (SL M) * 8^M.primeFactors.card := by
  let f := squareHom (ZMod M)ˣ
  have hi : ((torusParams B).image f).card = (squareParams B).card := by
    rw [← Finset.card_image_of_injective ((torusParams B).image f) Units.val_injective, Finset.image_image]
    rfl
  have ht : (torusParams B).card * unitSquareCount M ≤ (squareParams B).card * Fintype.card (ZMod M)ˣ :=
    (hom_image_proportion f (torusParams B)).trans_eq (congrArg (fun k : ℕ => k*Fintype.card (ZMod M)ˣ) hi)
  have hb' := torus_density B hb
  have hpr : B.card * unitSquareCount M ≤ (squareParams B).card * Fintype.card (SL M) := by
    refine Nat.le_of_mul_le_mul_right (c := Fintype.card (ZMod M)ˣ) ?_ Fintype.card_pos
    calc
      _ = (B.card * Fintype.card (ZMod M)ˣ)*unitSquareCount M := by ring
      _ ≤ ((torusParams B).card*Fintype.card (SL M))*unitSquareCount M := Nat.mul_le_mul_right _ hb'
      _ = ((torusParams B).card*unitSquareCount M)*Fintype.card (SL M) := by ring
      _ ≤ _ := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right (Fintype.card (SL M)) ht
  calc
    _ ≤ B.card * (8^M.primeFactors.card * unitSquareCount M) := Nat.mul_le_mul_left _ (modulus_le_unitSquareCount M)
    _ = (B.card * unitSquareCount M)*8^M.primeFactors.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hpr

theorem square_kernel_bound (M : ℕ) [NeZero M] :
    Nat.card (squareHom (ZMod M)ˣ).ker ≤ 8^M.primeFactors.card := by
  let f := squareHom (ZMod M)ˣ
  have h := f.ker.card_mul_index
  rw [Subgroup.index_ker, Nat.card_eq_fintype_card (α:=(ZMod M)ˣ), ZMod.card_units_eq_totient] at h
  exact Nat.le_of_mul_le_mul_right
    (h.le.trans ((Nat.totient_le M).trans (modulus_le_unitSquareCount M)))
    (Nat.card_pos (α:=f.range))

/-- The prime-factor loss is subpolynomial, with an explicit constant for
every reciprocal integral exponent. -/
theorem prime_factor_loss_power (M n : ℕ) [NeZero M] :
    (8^M.primeFactors.card)^n ≤ (8^n)^(8^n)*M := by
  let T := 8^n
  let A := M.primeFactors.filter (fun p => p<T)
  let B := M.primeFactors.filter (fun p => ¬p<T)
  have hsplit : A.card+B.card=M.primeFactors.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (fun p => p<T)
  have hsize : A.card ≤ T := by
    have hsub : A ⊆ Finset.range T := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hhigh : T^B.card ≤ B.prod id := by
    calc
      _ = ∏ _p ∈ B, T := by simp
      _ ≤ B.prod id := Finset.prod_le_prod' (fun _ hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hprod : B.prod id ∣ M := (Finset.prod_dvd_prod_of_subset B M.primeFactors id (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd M)
  calc
    _ = T^M.primeFactors.card := by simp only [T, ← pow_mul, Nat.mul_comm]
    _ = T^A.card*T^B.card := by rw [← hsplit, pow_add]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by dsimp [T]; positivity) hsize)
      (hhigh.trans (Nat.le_of_dvd (NeZero.pos M) hprod))

end
end Dedekind.DenseGroup
