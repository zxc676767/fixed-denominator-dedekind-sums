import Dedekind.Conductor

/-! # Multiplicative conductor bounds for commuting local actions

A conjugacy orbit contributes a copy of the entire initial eigenspace
at each of its eigenvalues. Restriction to that space preserves all the
other local actions. This gives the dimension bound by induction without
assuming a classification of irreducible representations of direct products.
-/

open scoped DirectSum

namespace Dedekind.Conductor

open Nonsplit

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem injective_action {G : Type*} [Group G] (ρ : Representation ℂ G V) (g : G) :
    Function.Injective (ρ g) := by
  intro x y h
  have h' := congrArg (ρ g⁻¹) h
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] using h'

theorem square_order_mul_eigenspace_finrank {q : ℕ} [NeZero q] (ρ : Representation ℂ (SL q) V)
    {z : ℂ} (ho : orderOf z = q) (u : (ZMod q)ˣ) :
    orderOf (u ^ 2) * Module.finrank ℂ (Module.End.eigenspace (ρ (upperElement q 1)) z) ≤
      Module.finrank ℂ V := by
  classical
  let A : Module.End ℂ V := ρ (upperElement q 1)
  let E := A.eigenspace z
  let S (i : Fin (orderOf (u^2))) := A.eigenspace (squareWeight z u i)
  have hind : iSupIndep S := A.eigenspaces_iSupIndep.comp (squareWeight_injective z ho u)
  have htotal : (∑ i, Module.finrank ℂ (S i)) ≤ Module.finrank ℂ V := by
    have h := (DirectSum.coeLinearMap S).finrank_le_finrank_of_injective hind.dfinsupp_lsum_injective
    simpa only [Module.finrank_directSum] using h
  have hle (i : Fin (orderOf (u^2))) : Module.finrank ℂ E ≤ Module.finrank ℂ (S i) := by
    let D := ρ (diagonal (u ^ i.val))
    have hmap (x : E) : D x.val ∈ S i := by
      by_cases hx : x.val = 0
      · simp [hx]
      · exact (diagonal_eigenvector ρ (⟨x.property, hx⟩ : A.HasEigenvector z x.val) (u ^ i.val)).1
    let f : E →ₗ[ℂ] S i := (D.comp E.subtype).codRestrict (S i) hmap
    apply f.finrank_le_finrank_of_injective
    intro x y h
    exact Subtype.ext (injective_action ρ (diagonal (u ^ i.val)) (congrArg Subtype.val h))
  calc
    _ = ∑ _i : Fin (orderOf (u^2)), Module.finrank ℂ E := by simp [E, A]
    _ ≤ ∑ i, Module.finrank ℂ (S i) := Finset.sum_le_sum (fun i _ => hle i)
    _ ≤ _ := htotal

variable {ι : Type*} (p n : ι → ℕ) [∀ i, Fact (p i).Prime]

/-- Pairwise commuting local actions multiply their dimension costs on any
subspace where none of the last local kernels fixes a nonzero vector. -/
theorem commuting_local_dimensions (ρ : ∀ i, Representation ℂ (SL (p i ^ (n i + 1))) V)
    (hc : ∀ i j, i ≠ j → ∀ g h, Commute (ρ i g) (ρ j h)) (s : Finset ι)
    (W : Submodule ℂ V) (hW : W ≠ ⊥) (stable : ∀ i ∈ s, ∀ g, W ≤ W.comap (ρ i g))
    (hfixed : ∀ i ∈ s, ∀ v ∈ W, (∀ g, lastReduction (p i) (n i) g = 1 → ρ i g v = v) → v = 0) :
    (∏ i ∈ s, p i ^ (n i + 1)) ≤ 8 ^ s.card * Module.finrank ℂ W := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    simpa using hW
  | @insert i s hi ih =>
    have hmem : i ∈ insert i s := Finset.mem_insert_self ..
    let τ := (ρ i).subrepresentation W (stable i hmem)
    have hlast : ∃ g, lastReduction (p i) (n i) g = 1 ∧ τ g ≠ 1 := by
      by_contra! hall
      apply hW
      apply le_bot_iff.mp
      intro v hv
      change v = 0
      apply hfixed i hmem v hv
      intro g hg
      exact congrArg Subtype.val (LinearMap.congr_fun (hall g hg) (⟨v,hv⟩ : W))
    let A : Module.End ℂ W := τ (upperElement _ 1)
    have hbig : A ^ (p i ^ (n i + 1)) = 1 := by dsimp [A]; rw [← map_pow, upperElement_pow_self, map_one]
    have hsmall : A ^ (p i ^ n i) ≠ 1 := by
      dsimp [A]; rw [← map_pow, upper_pow_nat]; exact upper_detects_last _ _ hlast
    obtain ⟨z, hz, ho⟩ := exists_primitive_eigenvalue (n i) A hbig hsmall
    let E := A.eigenspace z
    let W' := E.map W.subtype
    have hW' : W' ≠ ⊥ := by
      obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
      intro he
      have hv' : v.val ∈ W' := ⟨v, hv.1, rfl⟩
      rw [he, Submodule.mem_bot] at hv'
      exact hv.2 (Subtype.ext hv')
    have hle : W' ≤ W := by rintro _ ⟨v, _, rfl⟩; exact v.property
    have hstable' (j) (hj : j ∈ s) (g) : W' ≤ W'.comap (ρ j g) := by
      rintro _ ⟨v, hv, rfl⟩
      have hw : ρ j g v.val ∈ W := stable j (Finset.mem_insert_of_mem hj) g v.property
      refine ⟨⟨ρ j g v.val, hw⟩, ?_, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      apply Subtype.ext
      have he : ρ i (upperElement _ 1) v.val = z • v.val :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
      have hh := LinearMap.congr_fun (hc i j (fun e => hi (e ▸ hj)) (upperElement _ 1) g).eq v.val
      change ρ i (upperElement _ 1) (ρ j g v.val) = z • ρ j g v.val
      exact hh.trans (by rw [Module.End.mul_apply, he, LinearMap.map_smul])
    have hrest := ih W' hW' hstable' (fun j hj v hv => hfixed j (Finset.mem_insert_of_mem hj) v (hle hv))
    obtain ⟨u, hu⟩ := exists_long_square (p := p i) (n i)
    have hrank : Module.finrank ℂ E = Module.finrank ℂ W' :=
      (E.equivMapOfInjective W.subtype W.injective_subtype).finrank_eq
    have hdim := square_order_mul_eigenspace_finrank τ ho u
    change orderOf (u ^ 2) * Module.finrank ℂ E ≤ Module.finrank ℂ W at hdim
    rw [← hrank] at hrest
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    calc
      _ ≤ (8 * orderOf (u^2)) * (8 ^ s.card * Module.finrank ℂ E) := Nat.mul_le_mul hu hrest
      _ = (8 ^ s.card * 8) * (orderOf (u^2) * Module.finrank ℂ E) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdim

/-- The ordinary invariant-subspace characterization of an irreducible
action. Nonzero dimension is stated separately when needed. -/
def IrreducibleAction {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G U) : Prop :=
  ∀ W : Submodule ℂ U, (∀ g, W ≤ W.comap (ρ g)) → W = ⊥ ∨ W = ⊤

abbrev LocalGroup (i : ι) := SL (p i ^ (n i + 1))

variable [DecidableEq ι]

def coordinateAction (ρ : Representation ℂ (∀ i, LocalGroup p n i) V) (i : ι) :
    Representation ℂ (LocalGroup p n i) V := ρ.comp (MonoidHom.mulSingle (LocalGroup p n) i)

private def fixedLayer (ρ : Representation ℂ (∀ i, LocalGroup p n i) V) (i : ι) : Submodule ℂ V where
  carrier := {v | ∀ g, lastReduction (p i) (n i) g = 1 → coordinateAction p n ρ i g v = v}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb g hg; rw [map_add, ha g hg, hb g hg]
  smul_mem' := by intro c a ha g hg; rw [LinearMap.map_smul, ha g hg]

omit [FiniteDimensional ℂ V] [∀ i, Fact (p i).Prime] in
private theorem fixedLayer_stable (ρ : Representation ℂ (∀ i, LocalGroup p n i) V)
    (i : ι) (u : ∀ j, LocalGroup p n j) : fixedLayer p n ρ i ≤ (fixedLayer p n ρ i).comap (ρ u) := by
  intro v hv g hg
  have he : Pi.mulSingle i g * u = u * Pi.mulSingle i ((u i)⁻¹ * g * u i) := by
    funext j
    by_cases hj : i = j
    · subst j; simp [← mul_assoc]
    · simp [hj]
  have hz : lastReduction (p i) (n i) ((u i)⁻¹ * g * u i) = 1 := by simp [hg]
  change ρ (Pi.mulSingle i g) (ρ u v) = ρ u v
  calc
    _ = ρ (Pi.mulSingle i g * u) v := by rw [map_mul]; rfl
    _ = ρ u (coordinateAction p n ρ i ((u i)⁻¹ * g * u i) v) := by rw [he, map_mul]; rfl
    _ = _ := by rw [hv _ hz]

/-- For an irreducible representation of the product, all detected last
layers contribute multiplicatively to the conductor dimension bound. -/
theorem product_dimension [Nontrivial V] (ρ : Representation ℂ (∀ i, LocalGroup p n i) V)
    (hirr : IrreducibleAction ρ) (s : Finset ι)
    (hdet : ∀ i ∈ s, ∃ g, lastReduction (p i) (n i) g = 1 ∧ coordinateAction p n ρ i g ≠ 1) :
    (∏ i ∈ s, p i ^ (n i + 1)) ≤ 8 ^ s.card * Module.finrank ℂ V := by
  have hc (i j : ι) (hij : i ≠ j) (g : LocalGroup p n i) (h : LocalGroup p n j) :
      Commute (coordinateAction p n ρ i g) (coordinateAction p n ρ j h) :=
    (Pi.mulSingle_commute (f := LocalGroup p n) hij g h).map ρ
  have hfix (i) (hi : i ∈ s) (v : V)
      (hv : ∀ g, lastReduction (p i) (n i) g = 1 → coordinateAction p n ρ i g v = v) : v = 0 := by
    have hv' : v ∈ fixedLayer p n ρ i := hv
    obtain hbot | htop := hirr _ (fixedLayer_stable p n ρ i)
    · simpa [hbot] using hv'
    · obtain ⟨g,hg,hne⟩ := hdet i hi
      exfalso
      apply hne
      ext x
      have hx : x ∈ fixedLayer p n ρ i := by rw [htop]; exact Submodule.mem_top
      exact hx g hg
  simpa only [finrank_top] using commuting_local_dimensions p n (coordinateAction p n ρ) hc s
    ⊤ top_ne_bot (by simp) (fun i hi v _ => hfix i hi v)

/-! ## The arithmetic CRT base -/

/-- The canonical Chinese-remainder identification of the determinant-one
group, assembled from the ring CRT on the actual entries. -/
noncomputable def finiteSLCRT [Fintype ι] (q : ι → ℕ) (hc : Pairwise (fun i j => (q i).Coprime (q j))) :
    SL (∏ i, q i) ≃* (∀ i, SL (q i)) := by
  let e := ZMod.prodEquivPi q hc
  let r (i) := (Pi.evalRingHom (fun j => ZMod (q j)) i).comp e.toRingHom
  let π : SL (∏ i, q i) →* (∀ i, SL (q i)) := Pi.monoidHom (fun i => Matrix.SpecialLinearGroup.map (r i))
  apply MulEquiv.ofBijective π
  constructor
  · intro x y he
    apply Subtype.ext
    ext a b
    apply e.injective
    funext i
    exact congrArg (fun z : (∀ i, SL (q i)) => (z i).val a b) he
  · intro g
    let B : Mat (ZMod (∏ i, q i)) := fun a b => e.symm (fun i => (g i).val a b)
    have hB (i) : (r i).mapMatrix B = (g i).val := by
      ext a b
      exact congrFun (e.apply_symm_apply (fun j => (g j).val a b)) i
    have hd : B.det = 1 := by
      apply e.injective
      rw [map_one]
      funext i
      change r i B.det = 1
      rw [(r i).map_det, hB, (g i).prop]
    exact ⟨⟨B,hd⟩, funext fun i => Subtype.ext (hB i)⟩

variable [Fintype ι]

noncomputable def arithmeticFactor
    (hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1)))) (i : ι) :
    LocalGroup p n i →* SL (∏ j, p j ^ (n j+1)) :=
  (finiteSLCRT _ hc).symm.toMonoidHom.comp (MonoidHom.mulSingle (LocalGroup p n) i)

/-- The multiplicative primitive-dimension bound for a true arithmetic
modulus. The detected subset may omit all components of trivial conductor. -/
theorem mixed_modulus_dimension [Nontrivial V]
    (hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1))))
    (ρ : Representation ℂ (SL (∏ i, p i ^ (n i+1))) V) (hirr : IrreducibleAction ρ)
    (s : Finset ι) (hdet : ∀ i ∈ s, ∃ g, lastReduction (p i) (n i) g = 1 ∧
      ρ (arithmeticFactor p n hc i g) ≠ 1) :
    (∏ i ∈ s, p i ^ (n i + 1)) ≤ 8 ^ s.card * Module.finrank ℂ V := by
  let e := finiteSLCRT (fun i => p i ^ (n i+1)) hc
  let τ := ρ.comp e.symm.toMonoidHom
  have hτ : IrreducibleAction τ := by
    intro W hW
    apply hirr
    intro g
    have hh := hW (e g)
    simpa [τ] using hh
  exact product_dimension p n τ hτ s hdet

/-- A finite-dimensional irreducible component of a function space has the
mixed conductor bound as soon as each listed last layer moves an actual
function in that component. -/
theorem mixed_function_component_dimension {X : Type*}
    (hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1))))
    (ρ : Representation ℂ (SL (∏ i, p i ^ (n i+1))) (X → ℂ))
    (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] (hW : W ≠ ⊥)
    (stable : ∀ g, W ≤ W.comap (ρ g)) (hirr : IrreducibleAction (ρ.subrepresentation W stable))
    (s : Finset ι) (hdet : ∀ i ∈ s, ∃ g, lastReduction (p i) (n i) g = 1 ∧
      ∃ f ∈ W, ∃ x, (ρ (arithmeticFactor p n hc i g) f) x ≠ f x) :
    (∏ i ∈ s, p i ^ (n i + 1)) ≤ 8 ^ s.card * Module.finrank ℂ W := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  apply mixed_modulus_dimension p n hc (ρ.subrepresentation W stable) hirr s
  intro i hi
  obtain ⟨g, hg, f, hf, x, hfx⟩ := hdet i hi
  refine ⟨g, hg, fun he => hfx ?_⟩
  exact congrFun (congrArg Subtype.val (LinearMap.congr_fun he (⟨f,hf⟩ : W))) x

omit [Fintype ι] in
/-- Explicit form of the subpower loss from the number of distinct primes.
For every positive integer `k`, the constant on the right depends only on
`k` and the conductor product has exponent exactly one. -/
theorem conductor_loss_power
    (hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1))))
    (s : Finset ι) (k : ℕ) :
    (8 ^ s.card) ^ k ≤ (8 ^ k) ^ (8 ^ k) * (∏ i ∈ s, p i ^ (n i + 1)) := by
  classical
  let b := 8 ^ k
  let small := s.filter (fun i => p i < b)
  let large := s.filter (fun i => ¬p i < b)
  let Q (i : ι) := p i ^ (n i + 1)
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have he := Nat.eq_one_of_dvd_coprimes (hc hne) (dvd_pow_self _ (Nat.succ_ne_zero _))
      (show p i ∣ p j ^ (n j+1) by rw [hij]; exact dvd_pow_self _ (Nat.succ_ne_zero _))
    exact (Fact.out : (p i).Prime).ne_one he
  have hcount : small.card ≤ b := by
    have hmap : Set.MapsTo p (small : Set ι) (Finset.range b : Set ℕ) := fun _ hi =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    simpa using Finset.card_le_card_of_injOn p hmap hinj.injOn
  have hcard : small.card + large.card = s.card := Finset.filter_card_add_filter_neg_card_eq_card ..
  have hsplit : (∏ i ∈ small, Q i) * (∏ i ∈ large, Q i) = ∏ i ∈ s, Q i :=
    Finset.prod_filter_mul_prod_filter_not s _ _
  have hlarge : b ^ large.card ≤ ∏ i ∈ large, Q i := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro i hi
    have hbi := Nat.le_of_not_gt (Finset.mem_filter.mp hi).2
    exact hbi.trans (Nat.le_of_dvd (pow_pos (Fact.out : (p i).Prime).pos _) (dvd_pow_self _ (Nat.succ_ne_zero _)))
  have hpos : 0 < ∏ i ∈ small, Q i := Finset.prod_pos (fun i _ => pow_pos (Fact.out : (p i).Prime).pos _)
  have hbound : b ^ large.card ≤ ∏ i ∈ s, Q i := hlarge.trans (hsplit ▸ Nat.le_mul_of_pos_left _ hpos)
  calc
    _ = b ^ s.card := by dsimp [b]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = b ^ small.card * b ^ large.card := by rw [← pow_add, hcard]
    _ ≤ _ := Nat.mul_le_mul (pow_le_pow_right₀ (show 1 ≤ b from pow_pos (by decide : 0 < 8) k) hcount) hbound

/-- The exact dimension estimate yields a uniform near-linear power bound
with an explicit integer constant, also when the conductor varies. -/
theorem high_conductor_power [Nontrivial V]
    (hc : Pairwise (fun i j => (p i ^ (n i+1)).Coprime (p j ^ (n j+1))))
    (ρ : Representation ℂ (SL (∏ i, p i ^ (n i+1))) V) (hirr : IrreducibleAction ρ)
    (s : Finset ι) (hdet : ∀ i ∈ s, ∃ g, lastReduction (p i) (n i) g = 1 ∧
      ρ (arithmeticFactor p n hc i g) ≠ 1) (k : ℕ) :
    (∏ i ∈ s, p i ^ (n i + 1)) ^ k ≤
      (8 ^ (k+1)) ^ (8 ^ (k+1)) * Module.finrank ℂ V ^ (k+1) := by
  let D := ∏ i ∈ s, p i ^ (n i + 1)
  have hD : 0 < D := Finset.prod_pos (fun i _ => pow_pos (Fact.out : (p i).Prime).pos _)
  have hdim := mixed_modulus_dimension p n hc ρ hirr s hdet
  have hp := Nat.pow_le_pow_left hdim (k+1)
  rw [mul_pow] at hp
  have hcost := conductor_loss_power p n hc s (k+1)
  have hh := hp.trans (Nat.mul_le_mul_right _ hcost)
  change D ^ (k+1) ≤ ((8 ^ (k+1)) ^ (8 ^ (k+1)) * D) * Module.finrank ℂ V ^ (k+1) at hh
  rw [pow_succ, mul_right_comm _ D] at hh
  exact Nat.le_of_mul_le_mul_right hh hD

end Dedekind.Conductor
