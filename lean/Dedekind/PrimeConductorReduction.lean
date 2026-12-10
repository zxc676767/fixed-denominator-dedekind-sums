import Dedekind.Conductor
import Dedekind.DenseGroupElimination

/-! # Descent to the actual conductor of a representation in a prime-power tower -/

open scoped Classical Pointwise

namespace Dedekind.PrimeConductorReduction

open Nonsplit (SL)
open DenseGroup (reduction)

noncomputable section

private theorem reduction_upper {a b : ℕ} (h : a∣b) (t : ZMod b) :
    reduction h (DenseGroup.U b t) = DenseGroup.U a ((ZMod.castHom h (ZMod a)) t) := by
  apply Subtype.ext
  change (ZMod.castHom h (ZMod a)).mapMatrix !![1,t;0,1] = !![1,_;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply] <;> exact map_one (ZMod.castHom h (ZMod a))

private theorem reduction_lower {a b : ℕ} (h : a∣b) (t : ZMod b) :
    reduction h (DenseGroup.V b t) = DenseGroup.V a ((ZMod.castHom h (ZMod a)) t) := by
  apply Subtype.ext
  change (ZMod.castHom h (ZMod a)).mapMatrix !![1,0;t,1] = !![1,0;_,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply] <;> exact map_one (ZMod.castHom h (ZMod a))

private theorem subgroup_powers {G : Type*} [Group G] (H : Subgroup G) (j : ℕ) :
    (H : Set G)^j ⊆ H := by
  induction j with
  | zero =>
    intro x hx
    obtain rfl : x=1 := by simpa only [pow_zero,Set.mem_one] using hx
    exact H.one_mem
  | succ j ih =>
    rw [pow_succ]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact H.mul_mem (ih hx) hy

private theorem unit_target (a : ℕ) : Subsingleton (SL (a.gcd (1^2))) := by
  rw [show a.gcd (1^2)=1 by simp]
  refine ⟨fun x y => Subtype.ext ?_⟩
  ext i j
  exact Subsingleton.elim (x.val i j) (y.val i j)

private theorem generated {a : ℕ} [NeZero a] (H : Subgroup (SL a))
    (hu : ∀ t : ZMod a, DenseGroup.U a ((1:ℕ)*t) ∈ H)
    (hl : ∀ t : ZMod a, DenseGroup.V a ((1:ℕ)*t) ∈ H) (g : SL a) : g ∈ H := by
  have hg : reduction (Nat.gcd_dvd_left a (1^2)) g=1 := @Subsingleton.elim _ (unit_target a) _ _
  have hcover := DenseGroup.kernel_subset_seven_shears (M:=a) 1 (H : Set (SL a)) hu hl
  exact subgroup_powers H 7 (hcover (show g∈(reduction (Nat.gcd_dvd_left a (1^2))).ker from hg))

/-- The upper and lower elementary matrices lift entrywise. Relative
elimination at modulus one shows their images generate the entire target. -/
theorem reduction_surjective {a b : ℕ} [NeZero a] (h : a∣b) :
    Function.Surjective (reduction h) := by
  intro g
  apply generated (reduction h).range _ _ g
  · intro t
    obtain ⟨v,hv⟩ := ZMod.castHom_surjective h t
    refine ⟨DenseGroup.U b v,?_⟩
    simpa only [Nat.cast_one,one_mul,hv] using reduction_upper h v
  · intro t
    obtain ⟨v,hv⟩ := ZMod.castHom_surjective h t
    refine ⟨DenseGroup.V b v,?_⟩
    simpa only [Nat.cast_one,one_mul,hv] using reduction_lower h v

theorem reduction_self {a : ℕ} (x : SL a) : reduction (dvd_refl a) x = x := by
  apply Subtype.ext
  ext i j
  change ZMod.castHom (dvd_refl a) (ZMod a) (x.val i j) = x.val i j
  rw [ZMod.castHom_self]; rfl

theorem reduction_comp {a b c : ℕ} [NeZero c] (hab : a∣b) (hbc : b∣c) (x : SL c) :
    reduction hab (reduction hbc x) = reduction (hab.trans hbc) x := by
  apply Subtype.ext
  ext i j
  change ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) (x.val i j)) =
    ZMod.castHom (hab.trans hbc) (ZMod a) (x.val i j)
  rw [← ZMod.natCast_zmod_val (x.val i j),map_natCast,map_natCast,map_natCast]

/-- Factorization through a surjective homomorphism only requires a monoid
as codomain, as for the endomorphisms of a vector space. -/
theorem descends {G H M : Type*} [Group G] [Group H] [Monoid M]
    (f : G →* H) (hs : Function.Surjective f) (ρ : G →* M)
    (hk : ∀ x, f x=1 → ρ x=1) : ∃ τ : H →* M, ρ=τ.comp f := by
  classical
  let s (y : H) := (hs y).choose
  have hs' (y : H) : f (s y)=y := (hs y).choose_spec
  have he {x y : G} (hh : f x = f y) : ρ x = ρ y := by
    have hkill := hk (x⁻¹*y) (by rw [map_mul,map_inv,hh,inv_mul_cancel])
    calc
      _ = ρ x*ρ (x⁻¹*y) := by rw [hkill,mul_one]
      _ = _ := by rw [←map_mul]; simp
  let τ : H →* M :=
    { toFun := fun y => ρ (s y)
      map_one' := hk _ (hs' 1)
      map_mul' := fun y z => (he (by rw [hs',map_mul,hs',hs'] : f (s (y*z))=f (s y*s z))).trans (ρ.map_mul _ _) }
  exact ⟨τ,MonoidHom.ext fun x => he (hs' (f x)).symm⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Detection above an arbitrary cutoff yields a genuine factorization at a
positive conductor where the descended representation detects the last kernel. -/
theorem actual_conductor {p : ℕ} [Fact p.Prime] {n m : ℕ} (hm : m≤n)
    (ρ : Representation ℂ (SL (p^n)) V)
    (hdet : ∃ g, reduction (pow_dvd_pow p hm) g=1 ∧ ρ g≠1) :
    ∃ r : ℕ, ∃ hr : r+1≤n, m<r+1 ∧
      ∃ τ : Representation ℂ (SL (p^(r+1))) V,
        ρ=τ.comp (reduction (pow_dvd_pow p hr)) ∧
          ∃ g, Conductor.lastReduction p r g=1 ∧ τ g≠1 := by
  classical
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hm
    obtain ⟨g,hg,hn⟩ := hdet
    exact False.elim (hn (by rw [←reduction_self g,hg,map_one]))
  | succ n ih =>
    have hmn : m<n+1 := by
      apply lt_of_le_of_ne hm
      intro e
      subst m
      obtain ⟨g,hg,hn⟩ := hdet
      exact hn (by rw [←reduction_self g,hg,map_one])
    by_cases hlast : ∃ g, Conductor.lastReduction p n g=1 ∧ ρ g≠1
    · refine ⟨n,le_rfl,hmn,ρ,?_,hlast⟩
      exact MonoidHom.ext fun g => congrArg ρ (reduction_self g).symm
    · push_neg at hlast
      let f := Conductor.lastReduction p n
      have hf : Function.Surjective f := reduction_surjective (pow_dvd_pow p (Nat.le_succ n))
      obtain ⟨τ,hτ⟩ := descends f hf ρ hlast
      have hmn' : m≤n := by omega
      have hdet' : ∃ g, reduction (pow_dvd_pow p hmn') g=1 ∧ τ g≠1 := by
        obtain ⟨g,hg,hgρ⟩ := hdet
        refine ⟨f g,?_,?_⟩
        · exact (reduction_comp (pow_dvd_pow p hmn') (pow_dvd_pow p (Nat.le_succ n)) g).trans hg
        · simpa only [hτ,MonoidHom.comp_apply] using hgρ
      obtain ⟨r,hr,hlarge,σ,hσ,hdσ⟩ := ih hmn' τ hdet'
      refine ⟨r,hr.trans (Nat.le_succ n),hlarge,σ,?_,hdσ⟩
      rw [hτ,hσ]
      exact MonoidHom.ext fun g => congrArg σ
        (reduction_comp (pow_dvd_pow p hr) (pow_dvd_pow p (Nat.le_succ n)) g)

/-- Any finite-dimensional complex representation which moves a vector
under the cutoff kernel has strictly greater than `p^m / 8` dimensions. -/
theorem dimension_above_cutoff {p : ℕ} [hp : Fact p.Prime] {n m : ℕ} (hm : m≤n)
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (SL (p^n)) V)
    (hdet : ∃ g, reduction (pow_dvd_pow p hm) g=1 ∧ ρ g≠1) :
    p^m < 8*Module.finrank ℂ V := by
  obtain ⟨r,_,hr,τ,_,hd⟩ := actual_conductor hm ρ hdet
  exact (pow_lt_pow_right₀ hp.out.one_lt hr).trans_le (Conductor.prime_power_dimension r τ hd)

end
end Dedekind.PrimeConductorReduction
