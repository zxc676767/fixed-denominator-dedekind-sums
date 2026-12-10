import Dedekind.DeepLift
import Dedekind.ConductorMixed

/-! # Synchronized lifting for one original congruence quotient -/

open scoped Pointwise Classical
namespace Dedekind.DeepLift

noncomputable section
variable {ι : Type*} [Fintype ι]

abbrev modulus (p n : ι→ℕ) : ℕ := ∏ i, p i^n i
abbrev Original (p n : ι→ℕ) := SL (ZMod (modulus p n))
abbrev CoprimeFactors (p n : ι→ℕ) := Pairwise fun i j => (p i^n i).Coprime (p j^n j)

abbrev crt (p n : ι→ℕ) (hc : CoprimeFactors p n) : Original p n ≃* ProductGroup p n :=
  Conductor.finiteSLCRT (fun i => p i^n i) hc

theorem modulus_dvd (p : ι→ℕ) {n m : ι→ℕ} (hm : ∀i,m i ≤ n i) : modulus p m ∣ modulus p n :=
  Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow (p i) (hm i))

abbrev originalRed (p : ι→ℕ) {n m : ι→ℕ} (hm : ∀i,m i ≤ n i) : Original p n →* Original p m :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (modulus_dvd p hm) (ZMod (modulus p m)))

omit [Fintype ι] in
theorem factors_mono (p : ι→ℕ) {m n : ι→ℕ} (hm : ∀i,m i ≤ n i)
    (hc : CoprimeFactors p n) : CoprimeFactors p m :=
  fun i j h => Nat.Coprime.of_dvd (pow_dvd_pow (p i) (hm i)) (pow_dvd_pow (p j) (hm j)) (hc h)

/-- The actual CRT isomorphism commutes with reduction of every matrix entry. -/
theorem crt_natural (p : ι→ℕ) (hp : ∀i,0<p i) {m n : ι→ℕ} (hm : ∀i,m i ≤ n i)
    (hc : CoprimeFactors p n) (g : Original p n) :
    project p hm (crt p n hc g) = crt p m (factors_mono p hm hc) (originalRed p hm g) := by
  letI : NeZero (modulus p n) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp i).ne')⟩
  funext i
  apply Subtype.ext
  ext a b
  let r (e : ι→ℕ) (he : CoprimeFactors p e) :=
    (Pi.evalRingHom (fun j => ZMod (p j^e j)) i).comp (ZMod.prodEquivPi (fun j => p j^e j) he).toRingHom
  let f := ZMod.castHom (modulus_dvd p hm) (ZMod (modulus p m))
  change scalarRed (p i) (hm i) (r n hc (g.val a b)) = r m (factors_mono p hm hc) (f (g.val a b))
  rw [← ZMod.natCast_zmod_val (g.val a b),map_natCast,map_natCast,map_natCast,map_natCast]

theorem depth_iff_reduction_one (p : ℕ) (hp : 0<p) {n h : ℕ} (hh : h ≤ n) (g : Local p n) :
    depth (p : ZMod (p^n)) h g ↔ localRed p hh g=1 := by
  change agrees (p : ZMod (p^n)) h 1 g ↔ _
  rw [←reduction_agrees_iff p hp hh,map_one,eq_comm]

/-- The coarse hypothesis and the conclusion are inclusions of genuine
principal congruence kernels in single-modulus special linear groups. -/
theorem original_kernel_cover (p n h s : ι→ℕ) (hp : ∀i,0<p i) (hs : ∀i,s i≤n i)
    (hh : ∀i,h i≤s i) (hcop : CoprimeFactors p n) (hr : ∀i,Ready (p i) (h i) (s i) (n i))
    (C : ℕ) (hC : ∀i,s i≠n i → n i≤C*s i) (P : Set (Original p n)) (hP : P⁻¹=P)
    (hc : (originalRed p hh).ker.carrier ⊆ originalRed p hs '' P) :
    (originalRed p (fun i => (hh i).trans (hs i))).ker.carrier ⊆ P^(9^(6*C)) := by
  let E := crt p n hcop
  let S := E '' P
  let hcs := factors_mono p hs hcop
  let F := crt p s hcs
  have hS : S⁻¹=S := by
    change (E '' P)⁻¹=E '' P
    rw [←Set.image_inv,hP]
  have cover : coversAt p n h s hs S := by
    intro t ht
    let x := F.symm t
    have hx : x∈(originalRed p hh).ker := by
      change originalRed p hh x=1
      apply (crt p h (factors_mono p hh hcs)).injective
      rw [map_one,←crt_natural p hp hh hcs]
      change project p hh (F (F.symm t)) = 1
      rw [F.apply_symm_apply]
      exact funext fun i => (depth_iff_reduction_one (p i) (hp i) (hh i) (t i)).mp (ht i)
    obtain ⟨y,hy,he⟩ := hc hx
    refine ⟨E y,⟨y,hy,rfl⟩,?_⟩
    rw [show project p hs (E y)=F (originalRed p hs y) from crt_natural p hp hs hcop y,he]
    exact F.apply_symm_apply t
  intro g hg
  have hd : ∀i,depth (p i : ZMod (p i^n i)) (h i) (E g i) := by
    intro i
    apply (depth_iff_reduction_one (p i) (hp i) ((hh i).trans (hs i)) _).mpr
    have H := crt_natural p hp (fun j => (hh j).trans (hs j)) hcop g
    change originalRed p (fun j => (hh j).trans (hs j)) g=1 at hg
    rw [hg,map_one] at H
    exact congrFun H i
  have H := full_kernel_cover p n h s hp hs hr C hC S hS cover (E g) hd
  change E g ∈ (E '' P)^(9^(6*C)) at H
  rw [←Set.image_pow] at H
  obtain ⟨y,hy,he⟩ := H
  exact (E.injective he) ▸ hy

/-- With an initial active precision at least `floor(nᵢ/L)`, the integer
`L` alone controls the word length. This makes the uniformity in a fixed
positive fraction of the depth explicit. -/
theorem original_cover_from_fraction (p n h s : ι→ℕ) (hp : ∀i,0<p i) (hs : ∀i,s i≤n i)
    (hh : ∀i,h i≤s i) (hcop : CoprimeFactors p n) (L : ℕ) (hL : 0<L)
    (hf : ∀i,s i=n i ∨ (p i).Prime ∧ 8≤s i ∧ h i≤s i/4 ∧ n i/L≤s i)
    (P : Set (Original p n)) (hP : P⁻¹=P)
    (hc : (originalRed p hh).ker.carrier ⊆ originalRed p hs '' P) :
    (originalRed p (fun i => (hh i).trans (hs i))).ker.carrier ⊆ P^(9^(12*L)) := by
  have hr (i : ι) : Ready (p i) (h i) (s i) (n i) := by
    obtain he | ⟨hpr,h8,hdepth,_⟩ := hf i
    · exact Or.inl he
    · exact Or.inr ⟨hpr,h8,by omega⟩
  have hC (i : ι) (he : s i≠n i) : n i≤(2*L)*s i := by
    obtain ⟨_,h8,_,hfrac⟩ := (hf i).resolve_left he
    have hlim : n i<(s i+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    calc
      _ ≤ (s i+1)*L := hlim.le
      _ ≤ (s i+s i)*L := Nat.mul_le_mul_right L (by omega)
      _ = _ := by ring
  rw [show 12*L=6*(2*L) by ring]
  exact original_kernel_cover p n h s hp hs hh hcop hr (2*L) hC P hP hc

end
end Dedekind.DeepLift
