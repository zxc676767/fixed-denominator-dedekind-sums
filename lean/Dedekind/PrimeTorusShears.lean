import Dedekind.PrimeTraceCount
import Dedekind.PrimeTorusGrowth
import Dedekind.FlatteningEscape

/-! # A prime-field growth bound from two short nonzero shears -/

open Finset
open scoped Classical Pointwise

namespace Dedekind.PrimeTorus

open Nonsplit (SL upperElement)
open Conductor (lowerElement)
noncomputable section

private theorem word_power {G : Type*} [Group G] {A : Finset G} {g h : G}
    (h1 : 1∈A) (hg : g∈A^2) (hh : h∈A^2) (n : ℕ) :
    PrimeOrbit.words g h n⊆A^(2*n) := by
  induction n with
  | zero => simp [PrimeOrbit.words]
  | succ n ih =>
    intro x hx
    change x∈(_ ∪ _ ∪ _) at hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · exact pow_subset_pow_right h1 (by omega : 2*n≤2*(n+1)) (ih hx)
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        rw [show 2*(n+1)=2+2*n by omega,pow_add]
        exact mul_mem_mul hg (ih hy)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [show 2*(n+1)=2+2*n by omega,pow_add]
      exact mul_mem_mul hh (ih hy)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p
local notation "G" => SL p

theorem closure_of_shears {A : Finset G} {u v : F} (hu : u≠0) (hv : v≠0)
    (hU : upperElement p u∈A^2) (hV : lowerElement p v∈A^2) :
    Subgroup.closure (A:Set G)=⊤ := by
  let S := Subgroup.closure (A:Set G)
  have hS (x : G) (hx : x∈A^2) : x∈S := by
    rw [pow_two] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    exact S.mul_mem (Subgroup.subset_closure ha) (Subgroup.subset_closure hb)
  by_contra he
  have allU (t : F) : upperElement p t∈S := by
    have h := S.pow_mem (hS _ hU) (t/u).val
    rwa [Conductor.upper_pow_param,ZMod.natCast_zmod_val,mul_comm u _,div_mul_cancel₀ _ hu] at h
  exact hv (by simpa [lowerElement] using FlatteningEscape.upper_containing_triangular S he allU _ (hS _ hV))

private theorem trace_shears (u v : F) : (upperElement p u*lowerElement p v).val.trace=2+u*v := by
  change ((Nonsplit.upper u)*(!![1,0;v,1]:Nonsplit.Mat F)).trace=_
  simp [Nonsplit.upper,Matrix.trace_fin_two]; ring

/-- The two candidates U(u)V(v) and U(u)²V(v) cannot both have trace ±2. -/
theorem regular_of_shears {A : Finset G} (h1 : 1∈A) {u v : F}
    (hu : u≠0) (hv : v≠0) (h2 : (2:F)≠0)
    (hU : upperElement p u∈A^2) (hV : lowerElement p v∈A^2) :
    ∃ x∈A^6,Regular x := by
  have hw : u*v≠0 := mul_ne_zero hu hv
  have h1m : upperElement p u*lowerElement p v∈A^4 := by
    rw [show (4:ℕ)=2+2 by decide,pow_add]; exact mul_mem_mul hU hV
  by_cases hreg : (2+u*v)^2≠4
  · exact ⟨_,pow_subset_pow_right h1 (by decide : 4≤6) h1m,by simpa only [Regular,trace_shears] using hreg⟩
  · have he := not_ne_iff.mp hreg
    have hf : u*v*(u*v+4)=0 := by linear_combination he
    have hr := (mul_eq_zero.mp hf).resolve_left hw
    have h2m : (upperElement p u*upperElement p u)*lowerElement p v∈A^6 := by
      rw [show (6:ℕ)=(2+2)+2 by decide,pow_add,pow_add]; exact mul_mem_mul (mul_mem_mul hU hU) hV
    refine ⟨_,h2m,?_⟩
    change ((upperElement p u*upperElement p u)*lowerElement p v).val.trace^2≠4
    rw [Conductor.upper_mul,trace_shears]
    intro h
    have hh : (2*(u*v))*(2*(u*v)+4)=0 := by linear_combination h
    have hr' := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hw)
    exact hw (by linear_combination hr'-hr)

private theorem regular_not_scalar {x : G} (hx : Regular x) : ¬PrimeOrbit.IsScalar x.val := by
  rintro ⟨c,h⟩
  apply (regular_iff x).mp hx
  have he : x.val=affine x.val c 0 := by simpa only [affine,zero_smul,add_zero] using h
  calc
    _ = discr (affine x.val c 0) := congrArg discr he
    _ = 0 := by rw [discr_affine]; ring

/-- The trace-slice input uses two endpoint words of length ten and one
conjugator of length eight in the original sample set. -/
theorem unipotent_growth {A : Finset G} (h1 : 1∈A) (hi : A⁻¹=A) (hp7 : 7≤p) {u v : F}
    (hu : u≠0) (hv : v≠0) (hU : upperElement p u∈A^2) (hV : lowerElement p v∈A^2) :
    A.card^3≤839808*(A^28).card^2 ∨ p^6*A.card^3≤13122000*(A^28).card^2*(A^2).card^3 := by
  have h2 : (2:F)≠0 := fun h => (by omega : ¬p≤2)
    (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  obtain ⟨x,hx,hr⟩ := regular_of_shears h1 hu hv h2 hU hV
  let N := 2*81^2*(A^28).card^2
  have htrace (z : G) (_ : z∈A^(6+2)) (_ : Regular z) :
      (((A^(6+4)).filter (fun w => Regular w ∧ w.val.trace=z.val.trace)).card)^3≤N := by
    let B := (A^10).filter (fun w => Regular w ∧ w.val.trace=z.val.trace)
    apply PrimeTrace.trace_class_count hu hv h2 B (A^28) z.val.trace
      (fun w hw => (mem_filter.mp hw).2.2) (fun w hw => regular_not_scalar (mem_filter.mp hw).2.1)
    intro s hs a ha b hb
    have hsA : s∈A^8 := word_power h1 hU hV 4 hs
    have hsI : s⁻¹∈A^8 := by rw [←show (A^8)⁻¹=A^8 by rw [←inv_pow,hi]]; simpa using hsA
    have ha' : a∈A^10 := (mem_filter.mp ha).1
    have hb' : b∈A^10 := (mem_filter.mp hb).1
    rw [show (28:ℕ)=(10+8)+10 by decide,pow_add,pow_add]
    exact ⟨mul_mem_mul (mul_mem_mul ha' hsI) hb',mul_mem_mul (mul_mem_mul ha' hsA) hb'⟩
  have h := growth_of_cubic_trace (by omega : 5≤p) h1 hi (by decide : 2≤6)
    (closure_of_shears hu hv hU hV) hx hr htrace
  rcases h with h|h
  · exact Or.inl (by dsimp [N] at h; nlinarith only [h])
  · exact Or.inr (by dsimp [N] at h; nlinarith only [h])

end
end Dedekind.PrimeTorus
