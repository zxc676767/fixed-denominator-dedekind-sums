import Dedekind.PrimeOrbitWords
import Dedekind.PrimeTraceTriple

/-! # A uniformly bounded list of conjugators for transverse triple products -/

open Finset Matrix
open scoped Classical
namespace Dedekind.PrimeTrace
open Nonsplit (Mat SL upperElement)
open Conductor (lowerElement)
open PrimeOrbit (IsScalar adjoint words orbitSpan)
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "M" => Mat (ZMod p)

theorem escape_span {u v : F} (hu : u≠0) (hv : v≠0) (h2 : (2:F)≠0)
    (x : M) (hx : ¬IsScalar x) (k : SL p) (P : Submodule F M) (hP : P≠⊤) (h1 : (1:M)∈P) :
    ∃ s∈words (upperElement p u) (lowerElement p v) 4, adjoint (k*s) x∉P := by
  by_contra! hh
  have hin : orbitSpan (upperElement p u) (lowerElement p v) x 4≤P.comap (adjoint k) := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|⟨s,hs,rfl⟩
    · change adjoint k (1:M)∈P; rwa [PrimeOrbit.adjoint_unit]
    · change adjoint k (adjoint s x)∈P; rw [←PrimeOrbit.adjoint_mul]; exact hh s hs
  rw [PrimeOrbit.short_span hu hv h2 x hx] at hin
  apply hP
  apply top_unique
  intro t _
  have h := hin (show adjoint k⁻¹ t∈(⊤ : Submodule F M) from trivial)
  change adjoint k (adjoint k⁻¹ t)∈P at h
  rw [←PrimeOrbit.adjoint_mul,mul_inv_cancel] at h
  simpa only [PrimeOrbit.adjoint_apply,Matrix.SpecialLinearGroup.coe_one,inv_one,one_mul,mul_one] using h

private theorem strict_insert (s : Finset M) (z : M) (hz : z∉Submodule.span F (s : Set M)) :
    Submodule.span F (s : Set M)<Submodule.span F ((insert z s : Finset M) : Set M) := by
  apply lt_of_le_of_ne (Submodule.span_mono (Finset.subset_insert z s))
  intro h; apply hz
  change Submodule.span F (s : Set M)=Submodule.span F ((insert z s : Finset M) : Set M) at h
  rw [h]; exact Submodule.subset_span (Finset.mem_insert_self ..)

theorem select_conjugators {u v : F} (hu : u≠0) (hv : v≠0) (h2 : (2:F)≠0)
    (x y z : SL p) (hx : ¬IsScalar x.val) (hy : ¬IsScalar y.val) (hz : ¬IsScalar z.val) :
    let T := words (upperElement p u) (lowerElement p v) 4
    ∃ s∈T, ∃ t∈T, Transverse y.val (((s⁻¹*y)⁻¹*x*(s⁻¹*y)).val) ((t*z*t⁻¹).val) := by
  classical
  let s₁ : Finset M := {1}
  let s₂ := insert y.val s₁
  let P (s : Finset M) := Submodule.span F (s : Set M)
  have hc₂ : s₂.card≤2 := Finset.card_le_two
  have hd (s : Finset M) : Module.finrank F (P s)≤s.card := finrank_span_finset_le_card s
  have hdim : Module.finrank F M=4 := by simp [Matrix,Module.finrank_pi_fintype]
  have proper (s : Finset M) (hs : s.card≤3) : P s≠⊤ := by
    intro he
    have h := hd s; rw [he,finrank_top] at h; omega
  have h₁ : (1:M)∈P s₁ := Submodule.subset_span (Finset.mem_singleton_self _)
  have h₁₂ : y.val∉P s₁ := by
    intro h
    change y.val∈Submodule.span F (({1}:Finset M):Set M) at h
    rw [Finset.coe_singleton,Submodule.mem_span_singleton] at h
    obtain ⟨c,hc⟩ := h; exact hy ⟨c,hc.symm⟩
  have hs₂ := strict_insert s₁ y.val h₁₂
  obtain ⟨s,hs,hs₀⟩ := escape_span hu hv h2 x.val hx y⁻¹ (P s₂) (proper _ (by omega)) (hs₂.le h₁)
  let C : M := ((s⁻¹*y)⁻¹*x*(s⁻¹*y)).val
  have hc : C∉P s₂ := by
    have he : C=adjoint (y⁻¹*s) x.val := by
      change (((s⁻¹*y)⁻¹*x*(s⁻¹*y)):SL p).val=(((y⁻¹*s)*x*(y⁻¹*s)⁻¹):SL p).val
      congr 1; group
    rwa [he]
  let s₃ := insert C s₂
  have hc₃ : s₃.card≤3 := (Finset.card_insert_le ..).trans (by omega)
  have hs₃ := strict_insert s₂ C hc
  obtain ⟨t,ht,ht₀⟩ := escape_span hu hv h2 z.val hz 1 (P s₃) (proper _ hc₃) (hs₃.le (hs₂.le h₁))
  let D : M := (t*z*t⁻¹).val
  have hd' : D∉P s₃ := by simpa only [one_mul,PrimeOrbit.adjoint_apply] using ht₀
  have hs₄ := strict_insert s₃ D hd'
  have hbase : (1:ℕ)≤Module.finrank F (P s₁) := by
    have hne : P s₁≠⊥ := (P s₁).ne_bot_iff.mpr ⟨1,h₁,one_ne_zero⟩
    letI := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact Module.finrank_pos
  have hhi : P (insert D s₃)=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have h₂ : Module.finrank F (P s₁)<Module.finrank F (P s₂) := Submodule.finrank_lt_finrank_of_lt hs₂
    have h₃ : Module.finrank F (P s₂)<Module.finrank F (P s₃) := Submodule.finrank_lt_finrank_of_lt hs₃
    have h₄ : Module.finrank F (P s₃)<Module.finrank F (P (insert D s₃)) := Submodule.finrank_lt_finrank_of_lt hs₄
    omega
  refine ⟨s,hs,t,ht,?_⟩
  change Submodule.span F ({1,y.val,C,D}:Set M)=⊤
  convert hhi using 1
  dsimp [P,s₁,s₂,s₃]
  congr 1; ext w; simp [or_comm,or_left_comm,or_assoc]

end Dedekind.PrimeTrace
