import Dedekind.SevenStoppedCorrelationTransfer

/-! # Exact reduced-grid stopped-word traces below half the denominator -/

open Finset
open scoped Classical

namespace Dedekind.GeneralStopped

open Continuant
open SevenStoppedCorrelation (hit step)

noncomputable section

private def fraction (w : List ℕ) : ℝ := (word w 1 0:ℝ)/(K w:ℝ)

private theorem frac_cons (b : ℕ) (hb : 0<b) (w : List ℕ) (hw : ∀ c∈w,0<c) :
    fraction (b::w)=1/((b:ℝ)+fraction w) := by
  have hc : K (b::w)=b*K w+word w 1 0 ∧ word (b::w) 1 0=K w := by
    simp only [K,word,Matrix.mul_apply,Fin.sum_univ_two]
    change b * _ + 1 * _ = _ ∧ 1 * _ + 0 * _ = _
    simp
  have hK : 0<(K w:ℝ) := Nat.cast_pos.mpr (K_pos_of_digits w hw)
  have hB : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  unfold fraction
  rw [hc.1,hc.2]
  push_cast
  field_simp

private theorem endpoint_pair (w : List ℕ) (hw : ∀ c∈w,0<c) :
    wordEndpoints w=(fraction w,fraction (w++[1])) ∨
    wordEndpoints w=(fraction (w++[1]),fraction w) := by
  induction w with
  | nil =>
    left
    norm_num [wordEndpoints,fraction,K,word,Continuant.step]
  | cons b w ih =>
    have hb := hw b (by simp)
    have h₀ : ∀ c∈w,0<c := fun c hc => hw c (by simp [hc])
    have h₁ : ∀ c∈w++[1],0<c := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact h₀ c hc
      · simp only [List.mem_singleton] at hc
        omega
    rcases ih h₀ with h | h
    · right
      simp only [wordEndpoints,h,List.cons_append,frac_cons b hb w h₀,frac_cons b hb (w++[1]) h₁]
    · left
      simp only [wordEndpoints,h,List.cons_append,frac_cons b hb w h₀,frac_cons b hb (w++[1]) h₁]

private theorem off_fraction {q a : ℕ} (hq : 0<q) (ha : a.Coprime q)
    {w : List ℕ} (hw : ∀ c∈w,0<c) (hsmall : K w<q) : (a:ℝ)/q ≠ fraction w := by
  intro he
  have hd := K_pos_of_digits w hw
  have hcross : a * K w = word w 1 0*q := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hd.ne')).mp he
  have hdiv : q∣K w := ha.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q (word w 1 0))
  exact (not_le.mpr hsmall) (Nat.le_of_dvd hd hdiv)

/-- All endpoints of the admissible cylinders have a denominator at most 2Q.
No reduced numerator of denominator q>2Q can lie at such an endpoint. -/
theorem avoids_endpoints {q Q a : ℕ} (ha : a∈units q) (hQ : 2*Q<q) :
    (a:ℝ)/q ∉ StoppedStep.endpoints Q := by
  have hq : 0<q := by omega
  have hc : a.Coprime q := (Finset.mem_filter.mp ha).2
  have hn (w : List ℕ) (hw : w∈admissibleWords Q) :
      (a:ℝ)/q≠StoppedStep.left w ∧ (a:ℝ)/q≠StoppedStep.right w := by
    obtain ⟨hp,hK⟩ := mem_admissibleWords.mp hw
    have h₀ := off_fraction hq hc hp (by omega : K w<q)
    have hp' : ∀ c∈w++[1],0<c := by
      intro c hh
      rcases List.mem_append.mp hh with hh | hh
      · exact hp c hh
      · simp only [List.mem_singleton] at hh
        omega
    have hh := K_append_digit_le w 1 hp
    have h₁ := off_fraction hq hc hp' (by omega : K (w++[1])<q)
    rcases endpoint_pair w hp with he | he <;> simp only [StoppedStep.left,StoppedStep.right,he]
    · exact ⟨h₀,h₁⟩
    · exact ⟨h₁,h₀⟩
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    exact (hn w hw).1 he.symm
  · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    exact (hn w hw).2 he.symm

/-- The step-function trace and the actual stopped-word indicator agree exactly. -/
theorem step_eq_hit {q Q : ℕ} [NeZero q] (hQ : 2*Q<q) (S : Finset (List ℕ))
    (hS : S ⊆ admissibleWords Q) (u : (ZMod q)ˣ) : step q Q S u.val = hit q Q S u.val.val := by
  have hu : u.val.val ∈ units q := ((reducedUnitEquiv q).symm u).property
  exact StoppedStep.value_eq_sample_off_endpoints (NeZero.pos q) hu S hS (avoids_endpoints hu hQ)

end
end Dedekind.GeneralStopped
