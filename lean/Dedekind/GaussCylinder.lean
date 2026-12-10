import Dedekind.GaussInvariant

/-!
# Relative mixing bounds for continued-fraction cylinders

The transfer weight of a word of inverse branches is a positive multiple
of a two-parameter function with a uniform distortion bound. Digits are
stored zero-based here: branch number `n` represents the digit `n+1`.
-/

open Filter Set
open scoped Topology

namespace Dedekind.Gauss

noncomputable section

def shape (r s x : ℝ) : ℝ := (1+x)/((1+r*x)*(1+s*x))

/-- The last observed digit acts on the future coordinate first. -/
def reverseWeight : List ℕ → ℝ → ℝ
  | [], _ => 1
  | n :: ns, x => weight n x * reverseWeight ns (branch n x)

def cylinderWeight (w : List ℕ) : ℝ → ℝ := reverseWeight w.reverse

private theorem aff_bounds {r x : ℝ} (hr : r ∈ unitInterval) (hx : x ∈ unitInterval) :
    1 ≤ 1+r*x ∧ 1+r*x ≤ 2 := by
  have h := mul_le_mul hr.2 hx.2 hx.1 zero_le_one
  constructor <;> nlinarith [mul_nonneg hr.1 hx.1]

theorem shape_bounds {r s x : ℝ} (hr : r ∈ unitInterval) (hs : s ∈ unitInterval)
    (hx : x ∈ unitInterval) : 1/4 ≤ shape r s x ∧ shape r s x ≤ 2 := by
  obtain ⟨ar,br⟩ := aff_bounds hr hx
  obtain ⟨as',bs⟩ := aff_bounds hs hx
  have hpos : 0 < (1+r*x)*(1+s*x) := mul_pos (by linarith) (by linarith)
  have hlo := mul_le_mul ar as' (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ 1+r*x)
  have hhi := mul_le_mul br bs (by linarith : 0 ≤ 1+s*x) (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hx.1]),
    (div_le_iff₀ hpos).mpr (by linarith [hx.2])⟩

private theorem lip_mul {L K A B : ℝ} {f g : ℝ → ℝ}
    (hf : Lip L f) (hg : Lip K g) (hA : ∀ x ∈ unitInterval, |f x| ≤ A)
    (hB : ∀ x ∈ unitInterval, |g x| ≤ B) : Lip (L*B+A*K) (fun x => f x*g x) := by
  intro x hx y hy
  have hp := mul_le_mul (hf x hx y hy) (hB x hx) (abs_nonneg _) ((abs_nonneg _).trans (hf x hx y hy))
  have hq := mul_le_mul (hA y hy) (hg x hx y hy) (abs_nonneg _) ((abs_nonneg _).trans (hA y hy))
  have he : f x*g x-f y*g y = (f x-f y)*g x + f y*(g x-g y) := by ring
  rw [he]
  calc
    _ ≤ |(f x-f y)*g x| + |f y*(g x-g y)| := abs_add_le _ _
    _ ≤ _ := by simp only [abs_mul]; nlinarith only [hp,hq]

private def recip (r x : ℝ) : ℝ := 1/(1+r*x)

private theorem recip_le_one {r x : ℝ} (hr : r ∈ unitInterval) (hx : x ∈ unitInterval) :
    |recip r x| ≤ 1 := by
  have h := (aff_bounds hr hx).1
  rw [recip, abs_of_pos (by positivity : 0 < 1/(1+r*x))]
  exact (div_le_one (by linarith)).mpr h

private theorem recip_lip {r : ℝ} (hr : r ∈ unitInterval) : Lip 1 (recip r) := by
  intro x hx y hy
  have hx' := (aff_bounds hr hx).1
  have hy' := (aff_bounds hr hy).1
  have hdx : 0 < 1+r*x := by linarith
  have hdy : 0 < 1+r*y := by linarith
  have he : recip r x - recip r y = r*(y-x)/((1+r*x)*(1+r*y)) := by
    unfold recip
    field_simp [hdx.ne',hdy.ne']
    ring
  rw [he, abs_div, abs_mul r, abs_of_nonneg hr.1, abs_of_pos (mul_pos hdx hdy), abs_sub_comm y x,
    one_mul]
  apply (div_le_iff₀ (mul_pos hdx hdy)).mpr
  have hden : r ≤ (1+r*x)*(1+r*y) :=
    hr.2.trans (by simpa using mul_le_mul hx' hy' zero_le_one hdx.le)
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left hden (abs_nonneg _)

theorem shape_lip {r s : ℝ} (hr : r ∈ unitInterval) (hs : s ∈ unitInterval) :
    Lip 5 (shape r s) := by
  have hnum : Lip 1 (fun x => 1+x) := by intro x _ y _; simp
  have hnumB (x : ℝ) (hx : x ∈ unitInterval) : |1+x| ≤ 2 := by
    rw [abs_of_pos (by linarith [hx.1] : 0 < 1+x)]; linarith [hx.2]
  have hprod := lip_mul (recip_lip hr) (recip_lip hs) (fun _ => recip_le_one hr) (fun _ => recip_le_one hs)
  have hprodB (x : ℝ) (hx : x ∈ unitInterval) : |recip r x * recip s x| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (recip_le_one hr hx) (recip_le_one hs hx) (abs_nonneg _) zero_le_one
  have h := lip_mul hnum hprod hnumB hprodB
  convert h using 1
  · norm_num
  · ext x
    simp [shape, recip, div_eq_mul_inv, mul_comm]

theorem weight_closed (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    weight n x = (1+x)/(den n x*(den n x+1)) := by
  have hd := den_pos n hx
  have hstep : den (n+1) x = den n x + 1 := by simp [den]; ring
  unfold weight tail
  rw [hstep]
  field_simp [hd.ne', (show den n x+1 ≠ 0 by linarith)]
  ring

private theorem weighted_shape (n : ℕ) {r s C x : ℝ} (hr : r ∈ unitInterval)
    (hs : s ∈ unitInterval) (hx : x ∈ unitInterval) :
    weight n x * (C*shape r s (branch n x)) =
    (C/((den n 0+r)*(den n 0+s))) *
      shape (1/(den n 0+r)) (1/(den n 0+s)) x := by
  let b := den n 0
  have hb : 1 ≤ b := by dsimp [b,den]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : den n x = b+x := by simp [b,den]
  have hbx : 0 < b+x := by linarith [hx.1]
  have hbr : 0 < b+r := by linarith [hr.1]
  have hbs : 0 < b+s := by linarith [hs.1]
  have hbring (v : ℝ) (hv : 0 ≤ v) : 1+v*(1/(b+x)) = (b+x+v)/(b+x) := by
    field_simp [hbx.ne']
  have hden (v : ℝ) (hv : 0 ≤ v) :
      1+1/(b+v)*x = (b+v+x)/(b+v) := by
    field_simp [show b+v ≠ 0 by linarith]
  have hbranch : 1+1/(b+x) = (b+x+1)/(b+x) := by field_simp [hbx.ne']
  rw [weight_closed n hx.1, shape, branch, hd, hbranch, hbring r hr.1, hbring s hs.1]
  change _ = C/((b+r)*(b+s)) * ((1+x)/((1+1/(b+r)*x)*(1+1/(b+s)*x)))
  rw [hden r hr.1, hden s hs.1]
  field_simp [hbx.ne', hbr.ne', hbs.ne',
    show b+x+1 ≠ 0 by linarith, show b+x+r ≠ 0 by linarith [hr.1],
    show b+x+s ≠ 0 by linarith [hs.1], show b+r+x ≠ 0 by linarith [hx.1],
    show b+s+x ≠ 0 by linarith [hx.1]]
  ring

/-- The unnormalized density of each actual inverse-branch word is of
a fixed two-parameter shape whose parameters lie in [0,1]. -/
theorem cylinder_shape (w : List ℕ) : ∃ C > 0, ∃ r ∈ unitInterval, ∃ s ∈ unitInterval,
    ∀ x ∈ unitInterval, cylinderWeight w x = C*shape r s x := by
  suffices hall : ∀ v : List ℕ, ∃ C > 0, ∃ r ∈ unitInterval, ∃ s ∈ unitInterval,
      ∀ x ∈ unitInterval, reverseWeight v x = C*shape r s x from hall w.reverse
  intro v
  induction v with
  | nil =>
    refine ⟨1, zero_lt_one, 0, by simp [unitInterval], 1, by simp [unitInterval], ?_⟩
    intro x hx
    simp [reverseWeight, shape, show 1+x ≠ 0 by linarith [hx.1]]
  | cons n ns ih =>
    obtain ⟨C,hC,r,hr,s,hs,h⟩ := ih
    have hb : 1 ≤ den n 0 := by unfold den; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmem (v : ℝ) (hv : 0 ≤ v) : 1/(den n 0+v) ∈ unitInterval :=
      ⟨(by apply div_nonneg zero_le_one; linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    refine ⟨C/((den n 0+r)*(den n 0+s)), div_pos hC (mul_pos (by linarith [hr.1])
      (by linarith [hs.1])), _, hmem r hr.1, _, hmem s hs.1, ?_⟩
    intro x hx
    rw [reverseWeight, h _ (branch_mem n hx.1)]
    exact weighted_shape n hr hs hx

/-- Exponential relative error, uniform in the word's length and digits. -/
theorem cylinder_mixing (w : List ℕ) (k : ℕ) {x : ℝ} (hx : x ∈ unitInterval) :
    |(transfer^[k] (cylinderWeight w)) x - gaussMean (cylinderWeight w)| ≤
    20*(124/125)^k * gaussMean (cylinderWeight w) := by
  obtain ⟨C,hC,r,hr,s,hs,h⟩ := cylinder_shape w
  have hw : Lip (5*C) (cylinderWeight w) := by
    intro y hy z hz
    rw [h y hy, h z hz, ← mul_sub, abs_mul, abs_of_pos hC]
    have hsh := shape_lip hr hs y hy z hz
    nlinarith only [mul_le_mul_of_nonneg_left hsh hC.le]
  have hpos : 0 ≤ 5*C := by positivity
  have hlo : C/4 ≤ gaussMean (cylinderWeight w) := by
    rw [← gaussMean_const (C/4)]
    apply gaussMean_mono continuousOn_const (hw.continuousOn_unit hpos)
    intro z hz
    rw [h z hz]
    nlinarith only [mul_le_mul_of_nonneg_left (shape_bounds hr hs hz).1 hC.le]
  apply (iterate_sub_gaussMean_le hpos hw k hx).trans
  have hpow : 0 ≤ (124/125:ℝ)^k := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hlo hpow]

end
end Dedekind.Gauss
