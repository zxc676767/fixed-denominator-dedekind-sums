import Dedekind.GaussAlternatingKernel

/-! # Maximal second moment of alternating small digits on genuine Gauss cylinders -/

open Finset
open scoped BigOperators Classical

namespace Dedekind.GaussAlternating
open Gauss
noncomputable section

/-- Starts with the positive sign at the first digit. -/
def signed (B : ℕ) : List ℕ → ℝ
  | [] => 0
  | b::w => amount B b-signed B w

def pathMax (B : ℕ) (z : ℝ) : List ℕ → ℝ
  | [] => |z|
  | b::w => max |z| (pathMax B (-(z+amount B b)) w)

theorem pathMax_le_iff (B : ℕ) (w : List ℕ) (z M : ℝ) :
    pathMax B z w ≤ M ↔ ∀ j ≤ w.length, |z+signed B (w.take j)|≤M := by
  induction w generalizing z with
  | nil => simp [pathMax,signed]
  | cons b w ih =>
    rw [pathMax,max_le_iff,ih]
    have he (j : ℕ) : |-(z+amount B b)+signed B (w.take j)| =
        |z+signed B ((b::w).take (j+1))| := by
      simp only [List.take_succ_cons,signed]
      rw [show -(z+amount B b)+signed B (w.take j) = -(z+(amount B b-signed B (w.take j))) by ring,abs_neg]
    constructor
    · rintro ⟨h0,hrest⟩ j hj
      cases j with
      | zero => simpa [signed] using h0
      | succ j => exact (he j) ▸ hrest j (by simpa using hj)
    · intro h
      refine ⟨by simpa [signed] using h 0 (Nat.zero_le _),fun j hj => ?_⟩
      rw [he]
      exact h _ (by simpa)

private theorem pathMax_nonneg (B : ℕ) (w : List ℕ) (z : ℝ) : 0≤pathMax B z w := by
  cases w with
  | nil => exact abs_nonneg _
  | cons b w => exact (abs_nonneg _).trans (le_max_left ..)

private def potential (s R : ℝ) : ℝ := 4*s^2+2*R^2-4*R*|s|

private theorem potential_ge (s R : ℝ) : R^2≤potential s R := by
  unfold potential
  nlinarith [sq_nonneg (2*|s|-R),sq_abs s]

private def direction (s : ℝ) := if 0≤s then (1:ℝ) else -1

private theorem abs_step (s d : ℝ) : |s|+direction s*d ≤ |s+d| := by
  by_cases h : 0≤s
  · simpa [direction,h,abs_of_nonneg h] using le_abs_self (s+d)
  · rw [direction,if_neg h,abs_of_neg (lt_of_not_ge h)]
    linarith only [neg_le_abs (s+d)]

/-- The one-step algebra behind the L² maximal inequality. -/
private theorem potential_step (s R d : ℝ) (hR : 0≤R) :
    potential (-(s+d)) (max R |s+d|) ≤
      potential s R+(8*s-4*R*direction s)*d+4*d^2 := by
  have ha := mul_le_mul_of_nonneg_left (abs_step s d) hR
  unfold potential
  rw [abs_neg]
  by_cases h : |s+d|≤R
  · rw [max_eq_left h]
    nlinarith only [ha]
  · rw [max_eq_right (le_of_not_ge h)]
    nlinarith only [ha,sq_nonneg (|s+d|-R)]

private theorem averaged_step (B m N : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval)
    (s R t : ℝ) (hR : 0≤R) (ht : 0≤t) :
    ∑ n∈range N, weight n x*(potential (-(s+increment B m n x))
        (max R |s+increment B m n x|)+t) ≤ potential s R+4*variance B+t := by
  obtain ⟨V,hV,hs⟩ := increment_second B m hx
  let d := fun n => increment B m n x
  let k := 8*s-4*R*direction s
  let F := fun n => potential s R+k*d n+4*(d n)^2+t
  have hav : HasSum (fun n => weight n x*F n) (potential s R+4*V+t) := by
    have h := (((weights_hasSum hx.1).mul_right (potential s R+t)).add
      ((increment_mean B m hx).mul_left k)).add (hs.mul_left 4)
    convert h using 1
    · ext n; dsimp [F,d]; ring
    · ring
  have hdom (n : ℕ) : potential (-(s+d n)) (max R |s+d n|)+t ≤ F n :=
    add_le_add_right (potential_step s R (d n) hR) t
  calc
    _ ≤ ∑ n∈range N, weight n x*F n :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hdom n) (weight_nonneg n hx.1)
    _ ≤ ∑' n, weight n x*F n := hav.summable.sum_le_tsum (range N) fun n _ =>
      mul_nonneg (weight_nonneg n hx.1)
        ((add_nonneg ((sq_nonneg _).trans (potential_ge ..)) ht).trans (hdom n))
    _ = _ := hav.tsum_eq
    _ ≤ _ := by linarith

private theorem path_bound (B N m : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval)
    (z r R : ℝ) (hr : r≤R+bound B) (hs : |z+future B m x|≤R) :
    ∑ w∈digitWords N m, wordMass x w*(max r (pathMax B z w))^2 ≤
      2*(potential (z+future B m x) R+4*m*variance B+(bound B)^2) := by
  have hR : 0≤R := (abs_nonneg _).trans hs
  have hz : |z|≤R+bound B := by
    have hh := abs_sub (z+future B m x) (future B m x)
    rw [add_sub_cancel_right] at hh
    exact hh.trans (add_le_add hs (future_abs B m hx))
  induction m generalizing x z r R with
  | zero =>
    have hne : (1:ℝ)+x ≠ 0 := by linarith [hx.1]
    have hm : max r |z|≤R+bound B := max_le hr hz
    have hsq : (max r |z|)^2≤(R+bound B)^2 := by
      have hp : 0 ≤ max r |z| := (abs_nonneg _).trans (le_max_right ..)
      gcongr
    simp only [digitWords,sum_singleton,wordMass,wordEndpoints,sub_zero,mul_zero,add_zero,mul_one,
      div_self hne,pathMax,one_mul,Nat.cast_zero]
    nlinarith only [hsq,sq_nonneg (R-bound B),potential_ge (z+future B 0 x) R]
  | succ m ih =>
    let s := z+future B (m+1) x
    let z' := fun n => -(z+amount B (n+1))
    let y := fun n => branch n x
    let R' := fun n => max R |s+increment B m n x|
    let r' := max r |z|
    have he (n : ℕ) : z' n+future B m (y n) = -(s+increment B m n x) := by
      dsimp [s,increment,z',y]; ring
    have IH (n : ℕ) :
        (∑ w∈digitWords N m, wordMass (y n) w*(max r' (pathMax B (z' n) w))^2) ≤
          2*(potential (-(s+increment B m n x)) (R' n)+4*m*variance B+(bound B)^2) := by
      rw [←he]
      apply ih (branch_mem n hx.1) (z' n) r' (R' n)
      · exact (max_le hr hz).trans (add_le_add_right (le_max_left ..) _)
      · rw [he,abs_neg]; exact le_max_right ..
      · exact hR.trans (le_max_left ..)
      · have hab := abs_sub (z' n+future B m (y n)) (future B m (y n))
        rw [add_sub_cancel_right,he,abs_neg (s+increment B m n x)] at hab
        exact hab.trans (add_le_add (le_max_right ..) (future_abs B m (branch_mem n hx.1)))
    rw [Levy.sum_digitWords_cons]
    calc
      _ = ∑ n∈range N, weight n x*∑ w∈digitWords N m,
          wordMass (y n) w*(max r' (pathMax B (z' n) w))^2 := by
        apply sum_congr rfl
        intro n _
        rw [mul_sum]
        apply sum_congr rfl
        intro w hw
        rw [wordMass_cons n w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1) hx]
        simp [pathMax,r',z',y,max_assoc,mul_assoc]
      _ ≤ 2*∑ n∈range N, weight n x*(potential (-(s+increment B m n x)) (R' n)+
          (4*m*variance B+(bound B)^2)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro n _
        exact (mul_le_mul_of_nonneg_left (IH n) (weight_nonneg n hx.1)).trans_eq (by ring)
      _ ≤ 2*(potential s R+4*variance B+(4*m*variance B+(bound B)^2)) :=
        mul_le_mul_of_nonneg_left (averaged_step B m N hx s R _ hR
          (add_nonneg (mul_nonneg (by positivity) (variance_nonneg B)) (sq_nonneg _))) (by norm_num)
      _ = _ := by dsimp [s]; push_cast; ring

/-- Uniform finite-cylinder formulation of the maximal second moment.
All prefixes of every sampled word are tested, including the empty prefix. -/
theorem maximal_second (B m : ℕ) {x : ℝ} (hx : x∈Gauss.unitInterval)
    (S : Finset (List ℕ)) (hl : ∀ w∈S, w.length=m)
    (hp : ∀ w∈S, ∀ b∈w, 0<b) :
    ∑ w∈S, wordMass x w*(pathMax B 0 w)^2 ≤ 60000000*(m:ℝ)*B := by
  let N := S.sup (fun w => w.toFinset.sup id)
  have sub : S⊆digitWords N m := fun w hw => (mem_digitWords _ _ _).mpr
    ⟨hl w hw,fun b hb => ⟨hp w hw b hb,(Finset.le_sup (f:=id) (List.mem_toFinset.mpr hb)).trans
      (Finset.le_sup (f:=fun w : List ℕ => w.toFinset.sup id) hw)⟩⟩
  have hlarger : (∑ w∈S, wordMass x w*(pathMax B 0 w)^2) ≤
      ∑ w∈digitWords N m, wordMass x w*(pathMax B 0 w)^2 :=
    sum_le_sum_of_subset_of_nonneg sub (fun w hw _ => mul_nonneg
      (Levy.positive_wordMass hx w (fun b hb => ((mem_digitWords _ _ _).mp hw).2 b hb |>.1)) (sq_nonneg _))
  refine hlarger.trans ?_
  cases m with
  | zero => simp [digitWords,pathMax]
  | succ m =>
    let f := future B (m+1) x
    have hb := path_bound B N (m+1) hx 0 0 |f|
      (add_nonneg (abs_nonneg f) (bound_nonneg B)) (by simp [f])
    simp only [zero_add,max_eq_right (pathMax_nonneg B _ 0)] at hb
    have hpot : potential f |f|=2*f^2 := by unfold potential; nlinarith [sq_abs f]
    have hh : f^2≤(bound B)^2 := by rw [←sq_abs]; gcongr; exact future_abs B (m+1) hx
    have hbs : (bound B)^2=796322*(B:ℝ) := by unfold bound; nlinarith only [size_sq B]
    have hvs : variance B=6370580*(B:ℝ) := by rw [variance,hbs]; ring
    change _ ≤ 2*(potential f |f|+4*((m+1:ℕ):ℝ)*variance B+(bound B)^2) at hb
    rw [hpot,hvs,hbs] at hb
    rw [hbs] at hh
    push_cast at hb ⊢
    nlinarith only [hb,hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) B),Nat.cast_nonneg (α:=ℝ) B]

end
end Dedekind.GaussAlternating
