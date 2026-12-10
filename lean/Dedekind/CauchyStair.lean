import Dedekind.GaussAlternatingScale
import Dedekind.SevenEntireFactorial

/-! # Equal-width truncations of the signed large digits at their actual scale -/

open Finset Filter
open scoped BigOperators Topology Classical

namespace Dedekind.CauchyStair

noncomputable section

def edge (ε h : ℝ) (i : ℕ) : ℝ := ε+(i:ℝ)*h

def stair (ε h : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑ i∈range m, if edge ε h i<y ∧ y≤edge ε h (i+1) then edge ε h i else 0

def alt (f : ℕ→ℝ) : List ℕ → ℝ
  | [] => 0
  | b::w => f b-alt f w

def phase (t v : ℝ) : ℂ := Complex.exp (((t*v:ℝ):ℂ)*Complex.I)

def cf (q : ℕ) (X : ℕ→ℝ) (t : ℝ) : ℂ :=
  (∑ a∈units q, phase t (X a))/((units q).card:ℂ)

theorem edge_mono (ε : ℝ) {h : ℝ} (hh : 0≤h) : Monotone (edge ε h) := by
  intro i j hij
  dsimp [edge]
  gcongr

@[simp] theorem edge_zero (ε h : ℝ) : edge ε h 0=ε := by simp [edge]

theorem edge_succ (ε h : ℝ) (m : ℕ) : edge ε h (m+1)=edge ε h m+h := by
  unfold edge; push_cast; ring

theorem stair_zero_of_le {ε h y : ℝ} (hh : 0≤h) (hy : y≤ε) (m : ℕ) : stair ε h m y=0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (fun h => h.1.not_ge (hy.trans (by simpa using edge_mono ε hh (Nat.zero_le i))))

theorem stair_zero_of_gt {ε h y : ℝ} (hh : 0≤h) (m : ℕ) (hy : edge ε h m<y) : stair ε h m y=0 := by
  apply sum_eq_zero
  intro i hi
  exact if_neg (fun e => hy.not_ge (e.2.trans (edge_mono ε hh (mem_range.mp hi))))

theorem stair_error {ε h y : ℝ} (hh : 0<h) (hy : ε<y) (m : ℕ) (he : y≤edge ε h m) :
    |y-stair ε h m y| ≤ h := by
  induction m with
  | zero => simp only [edge_zero] at he; exact (hy.not_ge he).elim
  | succ m ih =>
    have hs : stair ε h (m+1) y=stair ε h m y+
        (if edge ε h m<y ∧ y≤edge ε h (m+1) then edge ε h m else 0) := sum_range_succ ..
    rw [hs]
    by_cases e : y≤edge ε h m
    · simpa [if_neg (fun a : edge ε h m<y ∧ y≤edge ε h (m+1) => a.1.not_ge e)] using ih e
    · have ht := lt_of_not_ge e
      rw [if_pos ⟨ht,he⟩,stair_zero_of_gt hh.le m ht,zero_add,abs_of_nonneg (sub_nonneg.mpr ht.le)]
      rw [edge_succ] at he
      linarith

/-- Error of the signed step approximation on a word having no digit above
the last edge. The unapproximated small digits are precisely the original ones. -/
theorem word_error {ε h L : ℝ} (he : 0<ε) (hh : 0<h) (hL : 0<L) (m : ℕ) (w : List ℕ)
    (hw : ∀ b∈w,(b:ℝ)/L ≤ edge ε h m) :
    |(alternating w:ℝ)/L-GaussAlternating.signed ⌊ε*L⌋₊ w/L -
      alt (fun b => stair ε h m ((b:ℝ)/L)) w| ≤ h*(digitCount w (⌊ε*L⌋₊+1):ℝ) := by
  let B := ⌊ε*L⌋₊
  induction w with
  | nil => simp [alternating,GaussAlternating.signed,alt,digitCount]
  | cons b w ih =>
    have htail := ih (fun c hc => hw c (by simp [hc]))
    let d := fun w : List ℕ => (alternating w:ℝ)/L-GaussAlternating.signed B w/L-
      alt (fun b => stair ε h m ((b:ℝ)/L)) w
    let a := (b:ℝ)/L-GaussAlternating.amount B b/L-stair ε h m ((b:ℝ)/L)
    have hde : d (b::w)=a-d w := by
      dsimp [d,a,alternating,GaussAlternating.signed,alt]
      push_cast
      ring
    have ha : |a| ≤ if B+1≤b then h else 0 := by
      by_cases hb : b≤B
      · have hy : (b:ℝ)/L≤ε := (div_le_iff₀ hL).mpr ((Nat.cast_le.mpr hb).trans
          (Nat.floor_le (mul_nonneg he.le hL.le)))
        simp [a,GaussAlternating.amount,hb,stair_zero_of_le hh.le hy,show ¬B+1≤b by omega]
      · have hy : ε<(b:ℝ)/L := (lt_div_iff₀ hL).mpr (by
          have h₁ := Nat.lt_floor_add_one (ε*L)
          have h₂ : (B:ℝ)+1≤b := by exact_mod_cast (show B+1≤b by omega)
          exact h₁.trans_le h₂)
        simpa [a,GaussAlternating.amount,hb,show B+1≤b by omega] using stair_error hh hy m (hw b (by simp))
    change |d (b::w)| ≤ h*(digitCount (b::w) (B+1):ℝ)
    rw [hde]
    refine (abs_sub ..).trans ((add_le_add ha htail).trans ?_)
    by_cases hb : B+1≤b
    · simp [digitCount,hb,B] at *
      linarith
    · simp [digitCount,hb,B] at *

theorem phase_norm (t v : ℝ) : ‖phase t v‖ = 1 := by simp [phase,Complex.norm_exp]

/-- Lipschitz constant of a complex unit phase as a function of its argument. -/
theorem phase_lip (t a b : ℝ) : ‖phase t a-phase t b‖ ≤ |t| * |a-b| := by
  let f := fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)
  have hd (x : ℝ) : HasDerivAt f (f x*Complex.I) x := by
    simpa [f] using ((Complex.ofRealCLM.hasDerivAt (x:=x)).mul_const Complex.I).cexp
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C:=1)
    (fun x (_ : x ∈ (Set.univ : Set ℝ)) => (hd x).hasDerivWithinAt)
    (fun x _ => by simp [f,Complex.norm_exp]) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (t*b)) (Set.mem_univ (t*a))
  simpa [phase,f,Real.norm_eq_abs,←mul_sub,abs_mul] using h

theorem stair_event (ε h : ℝ) (hh : 0<h) (m i : ℕ) (hi : i < m) {y : ℝ}
    (hy : edge ε h i < y ∧ y ≤ edge ε h (i+1)) : stair ε h m y=edge ε h i := by
  unfold stair
  rw [sum_eq_single i]
  · exact if_pos hy
  · intro j hj hne
    apply if_neg
    intro hj'
    rcases lt_or_gt_of_ne hne with h|h
    · exact hy.1.not_ge (hj'.2.trans (edge_mono ε hh.le h))
    · exact hj'.1.not_ge (hy.2.trans (edge_mono ε hh.le h))
  · exact fun hn => (hn (mem_range.mpr hi)).elim

end
end Dedekind.CauchyStair
