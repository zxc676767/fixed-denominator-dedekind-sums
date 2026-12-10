import Dedekind.SevenParityBins
import Dedekind.CauchyStair

/-! # Signed physical stair sums in terms of the actual odd and even counts -/

open Finset
open scoped Classical
namespace Dedekind.SevenParity
open ParityPGF (hits)
open CauchyStair (edge stair alt)
noncomputable section

def difference (w : List ℕ) (B : ℕ) : ℝ := ((hits w B).1:ℝ)-(hits w B).2

theorem difference_cons (b : ℕ) (w : List ℕ) (B : ℕ) :
    difference (b::w) B=(if B≤b then 1 else 0)-difference w B := by
  by_cases h : B≤b
  · simp [difference,ParityPGF.hits,h]
    ring
  · simp [difference,ParityPGF.hits,h]

def binValue (r : ℕ→ℝ) (m : ℕ) (v : Index (m+1)→ℕ) :=
  ∑ j : Fin m,r j*((((v (true,j.castSucc):ℝ)-v (false,j.castSucc)))-
    (((v (true,j.succ):ℝ)-v (false,j.succ))))

theorem scaled_threshold {e L : ℝ} (he : 0≤e) (hL : 0<L) (b : ℕ) :
    e < (b:ℝ)/L ↔ ⌊e*L⌋₊+1≤b := by
  rw [lt_div_iff₀ hL,←Nat.floor_lt (mul_nonneg he hL.le)]
  omega

private theorem stair_summand (p q y : ℝ) (hpq : p≤q) :
    (if p<y ∧ y≤q then p else 0) = p*((if p<y then 1 else 0)-(if q<y then 1 else 0)) := by
  by_cases h : p<y
  · by_cases hh : q<y
    · simp [h,hh,not_le.mpr hh]
    · simp [h,hh,le_of_not_gt hh]
  · simp [h,show ¬q<y from fun hq => h (hpq.trans_lt hq)]

theorem alt_stair_counts {ε h L : ℝ} (he : 0<ε) (hh : 0<h) (hL : 0<L) (m : ℕ) (w : List ℕ) :
    alt (fun b => stair ε h m ((b:ℝ)/L)) w =
      ∑ j∈range m,edge ε h j*(difference w (⌊edge ε h j*L⌋₊+1)-difference w (⌊edge ε h (j+1)*L⌋₊+1)) := by
  have hm := CauchyStair.edge_mono ε hh.le
  have hn (j : ℕ) : 0≤edge ε h j := he.le.trans (by simpa only [CauchyStair.edge_zero] using hm (Nat.zero_le j))
  induction w with
  | nil => simp [alt,difference,ParityPGF.hits]
  | cons b w ih =>
    rw [alt,ih,stair,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [stair_summand _ _ _ (hm (Nat.le_succ j))]
    simp only [scaled_threshold (hn j) hL,scaled_threshold (hn (j+1)) hL,difference_cons]
    ring

theorem binValue_observations {ε h : ℝ} (he : 0<ε) (hh : 0<h) (m n a : ℕ)
    (hn : 0<Real.log ((7^n:ℕ):ℝ)) :
    binValue (edge ε h) m (observations (edge ε h) (m+1) n a)=
    alt (fun b => stair ε h m ((b:ℝ)/Real.log ((7^n:ℕ):ℝ))) (digits a (7^n)) := by
  rw [alt_stair_counts he hh hn]
  unfold binValue
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [observations,selected,difference,StoppedMaximum.window,StoppedMaximum.logQ,
    Fin.coe_castSucc,Fin.val_succ,Nat.cast_pow,Nat.cast_ofNat,Bool.false_eq_true,↓reduceIte]

theorem cumulative_next {m : ℕ} (v : Fin (m+1)→ℕ) (i : Fin m) :
    cumulative v i.castSucc=v i.castSucc+cumulative v i.succ := by
  have e (j : Fin (m+1)) : (if i.castSucc≤j then v j else 0) =
      (if j=i.castSucc then v j else 0)+(if i.succ≤j then v j else 0) := by
    by_cases h : j=i.castSucc
    · subst j
      simp [show ¬ (i.succ ≤ i.castSucc) from by change ¬ (i.val+1 ≤ i.val); omega]
    · have he : i.castSucc ≤ j ↔ i.succ ≤ j := by
        change i.val≤j.val ↔ i.val+1≤j.val
        have hne : j.val≠i.val := fun hv => h (Fin.ext hv)
        omega
      simp [h,he]
  unfold cumulative
  simp_rw [e]
  rw [sum_add_distrib]
  simp

/-- The uppermost infinite bin has zero stair amplitude. -/
def binAmplitude (r : ℕ→ℝ) (m : ℕ) (i : Fin (m+1)) : ℝ :=
  if i.val < m then r i else 0

theorem binValue_target (r : ℕ→ℝ) (m : ℕ) (v : Index (m+1)→ℕ) :
    binValue r m (target v)=∑ i : Fin (m+1),
      ((v (true,i):ℝ)*binAmplitude r m i-(v (false,i):ℝ)*binAmplitude r m i) := by
  rw [Fin.sum_univ_castSucc]
  simp only [binAmplitude,Fin.val_last,lt_irrefl,if_false,mul_zero,sub_self,add_zero,
    Fin.coe_castSucc,Fin.is_lt,if_true]
  apply sum_congr rfl
  intro i _
  simp only [target,cumulative_next,Nat.cast_add]
  ring

theorem binWidth_castSucc (r : ℕ→ℝ) {m : ℕ} (i : Fin m) :
    width r i.castSucc=1/r i-1/r (i+1) := by
  simp [width,boundary,i.isLt,Nat.lt_succ_of_lt i.isLt]

end
end Dedekind.SevenParity
