import Dedekind.SevenParityStairGeometry

/-! # Marked bin counts on the actual indexed digits of the rational numerator -/

open Finset Filter
open scoped Classical Topology
namespace Dedekind.SevenParity
open FixedDenominator (Bin markedCount poissonMass)
open ParityPGF (hits)
noncomputable section

private def zipCount (w : List ℕ) (off : ℕ) (odd : Bool) (P : ℕ→Prop) :=
  ((w.zipIdx off).filter (fun v => decide (((v.2%2==0)=odd) ∧ P v.1))).length

private theorem zip_tail (w : List ℕ) (off B : ℕ) (odd : Bool) :
    zipCount w off odd (fun b => B≤b) = selected (if off%2=0 then odd else !odd) w B := by
  induction w generalizing off odd with
  | nil => simp [zipCount,selected,ParityPGF.hits]
  | cons b w ih =>
    have hrec : zipCount (b::w) off odd (fun b => B≤b)=
        (if (off%2==0)=odd ∧ B≤b then 1 else 0)+zipCount w (off+1) odd (fun b => B≤b) := by
      unfold zipCount
      rw [List.zipIdx_cons,List.filter_cons]
      split_ifs <;> (simp_all <;> omega)
    rw [hrec,ih]
    have hp : (off+1)%2=0 ↔ ¬off%2=0 := by omega
    by_cases ho : off%2=0 <;> cases odd <;> by_cases hb : B≤b <;>
      simp [selected,ParityPGF.hits,hp,ho,hb]

theorem marked_tail {q : ℕ} (a : ℕ) (odd : Bool) {x : ℝ} (hx : 0≤x) (hq : 0<Real.log (q:ℝ)) :
    markedCount q a ⟨odd,x,none⟩=selected odd (digits a q) (⌊x*Real.log (q:ℝ)⌋₊+1) := by
  have he (b : ℕ) : (Bin.mk odd x none).InAmplitude ((b:ℝ)/Real.log (q:ℝ)) ↔ ⌊x*Real.log (q:ℝ)⌋₊+1≤b := by
    simpa [FixedDenominator.Bin.InAmplitude] using scaled_threshold hx hq b
  change zipCount (digits a q) 0 odd (fun b => (Bin.mk odd x none).InAmplitude ((b:ℝ)/Real.log (q:ℝ)))=_
  simp_rw [he]
  simp only [zip_tail,Nat.zero_mod,if_true]

private theorem split_interval {A : Type*} (s : List A) (P : A→Prop) (x : A→ℝ) (a b : ℝ) (hab : a≤b) :
    (s.filter (fun k => decide (P k ∧ a<x k ∧ x k≤b))).length+
      (s.filter (fun k => decide (P k ∧ b<x k))).length =
        (s.filter (fun k => decide (P k ∧ a<x k))).length := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    by_cases hp : P k
    · by_cases hb : b<x k
      · have ha := hab.trans_lt hb
        have hnb := not_le.mpr hb
        simp [hp,ha,hb,hnb] at *
        omega
      · have hle := le_of_not_gt hb
        by_cases ha : a<x k <;> simp [hp,ha,hb,hle] at * <;> omega
    · simpa [List.filter_cons,hp] using ih

theorem marked_interval (q a : ℕ) (odd : Bool) (l u : ℝ) (hlu : l≤u) :
    markedCount q a ⟨odd,l,some u⟩+markedCount q a ⟨odd,u,none⟩=markedCount q a ⟨odd,l,none⟩ := by
  simpa [markedCount,FixedDenominator.Bin.InAmplitude] using
    split_interval (digits a q).zipIdx (fun v => (v.2%2==0)=odd) (fun v => (v.1:ℝ)/Real.log q) l u hlu

def gridBin (r : ℕ→ℝ) {d : ℕ} (i : Index d) : Bin :=
  ⟨i.1,r i.2,if i.2.val+1 < d then some (r (i.2+1)) else none⟩

def recover {d : ℕ} (u : Index d→ℕ) (i : Index d) :=
  if h : i.2.val+1 < d then u i-u (i.1,⟨i.2+1,h⟩) else u i

theorem recover_observations {d : ℕ} (r : ℕ→ℝ) (hr : ∀ i,0<r i) (hm : Monotone r) (n a : ℕ)
    (hn : 0<Real.log ((7^n:ℕ):ℝ)) (i : Index d) :
    recover (observations r d n a) i=markedCount (7^n) a (gridBin r i) := by
  rcases i with ⟨b,i⟩
  have htail (j : ℕ) : markedCount (7^n) a ⟨b,r j,none⟩ =
      selected b (digits a (7^n)) (StoppedMaximum.window (r j) n+1) := by
    simpa only [StoppedMaximum.window,StoppedMaximum.logQ,Nat.cast_pow,Nat.cast_ofNat] using
      marked_tail a b (hr j).le hn
  by_cases hi : i.val+1 < d
  · have he := marked_interval (7^n) a b (r i) (r (i+1)) (hm (Nat.le_succ _))
    simp only [recover,observations,gridBin,hi,↓reduceDIte,↓reduceIte]
    rw [←htail,←htail]
    omega
  · simp only [recover,observations,gridBin,hi,↓reduceDIte,↓reduceIte]
    exact (htail i).symm

theorem recover_target {d : ℕ} (v : Index d→ℕ) : recover (target v)=v := by
  funext i
  obtain ⟨b,i⟩ := i
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hi : i.val < m
    · let j : Fin m := ⟨i,hi⟩
      have he : j.castSucc=i := Fin.ext rfl
      have hb : i.val+1 < m+1 := by omega
      have hs := cumulative_next (fun k => v (b,k)) j
      rw [he] at hs
      simp only [recover,hb,↓reduceDIte,target]
      change cumulative (fun k => v (b,k)) i-cumulative (fun k => v (b,k)) j.succ=v (b,i)
      omega
    · have hlast : i=Fin.last m := Fin.ext (by dsimp; omega)
      subst i
      simp [recover,target,cumulative,Fin.last_le_iff]

end
end Dedekind.SevenParity
