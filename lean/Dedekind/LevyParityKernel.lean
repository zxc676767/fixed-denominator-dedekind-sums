import Dedekind.LevyParityMark

/-! # Gauss transfer with alternating lists of marked digit thresholds -/

open Finset Set
namespace Dedekind.ParityPGF
open Gauss
noncomputable section

abbrev Profile := List (ℕ × ℝ)

def Good (I : ℕ) (c : Profile) : Prop := ∀ p∈c, I≤p.1 ∧ p.2∈Gauss.unitInterval

def factor : Profile → ℕ → ℝ
  | [], _ => 1
  | (N,z)::c, b => z*factor c b+(1-z)*(if b≤N then 1 else 0)

def penalty : Profile → ℝ
  | [] => 0
  | (N,z)::c => z*penalty c+(1-z)*holeMass N

def step : Profile → (ℝ → ℝ) → ℝ → ℝ
  | [], f => transfer f
  | (N,z)::c, f => fun x => z*step c f x+(1-z)*shortStep N f x

def kernel : ℕ → Profile → Profile → ℝ → ℝ
  | 0, _, _ => fun _ => 1
  | m+1, c, d => step c (kernel m d c)

theorem good_cons {I N : ℕ} {z : ℝ} {c : Profile} :
    Good I ((N,z)::c) ↔ (I≤N ∧ z∈Gauss.unitInterval) ∧ Good I c := by simp [Good]

private theorem convex_range {a u v : ℝ} (ha : a∈Gauss.unitInterval)
    (hu : u∈Gauss.unitInterval) (hv : v∈Gauss.unitInterval) : a*u+(1-a)*v∈Gauss.unitInterval :=
  ⟨add_nonneg (mul_nonneg ha.1 hu.1) (mul_nonneg (sub_nonneg.mpr ha.2) hv.1),by
    linarith only [mul_le_of_le_one_right ha.1 hu.2,mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hv.2]⟩

theorem factor_range {I : ℕ} {c : Profile} (hc : Good I c) (b : ℕ) : factor c b∈Gauss.unitInterval := by
  induction c with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    obtain ⟨⟨_,hz⟩,hh⟩ := good_cons.mp hc
    apply convex_range hz (ih hh)
    split <;> norm_num [Gauss.unitInterval]

theorem factor_small {I : ℕ} {c : Profile} (hc : Good I c) {b : ℕ} (hb : b≤I) :
    factor c b=1 := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    obtain ⟨⟨hn,_⟩,hh⟩ := good_cons.mp hc
    simp [factor,hb.trans hn,ih hh]

theorem factor_single (N : ℕ) (z : ℝ) (b : ℕ) :
    factor [(N,z)] b=atThreshold (N+1) z b := by
  by_cases h : b≤N <;> simp [factor,atThreshold,h,show (N+1≤b) ↔ ¬b≤N by omega]

private theorem weight_sum {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Gauss.unitInterval)
    {f : ℝ → ℝ} (hf : MapsTo f Gauss.unitInterval Gauss.unitInterval)
    {x : ℝ} (hx : x∈Gauss.unitInterval) :
    Summable (fun n => c n*weight n x*f (branch n x)) := by
  apply Summable.of_nonneg_of_le _ _ (weights_hasSum hx.1).summable
  · intro n; exact mul_nonneg (mul_nonneg (hc n).1 (weight_nonneg n hx.1)) (hf (branch_mem n hx.1)).1
  · intro n
    exact (mul_le_of_le_one_right (mul_nonneg (hc n).1 (weight_nonneg n hx.1))
      (hf (branch_mem n hx.1)).2).trans (mul_le_of_le_one_left (weight_nonneg n hx.1) (hc n).2)

theorem step_weighted {I : ℕ} {c : Profile} (hc : Good I c) {f : ℝ → ℝ}
    (hf : MapsTo f Gauss.unitInterval Gauss.unitInterval) {x : ℝ} (hx : x∈Gauss.unitInterval) :
    HasSum (fun n => factor c (n+1)*weight n x*f (branch n x)) (step c f x) := by
  induction c with
  | nil =>
    have hs := (weight_sum (c:=fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) hf hx).hasSum
    simpa [factor,step,transfer] using hs
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    obtain ⟨_,hh⟩ := good_cons.mp hc
    let u (n : ℕ) := (if n+1≤N then (1:ℝ) else 0)*weight n x*f (branch n x)
    have he : HasSum u (shortStep N f x) := by
      have hs : HasSum u (∑ n∈range N,u n) := hasSum_sum_of_ne_finset_zero fun n hn => by
        have hn' := mem_range.not.mp hn
        simp [u,show ¬n+1≤N by omega]
      convert hs using 1
      apply sum_congr rfl
      intro n hn
      simp [u,show n+1≤N from mem_range.mp hn]
    have h := ((ih hh).mul_left z).add (he.mul_left (1-z))
    convert h using 1
    ext n
    dsimp only [factor,u]
    ring

theorem step_range {I : ℕ} {c : Profile} (hc : Good I c) {f : ℝ → ℝ}
    (hf : MapsTo f Gauss.unitInterval Gauss.unitInterval) :
    MapsTo (step c f) Gauss.unitInterval Gauss.unitInterval := by
  intro x hx
  rw [←(step_weighted hc hf hx).tsum_eq]
  have hbound (n : ℕ) : factor c (n+1)*weight n x*f (branch n x)≤weight n x :=
    (mul_le_of_le_one_right (mul_nonneg (factor_range hc _).1 (weight_nonneg n hx.1))
      (hf (branch_mem n hx.1)).2).trans (mul_le_of_le_one_left (weight_nonneg n hx.1) (factor_range hc _).2)
  exact ⟨tsum_nonneg (fun n => mul_nonneg (mul_nonneg (factor_range hc _).1 (weight_nonneg n hx.1))
    (hf (branch_mem n hx.1)).1),((step_weighted hc hf hx).summable.tsum_le_tsum hbound
      (weights_hasSum hx.1).summable).trans_eq (weights_hasSum hx.1).tsum_eq⟩

theorem kernel_range {I : ℕ} {c d : Profile} (hc : Good I c) (hd : Good I d) (m : ℕ) :
    MapsTo (kernel m c d) Gauss.unitInterval Gauss.unitInterval := by
  induction m generalizing c d with
  | zero => exact fun _ _ => ⟨zero_le_one,le_rfl⟩
  | succ m ih => exact step_range hc (ih hd hc)

theorem step_lip {I : ℕ} (hI : 4≤I) {c : Profile} (hc : Good I c) {f : ℝ → ℝ}
    (hf : Lip (125/((I:ℝ)+1)) f) (h0 : f 0 ∈ Gauss.unitInterval) : Lip (125/((I:ℝ)+1)) (step c f) := by
  let L : ℝ := 125/((I:ℝ)+1)
  have hL : 0≤L := by dsimp [L]; positivity
  induction c with
  | nil =>
    intro x hx y hy
    exact (transfer_lipschitz hL hf x hx y hy).trans (by
      nlinarith only [mul_nonneg hL (abs_nonneg (x-y))])
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    obtain ⟨⟨hn,hz⟩,hh⟩ := good_cons.mp hc
    have hNL : 1/((N:ℝ)+1)≤1/((I:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hshort : 124/125*L+1/((N:ℝ)+1)≤L :=
      (add_le_add_left hNL (124/125*L)).trans_eq (by dsimp [L]; ring)
    intro x hx y hy
    change |z*step c f x+(1-z)*shortStep N f x-(z*step c f y+(1-z)*shortStep N f y)| ≤ L*|x-y|
    rw [show z*step c f x+(1-z)*shortStep N f x-(z*step c f y+(1-z)*shortStep N f y) =
      z*(step c f x-step c f y)+(1-z)*(shortStep N f x-shortStep N f y) by ring]
    calc
      _ ≤ |z*(step c f x-step c f y)|+|(1-z)*(shortStep N f x-shortStep N f y)| := abs_add_le ..
      _ ≤ z*(L*|x-y|)+(1-z)*(L*|x-y|) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (sub_nonneg.mpr hz.2)]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih hh x hx y hy) hz.1)
          (mul_le_mul_of_nonneg_left ((short_lip (hI.trans hn) hL hf h0 x hx y hy).trans
            (mul_le_mul_of_nonneg_right hshort (abs_nonneg _))) (sub_nonneg.mpr hz.2))
      _ = _ := by ring

theorem kernel_lip {I : ℕ} (hI : 4≤I) {c d : Profile} (hc : Good I c) (hd : Good I d) (m : ℕ) :
    Lip (125/((I:ℝ)+1)) (kernel m c d) := by
  induction m generalizing c d with
  | zero =>
    intro x _ y _
    change |(1:ℝ)-1| ≤ _
    simp only [sub_self,abs_zero]
    positivity
  | succ m ih => exact step_lip hI hc (ih hd hc) (kernel_range hd hc m (by simp [Gauss.unitInterval]))

end
end Dedekind.ParityPGF
