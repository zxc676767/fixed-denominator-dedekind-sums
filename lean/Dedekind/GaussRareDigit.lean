import Dedekind.GaussInvariant

/-! # Gauss transfer with a cutoff on the next partial quotient -/

open Finset Set Filter
open scoped Topology BigOperators

namespace Dedekind.Gauss

noncomputable section

/-- Only branches whose partial quotient is at most N survive. -/
def shortStep (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, weight n x * f (branch n x)

/-- Weight a digit greater than N by z. Iteration gives the probability
generating function for the number of such digits. -/
def markedStep (N : ℕ) (z : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  z*transfer f x + (1-z)*shortStep N f x

def digitPGF (N : ℕ) (z : ℝ) (m : ℕ) : ℝ → ℝ :=
  (markedStep N z)^[m] (fun _ => 1)

private theorem short_range {f : ℝ → ℝ} (hf : MapsTo f unitInterval unitInterval)
    (N : ℕ) {x : ℝ} (hx : x ∈ unitInterval) : shortStep N f x ∈ unitInterval := by
  unfold shortStep
  refine ⟨sum_nonneg (fun n _ => mul_nonneg (weight_nonneg n hx.1) (hf (branch_mem n hx.1)).1), ?_⟩
  calc
    _ ≤ ∑ n ∈ range N, weight n x := sum_le_sum fun n _ => mul_le_of_le_one_right
      (weight_nonneg n hx.1) (hf (branch_mem n hx.1)).2
    _ = 1-tail N x := sum_weights N hx.1
    _ ≤ 1 := sub_le_self _ (div_nonneg (by linarith [hx.1]) (den_pos N hx.1).le)

private theorem transfer_range {f : ℝ → ℝ} (hf : MapsTo f unitInterval unitInterval)
    {x : ℝ} (hx : x ∈ unitInterval) : transfer f x ∈ unitInterval := by
  have hp (n : ℕ) : 0 ≤ weight n x * f (branch n x) :=
    mul_nonneg (weight_nonneg n hx.1) (hf (branch_mem n hx.1)).1
  have hb (n : ℕ) : weight n x * f (branch n x) ≤ weight n x :=
    mul_le_of_le_one_right (weight_nonneg n hx.1) (hf (branch_mem n hx.1)).2
  have hw := (weights_hasSum hx.1).summable
  exact ⟨tsum_nonneg hp, (Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le hp hb hw) hw).trans_eq
    (weights_hasSum hx.1).tsum_eq⟩

theorem digitPGF_range (N : ℕ) {z : ℝ} (hz : z ∈ unitInterval) (m : ℕ) :
    MapsTo (digitPGF N z m) unitInterval unitInterval := by
  induction m with
  | zero => intro x _; exact ⟨zero_le_one,le_rfl⟩
  | succ m ih =>
    intro x hx
    have hT := transfer_range ih hx
    have hK := short_range ih N hx
    have hz' : 0 ≤ 1-z := sub_nonneg.mpr hz.2
    unfold digitPGF
    rw [Function.iterate_succ_apply']
    change z*transfer (digitPGF N z m) x + (1-z)*shortStep N (digitPGF N z m) x ∈ unitInterval
    exact ⟨add_nonneg (mul_nonneg hz.1 hT.1) (mul_nonneg hz' hK.1), by
      linarith [mul_le_of_le_one_right hz.1 hT.2, mul_le_of_le_one_right hz' hK.2]⟩

private theorem tail_lip (N : ℕ) : Lip (1/((N : ℝ)+1)) (tail N) := by
  intro x hx y hy
  have hd1 := den_pos N hx.1
  have hd2 := den_pos N hy.1
  have hN : 0 < (N : ℝ)+1 := by positivity
  have he : tail N x - tail N y = ((N : ℝ)/(den N x*den N y))*(x-y) := by
    unfold tail
    field_simp [hd1.ne',hd2.ne']
    unfold den
    ring
  rw [he, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hd1 hd2).le)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (div_le_div_iff₀ (mul_pos hd1 hd2) hN).mpr
  have h₁ : (N : ℝ) ≤ den N x := by unfold den; linarith [hx.1]
  have h₂ : (N : ℝ)+1 ≤ den N y := by unfold den; linarith [hy.1]
  simpa using mul_le_mul h₁ h₂ hN.le hd1.le

theorem short_lip {N : ℕ} (hN : 4 ≤ N) {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : Lip L f) (h0 : f 0 ∈ unitInterval) :
    Lip (124/125*L + 1/((N : ℝ)+1)) (shortStep N f) := by
  intro x hx y hy
  have he : shortStep N f x-shortStep N f y =
      (cut N f x-cut N f y)-(tail N x-tail N y)*f 0 := by unfold cut shortStep; ring
  have ht := tail_lip N x hx y hy
  have hK := cut_lipschitz hL hf hN x hx y hy
  rw [he]
  calc
    _ ≤ |cut N f x-cut N f y| + |(tail N x-tail N y)*f 0| := abs_sub _ _
    _ ≤ 124/125*L*|x-y| + 1/((N : ℝ)+1)*|x-y| := by
      rw [abs_mul, abs_of_nonneg h0.1]
      exact add_le_add hK ((mul_le_of_le_one_right (abs_nonneg _) h0.2).trans ht)
    _ = _ := by ring

/-- All time horizons share the same small Lipschitz bound. -/
theorem digitPGF_lip {N : ℕ} (hN : 4 ≤ N) {z : ℝ} (hz : z ∈ unitInterval) (m : ℕ) :
    Lip (125/((N : ℝ)+1)) (digitPGF N z m) := by
  let L : ℝ := 125/((N : ℝ)+1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hz' : 0 ≤ 1-z := sub_nonneg.mpr hz.2
  induction m with
  | zero => intro x _ y _; simpa [digitPGF] using mul_nonneg hL (abs_nonneg (x-y))
  | succ m ih =>
    intro x hx y hy
    let f := digitPGF N z m
    have hT := transfer_lipschitz hL ih x hx y hy
    have hK := short_lip hN hL ih (digitPGF_range N hz m (show (0:ℝ) ∈ unitInterval by simp [unitInterval])) x hx y hy
    have hg (v : ℝ) : digitPGF N z (m+1) v = z*transfer f v + (1-z)*shortStep N f v := by
      unfold digitPGF
      rw [Function.iterate_succ_apply']
      rfl
    rw [hg,hg, show z*transfer f x+(1-z)*shortStep N f x-(z*transfer f y+(1-z)*shortStep N f y) =
      z*(transfer f x-transfer f y)+(1-z)*(shortStep N f x-shortStep N f y) by ring]
    calc
      _ ≤ |z*(transfer f x-transfer f y)|+|(1-z)*(shortStep N f x-shortStep N f y)| := abs_add_le ..
      _ ≤ z*(124/125*L*|x-y|)+(1-z)*((124/125*L+1/((N:ℝ)+1))*|x-y|) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg hz']
        exact add_le_add (mul_le_mul_of_nonneg_left hT hz.1) (mul_le_mul_of_nonneg_left hK hz')
      _ = 125/((N:ℝ)+1)*|x-y|-z*(1/((N:ℝ)+1)*|x-y|) := by dsimp only [L]; ring
      _ ≤ 125/((N:ℝ)+1)*|x-y| := sub_le_self _ (mul_nonneg hz.1 (by positivity))

/-- Each inverse branch receives exactly the weight for a single hit or miss. -/
theorem markedStep_weighted (N : ℕ) (z : ℝ) {f : ℝ → ℝ} (hf : MapsTo f unitInterval unitInterval)
    {x : ℝ} (hx : x ∈ unitInterval) : markedStep N z f x =
      ∑' n : ℕ, (if n < N then 1 else z)*weight n x*f (branch n x) := by
  let t (n : ℕ) := weight n x*f (branch n x)
  have ht : Summable t := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (weight_nonneg n hx.1) (hf (branch_mem n hx.1)).1)
    (fun n => mul_le_of_le_one_right (weight_nonneg n hx.1) (hf (branch_mem n hx.1)).2)
    (weights_hasSum hx.1).summable
  let h (n : ℕ) := if n < N then (1-z)*t n else 0
  have hzero (n : ℕ) (hn : n ∉ range N) : h n = 0 := by simp [h, mem_range.not.mp hn]
  have hfin : HasSum h ((1-z)*shortStep N f x) := by
    have hbase : HasSum h (∑ n ∈ range N, h n) := hasSum_sum_of_ne_finset_zero hzero
    have he : (∑ n ∈ range N, h n) = (1-z)*shortStep N f x := by
      unfold shortStep
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      simp [h,t,mem_range.mp hn]
    rwa [← he]
  have hs := (ht.hasSum.mul_left z).add hfin
  calc
    _ = z*(∑' n, t n)+(1-z)*shortStep N f x := rfl
    _ = ∑' n, (z*t n+h n) := hs.tsum_eq.symm
    _ = _ := by
      apply tsum_congr
      intro n
      by_cases hn : n < N <;> simp [h, t, hn] <;> ring

end
end Dedekind.Gauss
