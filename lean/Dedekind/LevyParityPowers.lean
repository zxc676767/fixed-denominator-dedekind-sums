import Dedekind.LevyParityFixed

/-! # Alternating profiles as a joint generating function of actual threshold counts -/

namespace Dedekind.ParityPGF
noncomputable section

/-- First and second coordinates count positions 1,3,... and 2,4,... respectively. -/
def hits : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (0,0)
  | b::w, B => ((if B≤b then 1 else 0)+(hits w B).2,(hits w B).1)

theorem mark_powers (w : List ℕ) (B : ℕ) (z₁ z₂ : ℝ) :
    mark w B z₁ z₂=z₁^(hits w B).1*z₂^(hits w B).2 := by
  induction w generalizing z₁ z₂ with
  | nil => simp [mark,test,hits]
  | cons b w ih =>
    by_cases h : B≤b <;> simp [hits,mark_cons,ih,h,pow_add] <;> ring

theorem test_mul (w : List ℕ) (f g f' g' : ℕ → ℝ) :
    test w (fun b => f b*f' b) (fun b => g b*g' b)=test w f g*test w f' g' := by
  induction w generalizing f g f' g' with
  | nil => simp [test]
  | cons b w ih => simp [test,ih]; ring

private theorem factor_before (c : Profile) (b : ℕ) (hc : ∀ p∈c, b≤p.1) : factor c b=1 := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    have h : b≤N := hc (N,z) (by simp)
    simp [factor,h,ih (fun p hp => hc p (by simp [hp]))]

theorem factor_product_head (b N : ℕ) (z : ℝ) (c : Profile) (hc : ∀ p∈c, N≤p.1) :
    factor ((N,z)::c) b=atThreshold (N+1) z b*factor c b := by
  by_cases h : b≤N
  · have he := factor_before c b (fun p hp => h.trans (hc p hp))
    simp [factor,atThreshold,h,he,show ¬N+1≤b by omega]
  · simp [factor,atThreshold,h,show N+1≤b by omega]

abbrev Ordered (c : Profile) := c.Pairwise (fun a b => a.1≤b.1)

def powers (c : Profile) (w : List ℕ) (odd : Bool) : ℝ :=
  (c.map (fun p => p.2^(if odd then (hits w (p.1+1)).1 else (hits w (p.1+1)).2))).prod

private theorem products (c : Profile) (w : List ℕ) (hc : Ordered c) :
    test w (factor c) (fun _ => 1)=powers c w true ∧ test w (fun _ => 1) (factor c)=powers c w false := by
  have hone : test w (fun _ => 1) (fun _ => 1)=1 := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [test,ih]
  induction c with
  | nil => simpa [factor,powers] using And.intro hone hone
  | cons p c ih =>
    rcases p with ⟨N,z⟩
    obtain ⟨hl,ho⟩ := List.pairwise_cons.mp hc
    obtain ⟨h₁,h₂⟩ := ih ho
    have hf : factor ((N,z)::c)=(fun b => atThreshold (N+1) z b*factor c b) :=
      funext fun b => factor_product_head b N z c hl
    have hone' : atThreshold (N+1) 1=(fun _ => 1) := funext fun b => by simp [atThreshold]
    have hz₁ : test w (atThreshold (N+1) z) (fun _ => 1)=z^(hits w (N+1)).1 := by
      simpa only [mark,hone',one_pow,mul_one] using mark_powers w (N+1) z 1
    have hz₂ : test w (fun _ => 1) (atThreshold (N+1) z)=z^(hits w (N+1)).2 := by
      simpa only [mark,hone',one_pow,one_mul] using mark_powers w (N+1) 1 z
    constructor
    · simpa [hf,powers,hz₁,h₁] using test_mul w (atThreshold (N+1) z) (fun _ => 1) (factor c) (fun _ => 1)
    · simpa [hf,powers,hz₂,h₂] using test_mul w (fun _ => 1) (atThreshold (N+1) z) (fun _ => 1) (factor c)

/-- Every component is the power of its actual odd/even exceedance count. -/
theorem wordTest_cumulative (c d : Profile) (w : List ℕ) (hc : Ordered c) (hd : Ordered d) :
    wordTest c d w=powers c w true*powers d w false := by
  simpa only [wordTest,mul_one,one_mul,(products c w hc).1,(products d w hd).2] using
    test_mul w (factor c) (fun _ => 1) (fun _ => 1) (factor d)

end
end Dedekind.ParityPGF
