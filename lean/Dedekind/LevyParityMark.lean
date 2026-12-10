import Dedekind.LevyCountFixed

/-! # Alternating digit tests on the actual word and its reverse -/

namespace Dedekind.ParityPGF
local notation "unitInterval" => Gauss.unitInterval
noncomputable section

/-- The first, third, ... digit uses `f`, and the second, fourth, ... uses `g`. -/
def test : List ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | [], _, _ => 1
  | b::w, f, g => f b * test w g f

theorem test_range (w : List ℕ) {f g : ℕ → ℝ} (hf : ∀ b, f b ∈ unitInterval)
    (hg : ∀ b, g b ∈ unitInterval) : test w f g ∈ unitInterval := by
  induction w generalizing f g with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons b w ih =>
    exact ⟨mul_nonneg (hf b).1 (ih hg hf).1,
      (mul_le_of_le_one_right (hf b).1 (ih hg hf).2).trans (hf b).2⟩

theorem test_append (u v : List ℕ) (f g : ℕ → ℝ) :
    test (u++v) f g = test u f g * (if Even u.length then test v f g else test v g f) := by
  induction u generalizing f g with
  | nil => simp [test]
  | cons b u ih =>
    by_cases he : Even u.length
    · have hn : ¬Even (u.length+1) := by simp only [Nat.even_iff] at *; omega
      simp [test,ih,he,hn,mul_assoc]
    · have hn : Even (u.length+1) := by simp only [Nat.even_iff] at *; omega
      simp [test,ih,he,hn,mul_assoc]

theorem test_reverse (w : List ℕ) (f g : ℕ → ℝ) :
    test w.reverse f g = if Even w.length then test w g f else test w f g := by
  induction w generalizing f g with
  | nil => simp [test]
  | cons b w ih =>
    by_cases he : Even w.length
    · have hn : ¬Even (w.length+1) := by simp only [Nat.even_iff] at *; omega
      simp [List.reverse_cons,test_append,ih,he,hn,test,mul_comm]
    · have hn : Even (w.length+1) := by simp only [Nat.even_iff] at *; omega
      simp [List.reverse_cons,test_append,ih,he,hn,test,mul_comm]

theorem test_prefix {v w : List ℕ} (hp : v <+: w) {f g : ℕ → ℝ}
    (hf : ∀ b, f b∈unitInterval) (hg : ∀ b, g b∈unitInterval) : test w f g ≤ test v f g := by
  obtain ⟨u,rfl⟩ := hp
  rw [test_append]
  apply mul_le_of_le_one_right (test_range v hf hg).1
  split
  · exact (test_range u hf hg).2
  · exact (test_range u hg hf).2

def atThreshold (B : ℕ) (z : ℝ) (b : ℕ) : ℝ := if B≤b then z else 1

def mark (w : List ℕ) (B : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  test w (atThreshold B z₁) (atThreshold B z₂)

theorem atThreshold_range (B : ℕ) {z : ℝ} (hz : z∈unitInterval) (b : ℕ) :
    atThreshold B z b ∈ unitInterval := by
  unfold atThreshold
  split
  · exact hz
  · exact ⟨zero_le_one,le_rfl⟩

theorem mark_cons (b : ℕ) (w : List ℕ) (B : ℕ) (z₁ z₂ : ℝ) :
    mark (b::w) B z₁ z₂ = (if B≤b then z₁ else 1)*mark w B z₂ z₁ := rfl

theorem mark_append (u v : List ℕ) (B : ℕ) (z₁ z₂ : ℝ) :
    mark (u++v) B z₁ z₂ = mark u B z₁ z₂ *
      (if Even u.length then mark v B z₁ z₂ else mark v B z₂ z₁) := test_append ..

theorem mark_reverse (w : List ℕ) (B : ℕ) (z₁ z₂ : ℝ) :
    mark w.reverse B z₁ z₂ = if Even w.length then mark w B z₂ z₁ else mark w B z₁ z₂ :=
  test_reverse ..

theorem mark_mem_Icc (w : List ℕ) (B : ℕ) {z₁ z₂ : ℝ}
    (h₁ : z₁∈unitInterval) (h₂ : z₂∈unitInterval) : mark w B z₁ z₂ ∈ unitInterval :=
  test_range w (atThreshold_range B h₁) (atThreshold_range B h₂)

theorem mark_of_small (w : List ℕ) (B : ℕ) (z₁ z₂ : ℝ) (hw : ∀ b∈w, b<B) :
    mark w B z₁ z₂ = 1 := by
  induction w generalizing z₁ z₂ with
  | nil => rfl
  | cons b w ih =>
    rw [mark_cons,if_neg (not_le.mpr (hw b (by simp))),ih _ _ (fun b hb => hw b (by simp [hb])),one_mul]

end
end Dedekind.ParityPGF
