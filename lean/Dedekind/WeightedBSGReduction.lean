import Dedekind.JointMixing

/-! # Noncommutative weighted convolution and the high-energy middle level

All masses and norms use counting measure. The convolution identity records
the order of the two factors, including in nonabelian groups.
-/

open scoped Classical Pointwise

namespace Dedekind.WeightedBSG

variable {G : Type*} [Group G] [Fintype G]

noncomputable def conv (f g : G → ℝ) (z : G) : ℝ := ∑ x, f x * g (x⁻¹*z)
noncomputable def l2 (f : G → ℝ) : ℝ := Real.sqrt (∑ x, (f x)^2)

section Norm
omit [Group G]

theorem l2_nonneg (f : G → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _
theorem l2_sq (f : G → ℝ) : (l2 f)^2 = ∑ x, (f x)^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem l2_pos_of_sum_one (f : G → ℝ) (hf : ∑ x, f x = 1) : 0 < l2 f := by
  by_contra! h
  have he := le_antisymm h (l2_nonneg f)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ f (fun _ => 1)
  have hz : (∑ x, (f x)^2) = 0 := (l2_sq f).symm.trans (by rw [he]; norm_num)
  norm_num [hf,hz] at hcs

theorem l2_triangle (f g : G → ℝ) : l2 (fun x => f x + g x) ≤ l2 f + l2 g := by
  have hcross : (∑ x, f x*g x) ≤ l2 f * l2 g := by
    apply le_of_sq_le_sq _ (mul_nonneg (l2_nonneg f) (l2_nonneg g))
    rw [mul_pow, l2_sq, l2_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_sq_le_sq _ (add_nonneg (l2_nonneg _) (l2_nonneg _))
  rw [l2_sq, add_sq, l2_sq, l2_sq]
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith

theorem l2_mono {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : l2 f ≤ l2 g := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (hf x) (hle x) 2

theorem l2_const_mul (t : ℝ) (ht : 0 ≤ t) (f : G → ℝ) : l2 (fun x => t*f x) = t*l2 f := by
  simp only [l2, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

end Norm

private theorem conv_right_sum (f g : G → ℝ) (z : G) : conv f g z = ∑ y, g y * f (z*y⁻¹) := by
  apply Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight z))
  intro x
  simp [mul_comm (f x)]

theorem young_left (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) : l2 (conv f g) ≤ (∑ x, f x)*l2 g := by
  apply le_of_sq_le_sq _ (mul_nonneg (Finset.sum_nonneg fun x _ => hf x) (l2_nonneg g))
  rw [l2_sq, mul_comm (∑ x, f x) _, mul_pow]
  apply JointMixing.sum_path_rows_sumsq _ _ (fun x z => f x*g (x⁻¹*z)) f (l2 g) (fun x _ => hf x)
  intro x _
  have h := Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun z => (g z)^2)
  rw [l2_sq, mul_comm (∑ z, (g z)^2)]
  simp only [mul_pow, ← Finset.mul_sum]
  exact le_of_eq (congrArg (fun t => f x ^ 2 * t) h)

theorem young_right (f g : G → ℝ) (hg : ∀ x, 0 ≤ g x) : l2 (conv f g) ≤ (∑ x, g x)*l2 f := by
  apply le_of_sq_le_sq _ (mul_nonneg (Finset.sum_nonneg fun x _ => hg x) (l2_nonneg f))
  rw [l2_sq, mul_comm (∑ x, g x) _, mul_pow]
  simp only [conv_right_sum]
  apply JointMixing.sum_path_rows_sumsq _ _ (fun x z => g x*f (z*x⁻¹)) g (l2 f) (fun x _ => hg x)
  intro x _
  have h := Equiv.sum_comp (Equiv.mulRight x⁻¹) (fun z => (f z)^2)
  rw [l2_sq, mul_comm (∑ z, (f z)^2)]
  simp only [mul_pow, ← Finset.mul_sum]
  exact le_of_eq (congrArg (fun t => g x ^ 2 * t) h)

private theorem conv_add_left (f g h : G → ℝ) : conv (fun x => f x+g x) h = fun x => conv f h x+conv g h x := by
  funext z; simp [conv, add_mul, Finset.sum_add_distrib]

private theorem conv_add_right (f g h : G → ℝ) : conv f (fun x => g x+h x) = fun x => conv f g x+conv f h x := by
  funext z; simp [conv, mul_add, Finset.sum_add_distrib]

noncomputable def indicator (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

omit [Group G] in
private theorem indicator_sum (A : Finset G) : (∑ x, indicator A x) = (A.card : ℝ) := by simp [indicator]

omit [Fintype G] in
theorem pairs_card (A B : Finset G) (z : G) :
    ((A ×ˢ B).filter (fun t => t.1*t.2 = z)).card = (A.filter (fun a => a⁻¹*z ∈ B)).card := by
  apply Finset.card_bij (fun t _ => t.1)
  · intro t ht
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp ht).1, by simpa [← he] using (Finset.mem_product.mp ht).2⟩
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    change a = c at h; subst c
    have hb := (Finset.mem_filter.mp hab).2
    have hd := (Finset.mem_filter.mp hcd).2
    exact Prod.ext rfl (mul_left_cancel (hb.trans hd.symm))
  · intro a ha
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ha
    exact ⟨(a,a⁻¹*z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, by simp⟩, rfl⟩

theorem indicator_energy (A B : Finset G) : (l2 (conv (indicator A) (indicator B)))^2 = (A.mulEnergy B : ℝ) := by
  rw [l2_sq, Finset.mulEnergy_eq_sum_sq]
  push_cast
  apply Finset.sum_congr rfl
  intro z _
  rw [pairs_card]
  congr 1
  calc
    _ = ∑ x, if x ∈ A.filter (fun a => a⁻¹*z ∈ B) then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A <;> by_cases hy : x⁻¹*z ∈ B <;> simp [indicator, hx, hy]
    _ = _ := indicator_sum _

/-- A middle block with nonnegative small and large tails retains at least
half of the large-convolution signal when each of four Young errors costs
at most `e`. -/
private theorem middle_convolution (f l h m : G → ℝ) (decomp : f = fun x => (l x + h x) + m x)
    (e : ℝ) (hlf : l2 (conv l f) ≤ e) (hhf : l2 (conv h f) ≤ e)
    (hml : l2 (conv m l) ≤ e) (hmh : l2 (conv m h) ≤ e) :
    l2 (conv f f) ≤ 4*e + l2 (conv m m) := by
  have h1 : conv f f = fun x => (conv l f x + conv h f x) + conv m f x := by
    calc
      _ = conv (fun x => (l x+h x)+m x) f := congrArg (fun u => conv u f) decomp
      _ = _ := by rw [conv_add_left, conv_add_left]
  have h2 : conv m f = fun x => (conv m l x + conv m h x) + conv m m x := by
    calc
      _ = conv m (fun x => (l x+h x)+m x) := congrArg (conv m) decomp
      _ = _ := by rw [conv_add_right, conv_add_right]
  rw [h1]
  have h3 := l2_triangle (fun x => conv l f x + conv h f x) (conv m f)
  have h4 := l2_triangle (conv l f) (conv h f)
  have h5 := l2_triangle (fun x => conv m l x + conv m h x) (conv m m)
  have h6 := l2_triangle (conv m l) (conv m h)
  rw [← h2] at h5
  linarith

/-- A single explicit block suffices, so there is no logarithmic loss. A
failure of `K`-flattening of a symmetric probability mass gives an actual
symmetric set of the right size and with large noncommutative energy. -/
theorem high_energy_block (μ : G → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hprob : ∑ x, μ x = 1)
    (hsymm : ∀ x, μ x⁻¹ = μ x) (K : ℝ) (hK : 1 ≤ K)
    (hflat : l2 μ ≤ K * l2 (conv μ μ)) :
    ∃ A : Finset G, A⁻¹ = A ∧
      (∀ x ∈ A, (l2 μ / (8*K))^2 < μ x ∧ μ x ≤ 8*K*(l2 μ)^2) ∧
      1 ≤ 16*K^2*(A.card*(l2 μ)^2) ∧ A.card*(l2 μ)^2 ≤ 64*K^2 ∧
      (A.card : ℝ)^3 ≤ 2^32*K^12*(A.mulEnergy A : ℝ) := by
  classical
  let a := l2 μ
  have ha0 : 0 ≤ a := l2_nonneg _
  have ha : 0 < a := l2_pos_of_sum_one μ hprob
  have hK0 : 0 < K := by linarith
  let e := a / (8*K)
  let lo := e^2
  let hi := 8*K*a^2
  have he0 : 0 ≤ e := div_nonneg ha.le (by positivity)
  have he8 : 8*K*e = a := by dsimp [e]; field_simp
  have hea : e ≤ a := by dsimp [e]; apply div_le_self ha.le; linarith
  have hlohi : lo ≤ hi := (pow_le_pow_left₀ he0 hea 2).trans (by dsimp [hi]; nlinarith [mul_nonneg (show 0 ≤ 8*K-1 by linarith) (sq_nonneg a)])
  let A := Finset.univ.filter (fun x => lo < μ x ∧ μ x ≤ hi)
  let L (x : G) := if μ x ≤ lo then μ x else 0
  let H (x : G) := if hi < μ x then μ x else 0
  let M (x : G) := if x ∈ A then μ x else 0
  have memA (x) : x ∈ A ↔ lo < μ x ∧ μ x ≤ hi := by simp [A]
  have hL (x) : 0 ≤ L x := by dsimp [L]; split <;> simp [hμ]
  have hH (x) : 0 ≤ H x := by dsimp [H]; split <;> simp [hμ]
  have hM (x) : 0 ≤ M x := by dsimp [M]; split <;> simp [hμ]
  have hMμ (x) : M x ≤ μ x := by dsimp [M]; split <;> simp [hμ]
  have hMa : l2 M ≤ a := l2_mono hM hMμ
  have hM1 : (∑ x, M x) ≤ 1 := (Finset.sum_le_sum (fun x _ => hMμ x)).trans_eq hprob
  have hdecomp : μ = fun x => (L x+H x)+M x := by
    funext x
    by_cases hl : μ x ≤ lo
    · simp [L,H,M,memA,hl,not_lt.mpr hl,not_lt.mpr (hl.trans hlohi)]
    · by_cases hh : hi < μ x
      · simp [L,H,M,memA,hl,hh,not_le.mpr hh]
      · simp [L,H,M,memA,hl,hh,lt_of_not_ge hl,le_of_not_gt hh]
  have hl2 : l2 L ≤ e := by
    apply le_of_sq_le_sq _ he0
    rw [l2_sq]
    calc
      _ ≤ ∑ x, lo * μ x := by
        apply Finset.sum_le_sum
        intro x _
        dsimp [L]
        split
        · next h => simpa [pow_two] using mul_le_mul_of_nonneg_right h (hμ x)
        · simp [mul_nonneg (sq_nonneg e) (hμ x), lo]
      _ = e^2 := by rw [← Finset.mul_sum, hprob, mul_one]
  have hH1 : (∑ x, H x) * (8*K) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ha)).mp
    have hbound : hi * ∑ x, H x ≤ a^2 := by
      rw [Finset.mul_sum, show a^2 = ∑ x, (μ x)^2 from l2_sq _]
      apply Finset.sum_le_sum
      intro x _
      dsimp [H]
      split
      · next h => simpa [pow_two] using mul_le_mul_of_nonneg_right h.le (hμ x)
      · simp [sq_nonneg]
    dsimp [hi] at hbound
    nlinarith only [hbound]
  have hHa : (∑ x, H x)*a ≤ e := by
    apply (mul_le_mul_iff_left₀ (show 0 < 8*K by positivity)).mp
    nlinarith only [mul_le_mul_of_nonneg_right hH1 ha.le, he8]
  have hsignal : a ≤ 2*K*l2 (conv M M) := by
    have hlt := middle_convolution μ L H M hdecomp e
      ((young_right L μ hμ).trans (by rw [hprob, one_mul]; exact hl2))
      ((young_left H μ hH).trans hHa)
      ((young_left M L hM).trans (by simpa using mul_le_mul hM1 hl2 (l2_nonneg _) zero_le_one))
      ((young_right M H hH).trans ((mul_le_mul_of_nonneg_left hMa (Finset.sum_nonneg (fun x _ => hH x))).trans hHa))
    change a ≤ K * l2 (conv μ μ) at hflat
    nlinarith only [hflat, mul_le_mul_of_nonneg_left hlt hK0.le, he8]
  have him (x) : M x ≤ hi*indicator A x := by
    by_cases hx : x ∈ A
    · simpa [M,indicator,hx] using (memA x).mp hx |>.2
    · simp [M,indicator,hx]
  have hmi (x) : lo*indicator A x ≤ μ x := by
    by_cases hx : x ∈ A
    · simpa [indicator,hx] using ((memA x).mp hx).1.le
    · simp [indicator,hx,hμ]
  have hsizeHi : lo*A.card ≤ 1 := by
    simpa only [← Finset.mul_sum, indicator_sum, hprob] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hmi x)
  have hcard : (A.card : ℝ)*a^2 ≤ 64*K^2 := by
    dsimp [lo,e] at hsizeHi
    field_simp [hK0.ne'] at hsizeHi
    nlinarith only [hsizeHi]
  have hsumM : (∑ x, M x) ≤ hi*A.card := by
    simpa only [← Finset.mul_sum, indicator_sum] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => him x)
  have hsizeLo : 1 ≤ 16*K^2*(A.card*a^2) := by
    have hy := (young_left M M hM).trans (mul_le_mul hsumM hMa (l2_nonneg M) (by dsimp [hi]; positivity))
    have hh := hsignal.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    apply (mul_le_mul_iff_left₀ ha).mp
    dsimp [hi] at hh
    nlinarith only [hh]
  let I := indicator A
  have hpoint (z) : conv M M z ≤ hi^2*conv I I z := by
    unfold conv
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ ≤ (hi*I x)*(hi*I (x⁻¹*z)) := mul_le_mul (him _) (him _) (hM _) ((hM _).trans (him _))
      _ = _ := by ring
  have hconv0 (z) : 0 ≤ conv M M z := Finset.sum_nonneg (fun x _ => mul_nonneg (hM _) (hM _))
  have hMI := (l2_mono hconv0 hpoint).trans_eq (l2_const_mul (hi^2) (sq_nonneg _) (conv I I))
  have hEroot : 1 ≤ 128*K^3*(a^3*l2 (conv I I)) := by
    apply (mul_le_mul_iff_left₀ ha).mp
    have hh := hsignal.trans (mul_le_mul_of_nonneg_left hMI (by positivity))
    dsimp [hi] at hh
    nlinarith only [hh]
  have hE : 1 ≤ 16384*K^6*a^6*(A.mulEnergy A : ℝ) := by
    rw [← indicator_energy]
    change 1 ≤ 16384*K^6*a^6*l2 (conv I I)^2
    nlinarith only [pow_le_pow_left₀ zero_le_one hEroot 2]
  refine ⟨A, ?_, fun x hx => (memA x).mp hx, hsizeLo, hcard, ?_⟩
  · ext x; simp [A,hsymm]
  · calc
      _ ≤ A.card^3 * (16384*K^6*a^6*(A.mulEnergy A : ℝ)) := by simpa using mul_le_mul_of_nonneg_left hE (show 0 ≤ (A.card:ℝ)^3 by positivity)
      _ = (A.card*a^2)^3 * (16384*K^6*(A.mulEnergy A : ℝ)) := by ring
      _ ≤ (64*K^2)^3 * (16384*K^6*(A.mulEnergy A : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 3) (by positivity)
      _ = _ := by ring

end Dedekind.WeightedBSG
