import Dedekind.PrimePowerFlattening

/-! # Uniformly bounded convolution time along all powers of seven -/

open Filter
open scoped Topology

namespace Dedekind.PrimePowerFlattening

open WeightedBSG (l2)
open CoarseWalk (empirical shortWalk)

private theorem switch_powers (n : ℕ) (b : ℝ) :
    ((7:ℝ)^n)^b = ((7:ℝ)^b)^n := by
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤7),mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤7)]

private theorem absorbs_polynomial (b : ℝ) (hb : 0<b) :
    ∀ᶠ n : ℕ in atTop, 8^16*((n:ℝ)+1)^32 ≤ ((7:ℝ)^n)^b := by
  let R := (7:ℝ)^b
  let B : ℝ := 8^16*2^32
  have hr : 1<R := Real.one_lt_rpow (by norm_num) hb
  have hB : 0<B := by dsimp [B]; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 32 hr
  have hsmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)^32/R^n < B⁻¹ :=
    hlim.eventually_lt_const (inv_pos.mpr hB)
  filter_upwards [hsmall,eventually_ge_atTop 1] with n hn h1
  rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) n)] at hn
  have hh := mul_le_mul_of_nonneg_left hn.le hB.le
  rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul] at hh
  have h1' : 1≤(n:ℝ) := by exact_mod_cast h1
  have hp := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1)
    (show (n:ℝ)+1≤2*n by linarith) 32
  rw [mul_pow] at hp
  rw [switch_powers]
  change _ ≤ R^n
  calc
    _ ≤ 8^16*(2^32*(n:ℝ)^32) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = B*(n:ℝ)^32 := by dsimp [B]; ring
    _ ≤ _ := hh

private theorem eventual_scale (b : ℝ) (hb : 0<b) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ ((7:ℝ)^n)^b := by
  have h : Tendsto (fun n : ℕ => ((7:ℝ)^b)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hb)
  simpa only [switch_powers] using h.eventually_ge_atTop 2

private theorem choose_scales (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℕ, n/L≤s → s≤n →
      let q := (7:ℝ)^n
      let C := q^(12480*δ)
      8≤s ∧ 2≤q^δ ∧ indexBound s C≤(7:ℝ)^(s/4) ∧
        2*C^(wordLength L)*(indexBound s C)^3 ≤ q^(2*ζ) := by
  have hLr : 0<(L:ℝ) := by exact_mod_cast hL
  let J : ℝ := wordLength L
  have hJ : 0≤J := by dsimp [J]; positivity
  let b := min (ζ/8) (1/(16*(L:ℝ)))
  have hb : 0<b := lt_min (by positivity) (by positivity)
  let δ := b/(12480*(J+64))
  have hδ : 0<δ := by dsimp [δ]; positivity
  let e := 12480*δ
  have he : 0<e := by dsimp [e]; positivity
  have heq : e*(J+64)=b := by dsimp [e,δ]; field_simp
  have heJ : e*J≤b := by nlinarith only [heq,he]
  have he64 : e*64≤b := by nlinarith only [heq,mul_nonneg he.le hJ]
  have hbζ : 8*b≤ζ := by linarith [min_le_left (ζ/8) (1/(16*(L:ℝ)))]
  have hbL : 16*(L:ℝ)*b≤1 := by
    have hh := (le_div_iff₀ (show 0<16*(L:ℝ) by positivity)).mp
      (min_le_right (ζ/8) (1/(16*(L:ℝ))))
    dsimp [b]; linarith
  refine ⟨δ,hδ,?_⟩
  filter_upwards [absorbs_polynomial b hb,eventual_scale b hb,eventual_scale δ hδ,
    eventually_ge_atTop (8*L)] with n hpoly htwo hscale hn
  intro s hfrac hsn
  let q := (7:ℝ)^n
  let C := q^e
  have hq : 1≤q := one_le_pow₀ (by norm_num)
  have hqp : 0<q := zero_lt_one.trans_le hq
  have hCp : 0<C := Real.rpow_pos_of_pos hqp _
  have h8 : 8≤s := ((Nat.le_div_iff_mul_le hL).mpr hn).trans hfrac
  refine ⟨h8,hscale,?_,?_⟩
  all_goals
    have Hs : (s:ℝ)+1≤(n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hsn
    have Hpoly : 8^16*((s:ℝ)+1)^32≤q^b :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) Hs 32) (by norm_num)).trans hpoly
    have HC64 : C^64 ≤ q^b := by
      change (q^e)^64 ≤ _
      rw [←Real.rpow_mul_natCast hqp.le]
      exact Real.rpow_le_rpow_of_exponent_le hq (by exact_mod_cast he64)
    have hI : indexBound s C ≤ q^(2*b) := by
      calc
        _ = (8^16*((s:ℝ)+1)^32)*C^64 := by unfold indexBound; rw [mul_pow,←pow_mul]; ring
        _ ≤ q^b*q^b := mul_le_mul Hpoly HC64 (pow_nonneg hCp.le _) (Real.rpow_nonneg hqp.le _)
        _ = q^(2*b) := by rw [←Real.rpow_add hqp]; congr 1; ring
  · have hnlt : n<(s+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    have hns : n≤(8*(s/4))*L := hnlt.le.trans (Nat.mul_le_mul_right L (by omega))
    have hnsr : (n:ℝ)≤(8*((s/4:ℕ):ℝ))*L := by exact_mod_cast hns
    have hexp : (n:ℝ)*(2*b) ≤ ((s/4:ℕ):ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right hnsr (show 0≤2*b by positivity),
        mul_le_mul_of_nonneg_left hbL (Nat.cast_nonneg (s/4):0≤((s/4:ℕ):ℝ))]
    apply hI.trans
    change ((7:ℝ)^n)^(2*b) ≤ (7:ℝ)^(s/4)
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤7),←Real.rpow_natCast (7:ℝ) (s/4)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  · have HCJ : C^(wordLength L)≤q^b := by
      change (q^e)^(wordLength L) ≤ _
      rw [←Real.rpow_mul_natCast hqp.le]
      exact Real.rpow_le_rpow_of_exponent_le hq heJ
    have hI0 : 0 ≤ indexBound s C := by unfold indexBound; positivity
    calc
      _ ≤ (q^b * q^b) * (q^(2*b))^3 :=
        mul_le_mul (mul_le_mul htwo HCJ (pow_nonneg hCp.le _) (Real.rpow_nonneg hqp.le _))
          (pow_le_pow_left₀ hI0 hI 3) (pow_nonneg hI0 _) (by positivity)
      _ = q^(8*b) := by
        rw [←Real.rpow_add hqp,←Real.rpow_mul_natCast hqp.le,←Real.rpow_add hqp]
        congr 1; push_cast; ring
      _ ≤ q^(2*ζ) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)

/-- The same doubling time works for all coarse exponents above a fixed
positive fraction of the depth, uniformly for all sufficiently large moduli. -/
theorem eventual_flattening_uniform (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ s : ℕ, n/L≤s → s≤n → l2 (law n s k) ≤ ((7:ℝ)^n)^(-(3/2:ℝ)+ζ) := by
  obtain ⟨δ,hδ,hparams⟩ := choose_scales L hL ζ hζ
  let β : ℝ := 3/2-ζ
  obtain ⟨k,hk⟩ := exists_nat_ge (β/δ)
  have hcount : β ≤ (k:ℝ)*δ := (div_le_iff₀ hδ).mp hk
  refine ⟨k,?_⟩
  filter_upwards [hparams] with n hn
  intro s hfrac hsn
  obtain ⟨h8,hscale,hidx,hloss⟩ := hn s hfrac hsn
  have hpow : 3-2*β = 2*ζ := by dsimp [β]; ring
  have h := ProjectedWalk.doubling_exponent
    (f:=empirical (shortWalk (7^s) (7^n))) (fun _ => by unfold empirical; positivity)
    (CoarseWalk.empirical_total _) ((7:ℝ)^n) δ β (one_le_pow₀ (by norm_num)) k hcount
    (fun i _ => finite_step (L:=L) hsn h8 hL hfrac δ β i hscale hidx (by rwa [hpow]))
  simpa only [law,β,neg_sub,neg_add_eq_sub] using h

/-- The endpoint with coarse depth `floor(n/L)`. -/
theorem eventual_flattening (L : ℕ) (hL : 0<L) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      l2 (law n (n/L) k) ≤ ((7:ℝ)^n)^(-(3/2:ℝ)+ζ) := by
  obtain ⟨k,hk⟩ := eventual_flattening_uniform L hL ζ hζ
  exact ⟨k,hk.mono fun n hn => hn (n/L) le_rfl (Nat.div_le_self _ _)⟩

end Dedekind.PrimePowerFlattening
