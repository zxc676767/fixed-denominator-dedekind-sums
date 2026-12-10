import Dedekind.MixedWalkDecay
import Dedekind.ProjectiveMixing

/-! # Centered affine interval tests on the full composite projective line -/

open Filter Finset
open scoped Classical Topology InnerProductSpace

namespace Dedekind.MixedWalk

open ProjectiveAction ProjectiveFibers UnitaryKernelSplit
open SpectralShortWalk (operator sigma)

noncomputable section

set_option maxHeartbeats 1000000 in
theorem eventual_interval (L : ℕ) (hL : 0<L) (θ : ℝ) (hθ : 0<θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, [NeZero a] → a.Coprime 7 →
      (a:ℝ)≤((7:ℝ)^n)^(θ/24) → ∀ (m : ℕ), m≤n → ((7:ℝ)^n)^θ ≤ (7:ℝ)^(m+1) →
      ∀ {ι : Type*} (S : Finset ι) (w l r : ι → ℝ), (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) →
      let M := a*7^n
      let v := intervalTest M S w l r
      let A := Real.sqrt (Nat.card (Line M):ℝ)*((∑ i ∈ S, |w i|)*(2*(7:ℝ)^m/(7:ℝ)^n))
      ‖operator (permRep M) (sigma (7^(n/L)) M) v‖ ≤ ((7:ℝ)^n)^(-ε)*(‖v‖+A)+A := by
  obtain ⟨ε,hε,ht⟩ := eventual_kernel_decay.{0} L hL θ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with n hn
  intro a _ hc ha m hm hcut ι S w l r hi
  dsimp only
  let M := a*7^n
  let h := Nat.mul_dvd_mul_left a (pow_dvd_pow 7 hm)
  let ρ := permRep M
  let K := (DenseGroup.reduction h).ker
  let μ := sigma (7^(n/L)) M
  let T := operator ρ μ
  let v := intervalTest M S w l r
  let A := Real.sqrt (Nat.card (Line M):ℝ)*((∑ i ∈ S, |w i|)*(2*(7:ℝ)^m/(7:ℝ)^n))
  let b := ((7:ℝ)^n)^(-ε)
  have hb : 0≤b := by dsimp [b]; positivity
  have hμ := SpectralShortWalk.sigma_probability (7^(n/L)) M
  have hu := permRep_unitary M
  have hall : AllIrrepBound.{0,0} K (fun g => (μ g:ℂ)) b := by
    intro E _ _ _ _ τ hU hI hd
    exact hn a hc ha τ hU hI m hm hcut hd
  have hhigh : ‖T (v-low h v)‖ ≤ b*‖v-low h v‖ :=
    fourier_bound_of_inner_fixed_zero ρ hu K _ hb hall
      (fun w hw => residual_orthogonal h v w (fun g => hw g.val g.property))
  have hratio : 2*((a*7^m:ℕ):ℝ)/((a*7^n:ℕ):ℝ)=2*(7:ℝ)^m/(7:ℝ)^n := by
    push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne a)]
  have hlow : ‖low h v‖≤A := by simpa only [A,v,M,hratio] using low_test_norm h S w l r hi
  change ‖T v‖≤b*(‖v‖+A)+A
  calc
    _ = ‖T (v-low h v)+T (low h v)‖ := by rw [←map_add,sub_add_cancel]
    _ ≤ ‖T (v-low h v)‖+‖T (low h v)‖ := norm_add_le _ _
    _ ≤ b*‖v-low h v‖+‖low h v‖ := add_le_add hhigh (empirical_contraction ρ hu μ hμ.1 hμ.2 _)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add_left hlow _)) hb) hlow

/-- Quantitative operator bound at full modulus `a*7^n` for tests of growing
complexity, uniform in `a` as well as the locations and weights of the intervals. -/
theorem eventual_bounded (L D : ℕ) (hL : 0<L) (hD : 0<D) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, [NeZero a] → a.Coprime 7 →
      (a:ℝ)≤((7:ℝ)^n)^((1/(D:ℝ))/24) → ∀ {ι : Type*}
      (S : Finset ι) (w l r : ι → ℝ), (∀ i ∈ S, 0≤l i ∧ l i≤r i ∧ r i≤1) →
      let E := (7:ℝ)^n
      let M := a*7^n
      let v := intervalTest M S w l r
      (∑ i ∈ S, |w i|)≤E^(1-2/(D:ℝ)) → (∀ P, ‖v P‖≤1) →
      ‖operator (permRep M) (sigma (7^(n/L)) M) v‖ ≤
        Real.sqrt (Nat.card (Line M):ℝ)*(3*E^(-ε)+2*E^(-(1/(D:ℝ)))) := by
  let θ := 1/(D:ℝ)
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨ε,hε,ht⟩ := eventual_interval L hL θ hθ
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with n hn
  intro a _ hc ha ι S w l r hi
  let E := (7:ℝ)^n
  let M := a*7^n
  let N := Real.sqrt (Nat.card (Line M):ℝ)
  let v := intervalTest M S w l r
  have hE : 1≤E := one_le_pow₀ (by norm_num)
  have hpos : 0<E := zero_lt_one.trans_le hE
  have hN : 0≤N := Real.sqrt_nonneg _
  have hs := cutoff_scale n D hD
  dsimp only
  intro hJ hsup
  have hT := hn a hc ha (n/D) (Nat.div_le_self _ _) hs.2 S w l r hi
  have hnorm : ‖v‖≤N := by simpa [N] using vector_norm_bound v zero_le_one hsup
  let J := ∑ i ∈ S, |w i|
  have he : J*(2*(7:ℝ)^(n/D)/E)≤2*E^(-θ) := by
    calc
      _ = 2*(J*((7:ℝ)^(n/D)))/E := by ring
      _ ≤ 2*(E^(1-2/(D:ℝ))*E^θ)/E := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hJ hs.1 (by positivity) (Real.rpow_nonneg hpos.le _))
          (by norm_num)) hpos.le
      _ = 2*E^(-θ) := by
        have h : (1-2/(D:ℝ)+θ)-1 = -θ := by dsimp [θ]; ring
        calc
          _ = 2*(E^(1-2/(D:ℝ)+θ)/E^(1:ℝ)) := by rw [Real.rpow_add hpos,Real.rpow_one,mul_div_assoc]
          _ = _ := by rw [←Real.rpow_sub hpos,h]
  have hz : E^(-θ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hE (neg_nonpos.mpr hθ.le)
  let A := N*(J*(2*(7:ℝ)^(n/D)/E))
  have ha₁ : A≤N*(2*E^(-θ)) := mul_le_mul_of_nonneg_left he hN
  have ha₂ : A≤2*N := ha₁.trans (by nlinarith [mul_nonneg hN (sub_nonneg.mpr hz)])
  change ‖operator (permRep M) (sigma (7^(n/L)) M) v‖ ≤ E^(-ε)*(‖v‖+A)+A at hT
  apply hT.trans
  calc
    _ ≤ E^(-ε)*(N+2*N)+N*(2*E^(-θ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hnorm ha₂) (Real.rpow_nonneg hpos.le _)) ha₁
    _ = _ := by ring

end
end Dedekind.MixedWalk
