import Dedekind.SevenEntireCountTransfer
import Dedekind.SevenEntirePoissonCoefficients

/-! # Reassembling the generating function of the full digit expansion -/

open Filter
open scoped Topology
namespace Dedekind.SevenEntire
open SevenStoppedCorrelation (cutoff)
open StoppedMaximum (logQ window chi)
open FixedDenominator (rate exceed)

noncomputable section

def scaledEndPGF (α x z : ℝ) (n : ℕ) := endPGF (7^n) (cutoff α n) (window x n+1) z

def endMean (α x z : ℝ) := Real.exp (-((1-z)*(α/chi/x)/Real.log 2))

def SinglePGF (h γ α x z : ℝ) : Prop := Tendsto
  (fun n => sidePGF h γ (cutoff α n) (window x n+1) z) atTop (𝓝 (endMean α x z))

/-- The empirical PGF of the whole expansion has Poisson exponent once the
two single-interval generating functions hold for every fixed stopping depth. -/
theorem whole_pgf_of_single {x z : ℝ} (hx : 0<x) (hz : z∈Gauss.unitInterval)
    (h₁ : ∀ α : ℝ, 0<α → α<1/2 → SinglePGF 1 1 α x z)
    (h₂ : ∀ α : ℝ, 0<α → α<1/2 → SinglePGF (1/2) 2 α x z) :
    Tendsto (fun n : ℕ => average (7^n) (fun a => z^(exceed (7^n) a x))) atTop
      (𝓝 (Real.exp (-(1-z)*(rate x)))) := by
  let L := fun α => (endMean α x z)^2
  have ends (α : ℝ) (hα : 0<α) (ha : α<1/2) : Tendsto (scaledEndPGF α x z) atTop (𝓝 (L α)) := by
    have hprod := Filter.Tendsto.mul (h₁ α hα ha) (h₂ α hα ha)
    have h := (end_pgf_transfer hα ha hx hz).add hprod
    simpa only [scaledEndPGF,sub_add_cancel,zero_add,L,sq] using h
  have hval : L (1/2) = Real.exp (-(1-z)*(rate x)) := by
    unfold L endMean chi rate
    rw [sq,←Real.exp_add]
    congr 1
    field_simp [hx.ne',Real.pi_ne_zero,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  rw [←hval]
  have hcont : Continuous L := by dsimp [L,endMean]; fun_prop
  have hq : Tendsto (fun n : ℕ => (7:ℕ)^n) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hep : 0<ε/3 := by positivity
  obtain ⟨α₀,h₀,hhi,hom⟩ := omittedMassAt_arbitrarily_small hx hep
  have hnear := (Metric.tendsto_nhds.mp (hcont.continuousAt (x:=1/2)).tendsto) (ε/3) hep
  have hpart : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α₀<α ∧ dist (L α) (L (1/2))<ε/3 :=
    ((lt_mem_nhds hhi).and hnear).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ α : ℝ in 𝓝[<] (1/2 : ℝ), α<1/2 := self_mem_nhdsWithin
  obtain ⟨α,ha,hα₀,hαclose⟩ := (hh.and hpart).exists
  have hα := h₀.trans hα₀
  have ht := (Metric.tendsto_nhds.mp (ends α hα ha)) (ε/3) hep
  filter_upwards [scaled_pgf_omission (x:=x) hα ha hz,hq.eventually (hom α hα₀.le ha),ht] with n ho hsmall hn
  rw [Real.dist_eq] at hαclose hn ⊢
  have hmain : average (7^n) (fun a => z^(exceed (7^n) a x)) = countPGF (7^n) (window x n+1) z := by
    simp only [exceed,countPGF,window,logQ,Nat.cast_pow,Nat.cast_ofNat]
  rw [hmain]
  have hA := abs_le.mp ho
  have hB := abs_lt.mp hn
  have hC := abs_lt.mp hαclose
  change |countPGF (7^n) (window x n+1) z-L (1/2)|<ε
  change -(omittedMassAt (7^n) α x)≤countPGF (7^n) (window x n+1) z-scaledEndPGF α x z n ∧
    countPGF (7^n) (window x n+1) z-scaledEndPGF α x z n≤omittedMassAt (7^n) α x at hA
  exact abs_lt.mpr ⟨by linarith only [hA.1,hB.1,hC.1,hsmall],by linarith only [hA.2,hB.2,hC.2,hsmall]⟩

end
end Dedekind.SevenEntire
