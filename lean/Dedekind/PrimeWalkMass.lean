import Dedekind.SpectralShortWalkLaw
import Dedekind.MixedWalkProjection

/-! # Recovering one dense set of actual translation pairs from a heavy coset -/

open Finset
open scoped Classical Pointwise
namespace Dedekind.PrimeWalk
open Nonsplit (SL)
open ProjectedWalk (doubles)
open CoarseWalk (empirical shortWalk)
open SpectralShortWalk (sigma doubleTranslation)
noncomputable section

variable {G : Type*} [Group G] [Fintype G]

private theorem convolution_shift (f h v : G→ℝ) (hn : ∀ x,0≤f x) (hs : ∑ x,f x=1) :
    ∃ b : G, (∑ z,WeightedBSG.conv f h z*v z)≤∑ z,h z*v (b*z) := by
  let V (b : G) := ∑ z,h z*v (b*z)
  obtain ⟨b,_,hb⟩ := univ.exists_max_image V univ_nonempty
  refine ⟨b,?_⟩
  rw [ProjectedWalk.conv_test]
  calc
    _ ≤ ∑ x,f x*V b := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hb x hx) (hn x)
    _ = V b := by rw [←sum_mul,hs,one_mul]

private theorem last_shift (f : G→ℝ) (hn : ∀ x,0≤f x) (hs : ∑ x,f x=1) (k : ℕ) (v : G→ℝ) :
    ∃ b : G, (∑ z,doubles f k z*v z)≤∑ z,f z*v (b*z) := by
  induction k generalizing v with
  | zero => exact ⟨1,by simp [doubles]⟩
  | succ k ih =>
    obtain ⟨hn',hs'⟩ := ProjectedWalk.doubles_probability hn hs k
    obtain ⟨b,hb⟩ := convolution_shift (doubles f k) (doubles f k) v hn' hs'
    obtain ⟨c,hc⟩ := ih (fun z => v (b*z))
    exact ⟨b*c,hb.trans (by simpa only [mul_assoc] using hc)⟩

theorem translation_test (H M k : ℕ) [NeZero H] [NeZero M] (v : SL M→ℝ) :
    ∃ b : SL M, (∑ z,doubles (empirical (shortWalk H M)) k z*v z)≤
      (∑ i : ZMod H×ZMod H,v (b*doubleTranslation H M i))/((H:ℝ)*H) := by
  obtain ⟨b,hb⟩ := last_shift (empirical (shortWalk H M)) (fun _ => by unfold empirical; positivity)
    (CoarseWalk.empirical_total _) k v
  have hs := SpectralShortWalk.sigma_probability H M
  have hsum : ∑ z,SpectralShortWalk.reflect (sigma H M) z=1 :=
    (Equiv.sum_comp (Equiv.inv (SL M)) (sigma H M)).trans hs.2
  obtain ⟨c,hc⟩ := convolution_shift (SpectralShortWalk.reflect (sigma H M)) (sigma H M)
    (fun z => v (b*z)) (fun z => hs.1 z⁻¹) hsum
  rw [←SpectralShortWalk.shortWalk_law] at hc
  refine ⟨b*c,hb.trans (hc.trans_eq ?_)⟩
  change (∑ z,empirical (doubleTranslation H M) z*v (b*(c*z)))=_
  rw [CoarseWalk.empirical_test (doubleTranslation H M) (fun z => v (b*(c*z)))]
  simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul,mul_assoc]

theorem projected_mass {M p : ℕ} [NeZero M] [NeZero p] (hp : p∣M) (H k : ℕ) [NeZero H]
    (A : Finset (SL M)) (g : SL M) :
    (∑ x∈({g}*A:Finset _),doubles (empirical (shortWalk H M)) k x)≤
    ∑ x∈({DenseGroup.reduction hp g}*A.image (DenseGroup.reduction hp):Finset _),
      doubles (empirical (shortWalk H p)) k x := by
  let f := doubles (empirical (shortWalk H M)) k
  let π := DenseGroup.reduction hp
  let S := ({g}*A:Finset _)
  let T := S.image π
  have he := ProjectedWalk.push_test π f (fun x => if x∈T then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter] at he
  rw [show (univ.filter (·∈T))=T by ext; simp] at he
  have hnon := (ProjectedWalk.doubles_probability (f:=empirical (shortWalk H M))
    (fun _ => by unfold empirical; positivity) (CoarseWalk.empirical_total _) k).1
  have hle : (∑ x∈S,f x) ≤ ∑ y∈T,ProjectedWalk.push π f y := by
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩)
    exact fun x _ _ => hnon x
  simpa only [T,S,f,π,Finset.image_mul,Finset.image_singleton,ProjectedWalk.push_doubles,
    MixedWalk.push_empirical,MixedWalk.reduce_walk] using hle

theorem sample_mass (H p k : ℕ) [NeZero H] [NeZero p] (A : Finset (SL p)) (g : SL p) {r : ℝ}
    (hmass : r≤∑ z∈({g}*A:Finset _),doubles (empirical (shortWalk H p)) k z) :
    ∃ b : SL p, r*((H:ℝ)*H)≤
      ((univ.filter (fun i : ZMod H×ZMod H => b*doubleTranslation H p i∈A)).card:ℝ) := by
  let v (z : SL p) : ℝ := if z∈({g}*A:Finset _) then 1 else 0
  obtain ⟨b,hb⟩ := translation_test H p k v
  have hm (z : SL p) : b*z∈({g}*A:Finset _) ↔ (g⁻¹*b)*z∈A := by
    constructor
    · intro hz
      obtain ⟨w,hw,a,ha,he⟩ := mem_mul.mp hz
      obtain rfl := mem_singleton.mp hw
      rwa [mul_assoc,←he,inv_mul_cancel_left]
    · intro hz
      exact mem_mul.mpr ⟨g,mem_singleton_self _,(g⁻¹*b)*z,hz,by group⟩
  have hleft : (∑ z,doubles (empirical (shortWalk H p)) k z*v z)=
      ∑ z∈({g}*A:Finset _),doubles (empirical (shortWalk H p)) k z := by
    simp only [v,mul_ite,mul_one,mul_zero,←sum_filter]; congr 1; ext; simp
  rw [hleft] at hb
  have hH : (0:ℝ)<H := Nat.cast_pos.mpr (NeZero.pos H)
  refine ⟨g⁻¹*b,(le_div_iff₀ (mul_pos hH hH)).mp ((hmass.trans hb).trans_eq ?_)⟩
  congr 1
  simp only [v,hm,Finset.sum_boole]

end
end Dedekind.PrimeWalk
