import Dedekind.SiftedEuler

/-! # A fixed fraction of the reciprocal totient mass has divisor at most log² q -/
open Finset
namespace Dedekind.Sifted
noncomputable section

private theorem split_powerset (P : Finset ℕ) {p : ℕ} (hp : p∉P) (f : Finset ℕ → ℝ) :
    (∑ S∈(insert p P).powerset,f S)=(∑ S∈P.powerset,f S)+(∑ S∈P.powerset,f (insert p S)) := by
  have hd : Disjoint P.powerset (P.powerset.image (insert p)) := by
    apply disjoint_left.mpr
    intro S hS hm
    obtain ⟨T,_,rfl⟩ := mem_image.mp hm
    exact hp (mem_powerset.mp hS (mem_insert_self ..))
  rw [powerset_insert,sum_union hd,sum_image]
  intro s hs t ht he
  have hps : p∉s := fun hh => hp (mem_powerset.mp hs hh)
  have hpt : p∉t := fun hh => hp (mem_powerset.mp ht hh)
  simpa [hps,hpt] using congrArg (fun a : Finset ℕ => a.erase p) he

theorem log_moment (P : Finset ℕ) (hP : ∀ p∈P,Nat.Prime p) :
    (∑ S∈P.powerset,gain S*Real.log (number S))=full P*∑ p∈P,Real.log p/p := by
  induction P using Finset.induction_on with
  | empty => simp [number,gain,full]
  | @insert p P hp ih =>
    have hsmall : ∀ b∈P, Nat.Prime b := fun b hb => hP b (mem_insert_of_mem hb)
    have hprime := hP p (mem_insert_self ..)
    have hpos : 0<(p:ℝ) := Nat.cast_pos.mpr hprime.pos
    have hlt : (1:ℝ)<p := by exact_mod_cast hprime.one_lt
    have he : (1+atom p)/p=atom p := by
      unfold atom
      field_simp [hpos.ne',(sub_pos.mpr hlt).ne']
      ring
    let m := ∑ S∈P.powerset,gain S*Real.log (number S)
    have hnew : (∑ S∈P.powerset,gain (insert p S)*Real.log (number (insert p S)))=
        atom p*((Real.log p)*full P+m) := by
      simp only [full,mul_sum,m,mul_add,←sum_add_distrib]
      apply sum_congr rfl
      intro S hS
      have hs0 : p∉S := fun h => hp (mem_powerset.mp hS h)
      have hs1 := num_pos (fun a ha => hsmall a (mem_powerset.mp hS ha))
      rw [show gain (insert p S)=atom p*gain S by simp [gain,hs0],
        show number (insert p S)=p*number S by simp [number,hs0],Nat.cast_mul,
        Real.log_mul hpos.ne' (Nat.cast_ne_zero.mpr hs1.ne')]
      ring
    rw [split_powerset P hp,hnew,ih hsmall,full_prod (insert p P),prod_insert hp,
      ←full_prod,sum_insert hp]
    change _+atom p*(Real.log p*full P+m)=_
    have hm : m=full P*∑ a∈P,Real.log a/a := ih hsmall
    rw [hm]
    linear_combination -(Real.log p*full P)*he

/-- Explicit truncation. All estimates depend only on `X`, uniformly in
the factorization and the number of prime divisors of `q`. -/
theorem denominator_lower {q X : ℕ} (hq : 0<q) (hX : 0<X) (hlog : Real.log q≤X)
    (hlarge : 2≤Real.log X) : (q:ℝ)/q.totient ≤ 4*denom q.primeFactors (X^2) := by
  let P := q.primeFactors
  let D := X^2
  let tail := P.powerset.filter (fun S => ¬number S≤D)
  let M := full P
  have hP : ∀ p∈P, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hgn {S : Finset ℕ} (hS : S∈P.powerset) : 0≤gain S := gain_nonneg
    (fun p hp => hP p (mem_powerset.mp hS hp))
  have hM : 0≤M := sum_nonneg (fun _ hs => hgn hs)
  have hmass : denom P D+(∑ S∈tail,gain S)=M := sum_filter_add_sum_filter_not ..
  have hbound : (∑ p∈P,Real.log p/p)≤Real.log X+1 :=
    (prime_log_mean q X hq hX).trans (add_le_add_left ((div_le_one (Nat.cast_pos.mpr hX)).mpr hlog) _)
  have hl : (∑ S∈tail,gain S)*(2*Real.log X) ≤ (∑ S∈P.powerset,gain S*Real.log (number S)) := by
    rw [sum_mul]
    apply (sum_le_sum (g:=fun S => gain S*Real.log (number S)) _).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun S hS _ => mul_nonneg (hgn hS) (Real.log_natCast_nonneg _)))
    intro S hs
    obtain ⟨hS,hnum⟩ := mem_filter.mp hs
    apply mul_le_mul_of_nonneg_left _ (hgn hS)
    have hh := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hX 2)) (Nat.cast_le.mpr (le_of_not_ge hnum))
    simpa [D,Real.log_pow] using hh
  rw [log_moment P hP] at hl
  have upper := hl.trans (mul_le_mul_of_nonneg_left hbound hM)
  rw [←full_totient hq]
  change M≤4*denom P D
  have hsplit : (∑ S∈tail,gain S)=M-denom P D := by linarith
  rw [hsplit] at upper
  change (M-denom P D)*(2*Real.log X)≤M*(Real.log X+1) at upper
  by_contra! hn
  have hf := mul_pos (sub_pos.mpr hn) (by linarith : 0<Real.log X)
  nlinarith only [upper,hf,mul_nonneg hM (sub_nonneg.mpr hlarge)]

end
end Dedekind.Sifted
