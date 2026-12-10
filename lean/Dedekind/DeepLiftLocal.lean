import Dedekind.SevenLayer

/-! # Commutator corrections in all prime-power quotients -/

namespace Dedekind.DeepLift
open Dedekind.SevenLayer

noncomputable section

abbrev SL (k : Type*) [CommRing k] := Matrix.SpecialLinearGroup (Fin 2) k
abbrev Local (p l : ℕ) := SL (ZMod (p^l))
abbrev asUnit {k : Type*} [CommRing k] : SL k →* (Mat₂ k)ˣ := Matrix.SpecialLinearGroup.toGL

def word {G : Type*} [Group G] (g t : G) : G := g*t*g⁻¹*t⁻¹

def depth {k : Type*} [CommRing k] (p : k) (h : ℕ) (g : SL k) : Prop :=
  ∃ A : Mat₂ k, g.val = 1+p^h • A

def agrees {k : Type*} [CommRing k] (p : k) (m : ℕ) (u v : SL k) : Prop :=
  ∃ A : Mat₂ k, v.val = u.val+p^m • A

theorem pow_zero (p l j : ℕ) (hl : l ≤ j) : (p : ZMod (p^l))^j = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hw : (p : ZMod (p^l))^l = 0 := by simpa only [Nat.cast_pow] using ZMod.natCast_self (p^l)
  rw [pow_add,hw,zero_mul]

theorem commutator_of_lifts (p a b l : ℕ) (hab : a ≤ b) (hl : l ≤ a+b+a)
    {R : Type*} [Ring R] [Algebra (ZMod (p^l)) R] (g t : Rˣ) (A B : R)
    (hg : liftsAt (p : ZMod (p^l)) a a g A) (ht : liftsAt (p : ZMod (p^l)) b a t B) :
    (word g t).val = 1+(p : ZMod (p^l))^(a+b) • bracket A B := by
  let q : ZMod (p^l) := p
  have hd : (q^a*q^b)*q^a=0 := by rw [← pow_add, ← pow_add]; exact pow_zero _ _ _ hl
  have he : (q^a*q^b)*q^b=0 := by rw [← pow_add, ← pow_add]; exact pow_zero _ _ _ (by omega)
  obtain ⟨X,hX⟩ := hg
  obtain ⟨Y,hY⟩ := ht
  change (g*t*g⁻¹*t⁻¹).val = _
  rw [unit_commutator_leading (q^a) (q^b) g t _ _ hX hY hd he,
    scaled_bracket_of_lifts _ _ A B X Y hd, ← pow_add]

/-- Twice a traceless matrix is always a sum of two brackets, even in a
ring where two is a zero divisor. The four inputs are all traceless. -/
theorem twice_two_brackets {k : Type*} [CommRing k] (M : Mat₂ k) (ht : M.trace=0) :
    ∃ A B C D : Mat₂ k, A.trace=0 ∧ B.trace=0 ∧ C.trace=0 ∧ D.trace=0 ∧
      (2:k) • M = bracket A B+bracket C D := by
  have hd : M 1 1 = -(M 0 0) := by rw [Matrix.trace_fin_two] at ht; linear_combination ht
  refine ⟨!![1,0;0,-1], !![0,M 0 1; -(M 1 0),0], !![0,1;0,0], !![0,0;2*M 0 0,0],
    by simp [Matrix.trace_fin_two_of], by simp [Matrix.trace_fin_two_of],
    by simp [Matrix.trace_fin_two_of], by simp [Matrix.trace_fin_two_of], ?_⟩
  rw [← explicit_two_brackets]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd]

/-- The factor two in both off-diagonal entries explains the lost digit. -/
theorem bracket_off_diagonal {k : Type*} [CommRing k] (A B : Mat₂ k)
    (hA : A.trace=0) (hB : B.trace=0) :
    bracket A B 0 1=2*(A 0 0*B 0 1-B 0 0*A 0 1) ∧
      bracket A B 1 0=2*(B 0 0*A 1 0-A 0 0*B 1 0) := by
  have ha : A 1 1 = -A 0 0 := by rw [Matrix.trace_fin_two] at hA; linear_combination hA
  have hb : B 1 1 = -B 0 0 := by rw [Matrix.trace_fin_two] at hB; linear_combination hB
  constructor <;> simp [bracket,Matrix.mul_apply,Fin.sum_univ_two,ha,hb] <;> ring

/-- An arbitrary finite sum of traceless brackets over the residue field
at two has zero upper-right entry. An unscaled raising coefficient therefore
cannot be obtained even by increasing the number of commutators. -/
theorem mod_two_obstruction (w : List (Mat₂ (ZMod 2) × Mat₂ (ZMod 2)))
    (hw : ∀z∈w,z.1.trace=0 ∧ z.2.trace=0) :
    ((w.map (fun (z : Mat₂ (ZMod 2) × Mat₂ (ZMod 2)) => bracket z.1 z.2)).sum) 0 1=0 := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    have hz := hw z List.mem_cons_self
    have hb := (bracket_off_diagonal z.1 z.2 hz.1 hz.2).1
    have ht := ih (fun t h => hw t (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,Matrix.add_apply,hb,show (2 : ZMod 2)=0 by decide,zero_mul,ht,add_zero]

private theorem scaled_two_brackets (p l e : ℕ) (hp : p.Prime) (he : p=2 → 0<e)
    (M : Mat₂ (ZMod (p^l))) (ht : M.trace=0) :
    ∃ A B C D : Mat₂ (ZMod (p^l)), A.trace=0 ∧ B.trace=0 ∧ C.trace=0 ∧ D.trace=0 ∧
      (p : ZMod (p^l))^e • M = bracket A B+bracket C D := by
  by_cases h : p=2
  · subst p
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (he rfl).ne'
    have hM : ((2 : ZMod (2^l))^x • M).trace=0 := by simp [Matrix.trace_smul, ht]
    simpa only [smul_smul, pow_succ', Nat.cast_ofNat] using twice_two_brackets _ hM
  · have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h)
    let u := ZMod.unitOfCoprime 2 (hc.pow_right l)
    exact traceless_two_brackets _ (by simp [Matrix.trace_smul, ht]) (u⁻¹).val u.mul_inv

/-- A prescribed trace-zero input has an actual special-linear lift, and
every representative agreeing with it to depth `m` has the required leading
coefficient. The representative can be chosen by a global product set. -/
private theorem input_target {k : Type*} [CommRing k] (p : k) (h m r s : ℕ)
    (hhr : h ≤ r) (hsr : s ≤ r) (hrm : r+s ≤ m) (A : Mat₂ k) (hA : A.trace=0) :
    ∃ u : SL k, depth p h u ∧ ∀ v : SL k, agrees p m u v → liftsAt p r s (asUnit v) A := by
  obtain ⟨g,hd,X,hg⟩ := lift_traceless_first_order (p^r) A hA
  have pow_step (i j : ℕ) (hij : i ≤ j) : p^i*p^(j-i)=p^j := by rw [← pow_add, Nat.add_sub_of_le hij]
  refine ⟨⟨g.val,hd⟩, ⟨p^(r-h) • (A+p^r • X), by rw [smul_smul,pow_step _ _ hhr]; exact hg⟩, ?_⟩
  rintro v ⟨D,hD⟩
  refine ⟨p^(r-s) • X+p^(m-(r+s)) • D, ?_⟩
  change v.val = _
  change v.val = g.val+_ at hD
  have hp' : p^r*(p^s*p^(m-(r+s)))=p^m := by rw [←mul_assoc,←pow_add,pow_step _ _ hrm]
  rw [hD,hg]
  simp only [smul_add,smul_smul,pow_step _ _ hsr,hp']
  abel

/-- For an active prime the correction at depth `m=a+b+e` comes from a
single fixed pattern of two commutators. Odd primes permit `e=0`; at two
one extra input digit (`e=1`) suffices. -/
theorem active_correction (p h a b e l : ℕ) (hp : p.Prime) (he : p=2 → 0<e)
    (hha : h≤a) (hab : a≤b) (hl : l≤a+b+a) (r : Local p l)
    (hr : depth (p : ZMod (p^l)) (a+b+e) r) :
    ∃ A B C D : Local p l,
      depth (p : ZMod (p^l)) h A ∧ depth (p : ZMod (p^l)) h B ∧
      depth (p : ZMod (p^l)) h C ∧ depth (p : ZMod (p^l)) h D ∧
      ∀ g t u v : Local p l, agrees (p : ZMod (p^l)) (a+b+e) A g →
        agrees (p : ZMod (p^l)) (a+b+e) B t → agrees (p : ZMod (p^l)) (a+b+e) C u →
        agrees (p : ZMod (p^l)) (a+b+e) D v → word g t*word u v = r := by
  let q : ZMod (p^l) := p
  let m := a+b+e
  have hz (j : ℕ) (hj : l≤j) : q^j=0 := pow_zero p l j hj
  have hs : q^m*q^m=0 := by rw [←pow_add]; apply hz; dsimp [m]; omega
  obtain ⟨M,hM⟩ := hr
  have hdet : (1+q^m • M).det=1 := hM ▸ r.property
  obtain ⟨Z,hZ,hscale⟩ := traceless_layer_representative _ _ hs hdet
  obtain ⟨A,B,C,D,hA,hB,hC,hD,hsum⟩ := scaled_two_brackets p l e hp he Z hZ
  obtain ⟨A',ha',ha⟩ := input_target q h m a a hha le_rfl (by dsimp [m]; omega) A hA
  obtain ⟨B',hb',hb⟩ := input_target q h m b a (hha.trans hab) hab (by dsimp [m]; omega) B hB
  obtain ⟨C',hc',hc⟩ := input_target q h m a a hha le_rfl (by dsimp [m]; omega) C hC
  obtain ⟨D',hd',hd⟩ := input_target q h m b a (hha.trans hab) hab (by dsimp [m]; omega) D hD
  refine ⟨A',B',C',D',ha',hb',hc',hd',?_⟩
  intro g t u v hg ht hu hv
  have redG (g t : Local p l) : asUnit (word g t) = word (asUnit g) (asUnit t) := by simp [word]
  have h1 := commutator_of_lifts p a b l hab hl _ _ _ _ (ha g hg) (hb t ht)
  have h2 := commutator_of_lifts p a b l hab hl _ _ _ _ (hc u hu) (hd v hv)
  rw [←redG] at h1 h2
  apply Subtype.ext
  change (word g t).val*(word u v).val = r.val
  change (word g t).val=1+q^(a+b) • bracket A B at h1
  change (word u v).val=1+q^(a+b) • bracket C D at h2
  have hs' : q^(a+b)*q^(a+b)=0 := by rw [←pow_add]; exact hz _ (by omega)
  rw [h1,h2,mul_same_layer _ _ _ hs',←hsum,smul_smul,←pow_add,hscale,hM]

end
end Dedekind.DeepLift
