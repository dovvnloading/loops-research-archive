import PolynomialClockDelay

/-!
# Denominator debt: the rational extension

A monic reduced rational denominator is itself an actual polynomial
clock, with target parameter zero. The zero-target case has a shorter
odd-degree obstruction than the general polynomial case. This gives
an exact dyadic divisibility constraint on all finite-pole degrees
and extends the sharp degree budget theorem to rational clocks when
the source parameter is nonzero.
-/

namespace PolynomialClockDelay

open Polynomial
noncomputable section
set_option maxHeartbeats 4000000

/-- Two odd-degree transitions already distinguish zero from nonzero.
In the zero-target case, the two square factorizations have contradictory
root multiplicity parities at the critical value. -/
theorem odd_two_zero_target {c : ℂ} {A B D : P}
    (hab : Edge c 0 A B) (hbd : Edge c 0 B D)
    (hp : 0 < A.natDegree) (ho : Odd A.natDegree) : c=0 := by
  have hdeg := edge_degree hab
  have hB : 0 < B.natDegree := by omega
  have hAo := edge_odd (by intro hz; simp [hz] at hp) ho hab
  have hBo := edge_odd (by intro hz; simp [hz] at hB)
    (by rwa [← hdeg]) hbd
  obtain ⟨u,v,hu,hv⟩ := odd_target_pair hab hAo hBo
  exact shape_zero_target hB ⟨hu,hv⟩

theorem odd_two_zero_source {d : ℂ} {A B D : P}
    (hab : Edge 0 d A B) (hbd : Edge 0 d B D)
    (hp : 0 < A.natDegree) (ho : Odd A.natDegree) : d=0 := by
  have hdeg := edge_degree hab
  have hB : 0 < B.natDegree := by omega
  have hAo := edge_odd (by intro hz; simp [hz] at hp) ho hab
  have hBo := edge_odd (by intro hz; simp [hz] at hB)
    (by rwa [← hdeg]) hbd
  have e := edge_eval hab 0
  rw [odd_zero hAo] at e
  simp [odd_zero hBo] at e
  exact e.symm

/-- The zero-parameter boundary improves the general degree law by
an entire binary factor. -/
theorem zero_pair_degree_dvd (c d : ℂ) (hcd : c ≠ d)
    (hz : c=0 ∨ d=0) (k : ℕ) (p : ℕ → P)
    (h : Chain c d (k+1) p) (hp : 0 < (p 0).natDegree) :
    2^k ∣ (p 0).natDegree := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have he : Even (p 0).natDegree := by
      rcases Nat.even_or_odd (p 0).natDegree with he | ho
      · exact he
      · exfalso
        rcases hz with hz | hz
        · subst c
          exact hcd (odd_two_zero_source (h 0 (by omega)) (h 1 (by omega)) hp ho).symm
        · subst d
          exact hcd (odd_two_zero_target (h 0 (by omega)) (h 1 (by omega)) hp ho)
    obtain ⟨a,ha,hap,hd⟩ := chain_peel (n:=k+1)
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h) hp he
    obtain ⟨j,hj⟩ := ih a ha hap
    refine ⟨j,?_⟩
    rw [hd,hj,pow_succ]
    ring

theorem one_edge_polynomial_alias (c d : ℂ) :
    ∃ p : ℕ → P, Chain c d 1 p ∧ (p 0).natDegree=1 := by
  let p : ℕ → P := fun i => if i=0 then X else X+C (d-c)
  refine ⟨p,?_,by simp [p]⟩
  intro i hi
  have hi0 : i=0 := by omega
  subst i
  change (p 1).comp (F c)=(p 0)^2+C d
  simp [p,F,add_comp,map_sub]

theorem sharp_zero_pair (c d : ℂ) (k : ℕ) :
    ∃ p : ℕ → P, Chain c d (k+1) p ∧ (p 0).natDegree=2^k := by
  induction k with
  | zero => simpa using one_edge_polynomial_alias c d
  | succ k ih =>
    obtain ⟨p,hp,hdeg⟩ := ih
    refine ⟨liftChain c d p,?_,?_⟩
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using liftChain_edge hp
    · rw [liftChain_degree,hdeg,pow_succ]
      ring

structure RationalFrame where
  num : P
  den : P
  monic_den : den.Monic
  reduced : IsCoprime num den

def ratDegree (M : RationalFrame) : ℕ := max M.num.natDegree M.den.natDegree

def RatEdge (c d : ℂ) (M N : RationalFrame) : Prop :=
  (N.num.comp (F c))*M.den^2 =
    (M.num^2+C d*M.den^2)*(N.den.comp (F c))

def RatChain (c d : ℂ) (n : ℕ) (p : ℕ → RationalFrame) : Prop :=
  ∀ i < n, RatEdge c d (p i) (p (i+1))

theorem comp_coprime (c : ℂ) {p q : P} (h : IsCoprime p q) :
    IsCoprime (p.comp (F c)) (q.comp (F c)) := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a.comp (F c),b.comp (F c),?_⟩
  have e := congrArg (fun r : P => r.comp (F c)) hab
  simpa [add_comp,mul_comp] using e

theorem comp_F_ne_zero (c : ℂ) {p : P} (hp : p ≠ 0) :
    p.comp (F c) ≠ 0 := by
  intro h
  apply hp
  apply comp_F_injective c
  simpa using h

theorem rat_edge_den_dvd {c d : ℂ} {M N : RationalFrame}
    (h : RatEdge c d M N) :
    (N.den.comp (F c) ∣ M.den^2) ∧ (M.den^2 ∣ N.den.comp (F c)) := by
  have hc := (comp_coprime c N.reduced).symm
  have hd : IsCoprime (M.num^2+C d*M.den^2) (M.den^2) :=
    (M.reduced.pow (m:=2) (n:=2)).add_mul_right_left (C d)
  constructor
  · apply hc.dvd_of_dvd_mul_left
    exact ⟨M.num^2+C d*M.den^2, by rw [h,mul_comm]⟩
  · apply hd.symm.dvd_of_dvd_mul_left
    exact ⟨N.num.comp (F c), by rw [← h,mul_comm]⟩

theorem dvd_natDegree_le {p q : P} (hq : q ≠ 0) (h : p ∣ q) :
    p.natDegree ≤ q.natDegree := by
  obtain ⟨a,ha⟩ := h
  have hp : p ≠ 0 := by intro hz; apply hq; simp [ha,hz]
  have ha0 : a ≠ 0 := by intro hz; apply hq; simp [ha,hz]
  rw [ha,natDegree_mul hp ha0]
  omega

/-- Reduced monic denominators obey an exact quadratic clock with
target zero. No cancellation or pole-label assumption is consumed. -/
theorem rat_edge_den_exact {c d : ℂ} {M N : RationalFrame}
    (h : RatEdge c d M N) : Edge c 0 M.den N.den := by
  obtain ⟨h1,h2⟩ := rat_edge_den_dvd h
  have hle := dvd_natDegree_le (comp_F_ne_zero c N.monic_den.ne_zero) h2
  have hf : (F c).Monic := by
    unfold F
    exact monic_X_pow_add_C (by decide : (2:ℕ) ≠ 0)
  have hm := M.monic_den.pow 2
  have hn := N.monic_den.comp hf
  have he := eq_of_monic_of_dvd_of_natDegree_le hm hn h2
    (dvd_natDegree_le (pow_ne_zero 2 M.monic_den.ne_zero) h1)
  simpa [Edge] using he

theorem rat_den_chain {c d : ℂ} {n : ℕ} {p : ℕ → RationalFrame}
    (h : RatChain c d n p) :
    Chain c 0 n (fun i => (p i).den) :=
  fun i hi => rat_edge_den_exact (h i hi)

/-- A nonzero source parameter forces the number of finite poles,
counted with multiplicity, to be divisible by the full denominator
debt 2^(L-1). Constant denominators satisfy this automatically. -/
theorem denominator_debt (c d : ℂ) (hc : c ≠ 0) (k : ℕ)
    (p : ℕ → RationalFrame) (h : RatChain c d (k+1) p) :
    2^k ∣ (p 0).den.natDegree := by
  by_cases hn : (p 0).den.natDegree=0
  · simp [hn]
  · exact zero_pair_degree_dvd c 0 hc (Or.inr rfl) k _
      (rat_den_chain h) (Nat.pos_of_ne_zero hn)

theorem cheap_rational_is_polynomial (c d : ℂ) (hc : c ≠ 0) (k : ℕ)
    (p : ℕ → RationalFrame) (h : RatChain c d (k+1) p)
    (hcap : (p 0).den.natDegree < 2^k) :
    ∀ i ≤ k+1, (p i).den = 1 := by
  have hdiv := denominator_debt c d hc k p h
  have hz : (p 0).den.natDegree=0 := by
    by_contra hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    omega
  intro i hi
  apply eq_one_of_monic_natDegree_zero (p i).monic_den
  exact (chain_degree (rat_den_chain h) i hi).trans hz

/-- The polynomial sharp size threshold extends to arbitrary rational
charts for nonzero source parameter. -/
theorem rational_budget_rigid (c d : ℂ) (hc : c ≠ 0) (k B : ℕ)
    (p : ℕ → RationalFrame) (h : RatChain c d (k+2) p)
    (hp : 0 < ratDegree (p 0)) (hB : ratDegree (p 0) ≤ B)
    (hbudget : B < 2^k) : c=d := by
  have hden : (p 0).den.natDegree < 2^(k+1) := by
    have hle : (p 0).den.natDegree ≤ B := (max_le_iff.mp hB).2
    rw [pow_succ]
    omega
  have hs := cheap_rational_is_polynomial c d hc (k+1) p
    (by simpa [Nat.add_assoc] using h) hden
  let q : ℕ → P := fun i => (p i).num
  have hq : Chain c d (k+2) q := by
    intro i hi
    have he := h i hi
    simpa [RatEdge,Edge,q,hs i (by omega),hs (i+1) (by omega)] using he
  have hpos : 0 < (q 0).natDegree := by
    simpa [ratDegree,q,hs 0 (by omega)] using hp
  exact degree_budget_rigid c d k B q hq hpos (max_le_iff.mp hB).1 hbudget

/-- The genuine polynomial construction provides sharp rational
aliases as well, with denominator one at every clock. -/
def rationalOfPoly (p : P) : RationalFrame :=
  ⟨p,1,monic_one, isCoprime_one_right⟩

theorem rationalOfPoly_degree (p : P) : ratDegree (rationalOfPoly p)=p.natDegree := by
  simp [ratDegree,rationalOfPoly]

theorem rationalOfPoly_chain {c d : ℂ} {k : ℕ} {p : ℕ → P} (h : Chain c d k p) :
    RatChain c d k (fun i => rationalOfPoly (p i)) := by
  intro i hi
  simpa [RatEdge,Edge,rationalOfPoly] using h i hi

theorem sharp_rational_delay (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) (k : ℕ) :
    ∃ p : ℕ → RationalFrame, RatChain c d (k+2) p ∧ ratDegree (p 0)=2^k := by
  obtain ⟨p,hp,hdeg⟩ := sharp_delay c d hc hd k
  exact ⟨fun i => rationalOfPoly (p i),rationalOfPoly_chain hp,
    (rationalOfPoly_degree (p 0)).trans hdeg⟩

/-- An ordinary rational equation holds at any finite input by cross
multiplication, including poles. The degree bound on the residual
is 4B, so 4B+1 distinct finite probes certify an entire edge. -/
theorem rational_edge_of_probes (c d : ℂ) (M N : RationalFrame) (B : ℕ)
    (hm : ratDegree M ≤ B) (hn : ratDegree N ≤ B)
    (z : Fin (4*B+1) → ℂ) (hi : Function.Injective z)
    (he : ∀ i, (N.num.eval ((z i)^2+c))*(M.den.eval (z i))^2 =
      ((M.num.eval (z i))^2+d*(M.den.eval (z i))^2)*(N.den.eval ((z i)^2+c))) :
    RatEdge c d M N := by
  have hm1 := (max_le_iff.mp hm).1
  have hm2 := (max_le_iff.mp hm).2
  have hn1 := (max_le_iff.mp hn).1
  have hn2 := (max_le_iff.mp hn).2
  have h1 : ((N.num.comp (F c))*M.den^2).natDegree ≤ 4*B := by
    calc
      _ ≤ (N.num.comp (F c)).natDegree+(M.den^2).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_comp,F_degree,natDegree_pow]; omega
  have hconst : (C d*M.den^2).natDegree ≤ 2*B := by
    calc
      _ ≤ (C d:P).natDegree+(M.den^2).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_C,natDegree_pow]; omega
  have hadd : (M.num^2+C d*M.den^2).natDegree ≤ 2*B := by
    apply le_trans (natDegree_add_le _ _)
    rw [max_le_iff,natDegree_pow]
    exact ⟨by omega,hconst⟩
  have h2 : ((M.num^2+C d*M.den^2)*(N.den.comp (F c))).natDegree ≤ 4*B := by
    calc
      _ ≤ (M.num^2+C d*M.den^2).natDegree+(N.den.comp (F c)).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_comp,F_degree]; omega
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hi
  · intro i
    simpa [F,eval_comp] using he i
  · rw [Fintype.card_fin]
    omega

theorem rational_probe_budget (c d : ℂ) (hc : c ≠ 0) (k B : ℕ)
    (p : ℕ → RationalFrame) (hp : 0 < ratDegree (p 0))
    (hb : ∀ i ≤ k+2, ratDegree (p i) ≤ B) (hbudget : B < 2^k)
    (z : ℕ → Fin (4*B+1) → ℂ)
    (hi : ∀ j < k+2, Function.Injective (z j))
    (he : ∀ j < k+2, ∀ i,
      ((p (j+1)).num.eval ((z j i)^2+c))*((p j).den.eval (z j i))^2 =
      (((p j).num.eval (z j i))^2+d*((p j).den.eval (z j i))^2)*
      ((p (j+1)).den.eval ((z j i)^2+c))) : c=d := by
  apply rational_budget_rigid c d hc k B p _ hp (hb 0 (by omega)) hbudget
  intro j hj
  exact rational_edge_of_probes c d (p j) (p (j+1)) B
    (hb j (by omega)) (hb (j+1) (by omega))
    (z j) (hi j hj) (he j hj)

end
end PolynomialClockDelay
