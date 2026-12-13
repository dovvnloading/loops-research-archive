import ClockExteriorApproximation
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The exact precritical pole cascade of the exterior approximants

Local polynomial identities certify poles after arbitrary cancellation.
At a noncritical predecessor, the inherited pole beats the squared
local pole by one order. At zero, the squared local pole dominates
because c is nonzero. This identifies every finite pole order, not
merely a raw denominator or a possible singularity.
-/

namespace ClockExteriorApproximation

open Polynomial
noncomputable section
set_option maxHeartbeats 4000000

abbrev Pair := Poly × Poly

def coord (a : ℂ) : Poly := X-C a

/-- A local quotient with an exact order m of pole if m is positive.
For m=0 the numerator is allowed to vanish. -/
def LocalRep (p : Pair) (a : ℂ) (m : ℕ) : Prop :=
  ∃ u v : Poly, v.eval a ≠ 0 ∧ (0 < m → u.eval a ≠ 0) ∧
    p.1*v*(coord a)^m=p.2*u

def compPair (c : ℂ) (p : Pair) : Pair :=
  (p.1.comp (sourcePoly c),p.2.comp (sourcePoly c))

def sumPair (c d : ℂ) (p q : Pair) : Pair :=
  (C (c-d)*q.2*p.2^2+q.1*p.2^2-p.1^2*q.2,q.2*p.2^2)

def dividePair (p : Pair) : Pair := (p.1,C 2*X*p.2)

theorem coord_eval (a : ℂ) : (coord a).eval a=0 := by simp [coord]

theorem coord_comp (c a : ℂ) :
    (coord (a^2+c)).comp (sourcePoly c)=coord a*(X+C a) := by
  simp [coord,sourcePoly,map_add,map_pow]
  ring

theorem local_comp_regular_point (c a : ℂ) (ha : a ≠ 0)
    (p : Pair) (m : ℕ) (h : LocalRep p (a^2+c) m) :
    LocalRep (compPair c p) a m := by
  obtain ⟨u,v,hv,hu,he⟩ := h
  refine ⟨u.comp (sourcePoly c),(v.comp (sourcePoly c))*(X+C a)^m,?_,?_,?_⟩
  · have haa : a+a ≠ 0 := by
      intro e
      apply ha
      linear_combination (1/2:ℂ)*e
    simp only [eval_mul,eval_pow,eval_comp,eval_add,eval_X,eval_C,sourcePoly]
    exact mul_ne_zero hv (pow_ne_zero m haa)
  · intro hm
    simpa [eval_comp,sourcePoly] using hu hm
  · have e := congrArg (fun p : Poly => p.comp (sourcePoly c)) he
    change (p.1*v*(coord (a^2+c))^m).comp (sourcePoly c)=
      (p.2*u).comp (sourcePoly c) at e
    rw [mul_comp,mul_comp,pow_comp,coord_comp,mul_pow,mul_comp] at e
    simp only [compPair,Prod.fst,Prod.snd]
    linear_combination e

theorem local_comp_critical (c : ℂ) (p : Pair) (m : ℕ)
    (h : LocalRep p c m) : LocalRep (compPair c p) 0 (2*m) := by
  obtain ⟨u,v,hv,hu,he⟩ := h
  refine ⟨u.comp (sourcePoly c),v.comp (sourcePoly c),?_,?_,?_⟩
  · simpa [eval_comp,sourcePoly] using hv
  · intro hm
    have hm' : 0 < m := by omega
    simpa [eval_comp,sourcePoly] using hu hm'
  · have e := congrArg (fun p : Poly => p.comp (sourcePoly c)) he
    have hcoord : (coord c).comp (sourcePoly c)=(coord 0)^2 := by
      simp [coord,sourcePoly]
    rw [mul_comp,mul_comp,pow_comp,hcoord,←pow_mul,mul_comp] at e
    exact e

/-- A common denominator calculation with the requested maximal exponent.
No coprimality or noncancellation assumption is used here. -/
def localNumerator (c d a : ℂ) (u v s t : Poly) (m l M : ℕ) : Poly :=
  C (c-d)*t*v^2*(coord a)^M +
    s*v^2*(coord a)^(M-l)-u^2*t*(coord a)^(M-2*m)

theorem combine_identity (c d a : ℂ) (p q : Pair) (m l M : ℕ)
    (u v s t : Poly)
    (hp : p.1*v*(coord a)^m=p.2*u)
    (hq : q.1*t*(coord a)^l=q.2*s)
    (hm : 2*m ≤ M) (hl : l ≤ M) :
    (sumPair c d p q).1*(t*v^2)*(coord a)^M=
      (sumPair c d p q).2*localNumerator c d a u v s t m l M := by
  have hp2 : p.1^2*v^2*(coord a)^(2*m)=p.2^2*u^2 := by
    calc
      _ = (p.1*v*(coord a)^m)^2 := by rw [Nat.mul_comm 2 m,pow_mul]; ring
      _ = _ := by rw [hp]; ring
  have hpM : p.1^2*v^2*(coord a)^M=p.2^2*u^2*(coord a)^(M-2*m) := by
    calc
      _ = (p.1^2*v^2*(coord a)^(2*m))*(coord a)^(M-2*m) := by
        rw [mul_assoc (p.1^2*v^2),←pow_add,Nat.add_sub_of_le hm]
      _ = _ := by rw [hp2]
  have hqM : q.1*t*(coord a)^M=q.2*s*(coord a)^(M-l) := by
    calc
      _ = (q.1*t*(coord a)^l)*(coord a)^(M-l) := by
        rw [mul_assoc (q.1*t),←pow_add,Nat.add_sub_of_le hl]
      _ = _ := by rw [hq]
  simp only [sumPair,Prod.fst,Prod.snd,localNumerator]
  calc
    _ = C (c-d)*q.2*p.2^2*t*v^2*(coord a)^M+
        (q.1*t*(coord a)^M)*p.2^2*v^2-
        (p.1^2*v^2*(coord a)^M)*q.2*t := by ring
    _ = _ := by rw [hqM,hpM]; ring

theorem combine_regular (c d a : ℂ) (p q : Pair)
    (hp : LocalRep p a 0) (hq : LocalRep q a 0) :
    LocalRep (sumPair c d p q) a 0 := by
  obtain ⟨u,v,hv,hu,he⟩ := hp
  obtain ⟨s,t,ht,hs,hf⟩ := hq
  refine ⟨localNumerator c d a u v s t 0 0 0,t*v^2,?_,?_,?_⟩
  · simp only [eval_mul,eval_pow]
    exact mul_ne_zero ht (pow_ne_zero 2 hv)
  · omega
  · exact combine_identity c d a p q 0 0 0 u v s t he hf (by omega) (by omega)

theorem combine_inherited_pole (c d a : ℂ) (p q : Pair) (m l : ℕ)
    (hp : LocalRep p a m) (hq : LocalRep q a l) (hdom : 2*m < l) :
    LocalRep (sumPair c d p q) a l := by
  obtain ⟨u,v,hv,hu,he⟩ := hp
  obtain ⟨s,t,ht,hs,hf⟩ := hq
  refine ⟨localNumerator c d a u v s t m l l,t*v^2,?_,?_,?_⟩
  · simp only [eval_mul,eval_pow]
    exact mul_ne_zero ht (pow_ne_zero 2 hv)
  · intro hl
    have hdiff : l-2*m ≠ 0 := by omega
    have hl0 : l ≠ 0 := by omega
    have e : (localNumerator c d a u v s t m l l).eval a=s.eval a*(v.eval a)^2 := by
      simp [localNumerator,coord_eval,zero_pow hl0,zero_pow hdiff]
    rw [e]
    exact mul_ne_zero (hs hl) (pow_ne_zero 2 hv)
  · exact combine_identity c d a p q m l l u v s t he hf hdom.le le_rfl

theorem combine_squared_pole (c d a : ℂ) (p q : Pair) (m l : ℕ)
    (hp : LocalRep p a m) (hq : LocalRep q a l) (hdom : l < 2*m) :
    LocalRep (sumPair c d p q) a (2*m) := by
  obtain ⟨u,v,hv,hu,he⟩ := hp
  obtain ⟨s,t,ht,hs,hf⟩ := hq
  refine ⟨localNumerator c d a u v s t m l (2*m),t*v^2,?_,?_,?_⟩
  · simp only [eval_mul,eval_pow]
    exact mul_ne_zero ht (pow_ne_zero 2 hv)
  · intro hm
    have hdiff : 2*m-l ≠ 0 := by omega
    have hm0 : 2*m ≠ 0 := by omega
    have e : (localNumerator c d a u v s t m l (2*m)).eval a=-(u.eval a)^2*t.eval a := by
      simp [localNumerator,coord_eval,zero_pow hm0,zero_pow hdiff]
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (hu (by omega)))) ht
  · exact combine_identity c d a p q m l (2*m) u v s t he hf le_rfl hdom.le

theorem divide_at_nonzero (p : Pair) (a : ℂ) (ha : a ≠ 0) (m : ℕ)
    (h : LocalRep p a m) : LocalRep (dividePair p) a m := by
  obtain ⟨u,v,hv,hu,he⟩ := h
  refine ⟨u,C 2*X*v,?_,hu,?_⟩
  · simp only [eval_mul,eval_C,eval_X]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hv
  · simp only [dividePair,Prod.fst,Prod.snd]
    linear_combination (C (2:ℂ)*X)*he

theorem divide_at_zero (p : Pair) (m : ℕ) (hm : 0 < m)
    (h : LocalRep p 0 m) : LocalRep (dividePair p) 0 (m+1) := by
  obtain ⟨u,v,hv,hu,he⟩ := h
  refine ⟨u,C 2*v,?_,fun _ => hu hm,?_⟩
  · simp only [eval_mul,eval_C]
    exact mul_ne_zero (by norm_num) hv
  · simp only [dividePair,Prod.fst,Prod.snd,coord,map_zero,sub_zero,pow_succ] at he ⊢
    linear_combination (C (2:ℂ)*X)*he

theorem numDen_step (c d : ℂ) (n : ℕ) :
    numDen c d (n+1)=dividePair (sumPair c d (numDen c d n)
      (compPair c (numDen c d n))) := by
  simp [numDen,dividePair,sumPair,compPair,mul_assoc]

/-- The finite pole weight depends only on the first-hit address,
and is independent of the target parameter as long as c≠d. -/
def poleWeight (c : ℂ) : ℕ → ℂ → ℕ
  | 0, _ => 0
  | n+1, a => if a=0 then 2^(n+1)-1 else poleWeight c n (a^2+c)

theorem weight_bound (c : ℂ) (n : ℕ) (a : ℂ) :
    poleWeight c n a ≤ 2^n-1 := by
  induction n generalizing a with
  | zero => simp [poleWeight]
  | succ n ih =>
    by_cases ha : a=0
    · simp [poleWeight,ha]
    · rw [poleWeight,if_neg ha]
      have h := ih (a^2+c)
      rw [pow_succ (2:ℕ) n]
      omega

theorem weight_monotone_step (c : ℂ) (n : ℕ) (a : ℂ) :
    poleWeight c n a ≤ poleWeight c (n+1) a := by
  induction n generalizing a with
  | zero => simp [poleWeight]
  | succ n ih =>
    by_cases ha : a=0
    · simp only [poleWeight,ha,if_pos,pow_succ]
      omega
    · simp only [poleWeight,ha,if_neg]
      exact ih (a^2+c)

theorem weight_birth_or_double (c : ℂ) (n : ℕ) (a : ℂ) :
    poleWeight c (n+1) a=0 ∨
      poleWeight c (n+1) a=2*poleWeight c n a+1 := by
  induction n generalizing a with
  | zero =>
    by_cases ha : a=0 <;> simp [poleWeight,ha]
  | succ n ih =>
    by_cases ha : a=0
    · right
      simp only [poleWeight,ha,if_pos,pow_succ]
      have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
      omega
    · simp only [poleWeight,ha,if_neg]
      exact ih (a^2+c)

theorem nonzero_weight_le_inherited (c : ℂ) (n : ℕ) (a : ℂ) (ha : a ≠ 0) :
    poleWeight c n a ≤ poleWeight c n (a^2+c) := by
  cases n with
  | zero => simp [poleWeight]
  | succ n => rw [poleWeight,if_neg ha]; exact weight_monotone_step c n _

theorem inherited_dominates (c : ℂ) (n : ℕ) (a : ℂ) (ha : a ≠ 0)
    (h : 0 < poleWeight c n (a^2+c)) :
    2*poleWeight c n a < poleWeight c n (a^2+c) := by
  cases n with
  | zero => simp [poleWeight] at h
  | succ n =>
    rw [poleWeight,if_neg ha]
    rcases weight_birth_or_double c n (a^2+c) with he | he
    · omega
    · omega

theorem zero_weight_dominates (c : ℂ) (hc : c ≠ 0) (n : ℕ) :
    2*poleWeight c (n+1) c < 2*poleWeight c (n+1) 0 := by
  rw [poleWeight,if_neg hc,poleWeight,if_pos rfl,pow_succ (2:ℕ) n]
  have h := weight_bound c n (c^2+c)
  have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
  omega

/-- Exact local pole certificates for the actual rational recursion. -/
theorem local_pole_cascade (c d : ℂ) (hc : c ≠ 0) (hcd : c ≠ d)
    (n : ℕ) (a : ℂ) : LocalRep (numDen c d n) a (poleWeight c n a) := by
  induction n generalizing a with
  | zero =>
    refine ⟨0,1,by simp,by simp [poleWeight],?_⟩
    simp [numDen,poleWeight]
  | succ n ih =>
    by_cases ha : a=0
    · subst a
      cases n with
      | zero =>
        refine ⟨C (c-d),C 2,by norm_num,fun _ => by
          simpa using sub_ne_zero.mpr hcd,?_⟩
        simp [numDen,poleWeight,coord]
        ring
      | succ n =>
        have hp := ih 0
        have hq := local_comp_critical c (numDen c d (n+1))
          (poleWeight c (n+1) c) (ih c)
        have hsum := combine_squared_pole c d 0 _ _ _ _ hp hq
          (zero_weight_dominates c hc n)
        have hm : 0 < 2*poleWeight c (n+1) 0 := by
          rw [poleWeight, if_pos rfl]
          exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt
            (Nat.one_lt_pow (by omega) (by decide)))
        have hdiv := divide_at_zero _ _ hm hsum
        rw [←numDen_step] at hdiv
        have hw : poleWeight c (n+1+1) 0=2*poleWeight c (n+1) 0+1 := by
          rcases weight_birth_or_double c (n+1) 0 with hz | hz
          · have hh := weight_monotone_step c (n+1) 0
            omega
          · exact hz
        rwa [hw]
    · have hp := ih a
      have hq := local_comp_regular_point c a ha (numDen c d n)
        (poleWeight c n (a^2+c)) (ih (a^2+c))
      by_cases hz : poleWeight c n (a^2+c)=0
      · have hm : poleWeight c n a=0 := by
          have hh := nonzero_weight_le_inherited c n a ha
          omega
        rw [hm] at hp
        rw [hz] at hq
        have hsum := combine_regular c d a _ _ hp hq
        have hdiv := divide_at_nonzero _ a ha 0 hsum
        rw [←numDen_step] at hdiv
        simpa [poleWeight,ha,hz] using hdiv
      · have hdom := inherited_dominates c n a ha (Nat.pos_of_ne_zero hz)
        have hsum := combine_inherited_pole c d a _ _ _ _ hp hq hdom
        have hdiv := divide_at_nonzero _ a ha _ hsum
        rw [←numDen_step] at hdiv
        simpa [poleWeight,ha] using hdiv

def orbitFrom (c : ℂ) : ℕ → ℂ → ℂ
  | 0,a => a
  | n+1,a => orbitFrom c n (a^2+c)

def FirstHit (c a : ℂ) (r : ℕ) : Prop :=
  orbitFrom c r a=0 ∧ ∀ j<r, orbitFrom c j a ≠ 0

theorem weight_first_hit (c a : ℂ) (r n : ℕ) (h : FirstHit c a r) :
    poleWeight c n a=2^(n-r)-1 := by
  induction n generalizing a r with
  | zero => simp [poleWeight]
  | succ n ih =>
    cases r with
    | zero =>
      have ha : a=0 := h.1
      simp [poleWeight,ha]
    | succ r =>
      have ha : a ≠ 0 := h.2 0 (by omega)
      have hh : FirstHit c (a^2+c) r := by
        refine ⟨h.1,?_⟩
        intro j hj
        exact h.2 (j+1) (by omega)
      rw [poleWeight,if_neg ha,ih (a^2+c) r hh]
      rw [Nat.add_sub_add_right]

theorem weight_zero_of_no_hit (c a : ℂ) (n : ℕ)
    (h : ∀ j<n, orbitFrom c j a ≠ 0) : poleWeight c n a=0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have ha : a ≠ 0 := h 0 (by omega)
    rw [poleWeight,if_neg ha]
    exact ih (a^2+c) (fun j hj => h (j+1) (by omega))

/-- Adding the identity z to a local correction cannot erase a pole. -/
theorem local_add_identity (p : Pair) (a : ℂ) (m : ℕ) (h : LocalRep p a m) :
    LocalRep (X*p.2+p.1,p.2) a m := by
  obtain ⟨u,v,hv,hu,he⟩ := h
  refine ⟨X*v*(coord a)^m+u,v,hv,?_,?_⟩
  · intro hm
    simp [coord_eval,zero_pow (Nat.ne_of_gt hm),hu hm]
  · simp only [Prod.fst,Prod.snd]
    linear_combination he

def fractionOf (p : Pair) : RatFunc ℂ :=
  algebraMap Poly (RatFunc ℂ) p.1 / algebraMap Poly (RatFunc ℂ) p.2

theorem eval_ne_of_coprime {p q : Poly} (h : IsCoprime p q) (a : ℂ)
    (hq : q.eval a=0) : p.eval a ≠ 0 := by
  intro hp
  obtain ⟨s,t,hst⟩ := h
  have he := congrArg (fun p : Poly => p.eval a) hst
  simp [hp,hq] at he

/-- Local certificates identify the order in the canonically reduced
denominator. This is not a statement about a possibly spurious raw pole. -/
theorem local_rep_reduced_order (p : Pair) (a : ℂ) (m : ℕ)
    (hp : p.2 ≠ 0) (h : LocalRep p a m) :
    (fractionOf p).denom.rootMultiplicity a=m := by
  classical
  obtain ⟨u,v,hv,hu,he⟩ := h
  let A := (fractionOf p).num
  let B := (fractionOf p).denom
  have hB : B ≠ 0 := RatFunc.denom_ne_zero _
  have hc : IsCoprime A B := RatFunc.isCoprime_num_denom _
  have hx : A*p.2=p.1*B := (RatFunc.num_mul_eq_mul_denom_iff hp).mpr rfl
  have hr : A*v*(coord a)^m=B*u := by
    apply mul_right_cancel₀ hp
    calc
      _ = (A*p.2)*v*(coord a)^m := by ring
      _ = (p.1*B)*v*(coord a)^m := by rw [hx]
      _ = (p.1*v*(coord a)^m)*B := by ring
      _ = _ := by rw [he]; ring
  change B.rootMultiplicity a=m
  by_cases hm : m=0
  · subst m
    have hval := congrArg (fun p : Poly => p.eval a) hr
    have hne : B.eval a ≠ 0 := by
      intro hb
      have ha : A.eval a ≠ 0 := eval_ne_of_coprime hc a hb
      simp only [pow_zero,mul_one,eval_mul,hb,zero_mul] at hval
      exact mul_ne_zero ha hv hval
    exact rootMultiplicity_eq_zero (show ¬ IsRoot B a from hne)
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    have huv := hu hm'
    have hval := congrArg (fun p : Poly => p.eval a) hr
    simp only [eval_mul,eval_pow,coord_eval,zero_pow hm,mul_zero] at hval
    have hb : B.eval a=0 := (mul_eq_zero.mp hval.symm).resolve_right huv
    have ha := eval_ne_of_coprime hc a hb
    have hA0 : A ≠ 0 := by intro hz; apply ha; simp [hz]
    have hv0 : v ≠ 0 := by intro hz; apply hv; simp [hz]
    have hu0 : u ≠ 0 := by intro hz; apply huv; simp [hz]
    have hcoord : coord a ≠ 0 := X_sub_C_ne_zero _
    have e := congrArg (rootMultiplicity a) hr
    rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hA0 hv0) (pow_ne_zero m hcoord)),
      rootMultiplicity_mul (mul_ne_zero hA0 hv0),rootMultiplicity_mul (mul_ne_zero hB hu0),
      show (coord a)^m=(X-C a)^m from rfl,rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero (show ¬ IsRoot A a from ha),
      rootMultiplicity_eq_zero (show ¬ IsRoot v a from hv),
      rootMultiplicity_eq_zero (show ¬ IsRoot u a from huv)] at e
    omega

def reducedChart (c d : ℂ) (n : ℕ) : RatFunc ℂ :=
  fractionOf (numerator c d n,denominator c d n)

/-- Main result: the exact reduced finite-pole multiplicity at every point. -/
theorem reduced_chart_pole_cascade (c d : ℂ) (hc : c ≠ 0)
    (hcd : c ≠ d) (hbound : ‖c‖ ≤ 3) (n : ℕ) (a : ℂ) :
    (reducedChart c d n).denom.rootMultiplicity a=poleWeight c n a := by
  have hb : (denominator c d n) ≠ 0 := by
    have he := (chart_rational_eval c d hbound n 8 (by norm_num)).1
    intro hz
    apply he
    simp [hz]
  exact local_rep_reduced_order _ a _ hb
    (local_add_identity _ a _ (local_pole_cascade c d hc hcd n a))

theorem reduced_pole_at_first_hit (c d : ℂ) (hc : c ≠ 0)
    (hcd : c ≠ d) (hbound : ‖c‖ ≤ 3) (n r : ℕ) (a : ℂ)
    (h : FirstHit c a r) :
    (reducedChart c d n).denom.rootMultiplicity a=2^(n-r)-1 := by
  rw [reduced_chart_pole_cascade c d hc hcd hbound,weight_first_hit c a r n h]

theorem reduced_critical_pole (c d : ℂ) (hc : c ≠ 0)
    (hcd : c ≠ d) (hbound : ‖c‖ ≤ 3) (n : ℕ) :
    (reducedChart c d (n+1)).denom.rootMultiplicity 0=2^(n+1)-1 := by
  rw [reduced_chart_pole_cascade c d hc hcd hbound]
  simp [poleWeight]

theorem reduced_no_pole_without_hit (c d : ℂ) (hc : c ≠ 0)
    (hcd : c ≠ d) (hbound : ‖c‖ ≤ 3) (n : ℕ) (a : ℂ)
    (h : ∀ j<n, orbitFrom c j a ≠ 0) :
    (reducedChart c d n).denom.rootMultiplicity a=0 := by
  rw [reduced_chart_pole_cascade c d hc hcd hbound,weight_zero_of_no_hit c a n h]

end
end ClockExteriorApproximation
