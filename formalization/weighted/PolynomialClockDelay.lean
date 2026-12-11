import PolynomialClockRamification

/-!
# Exact degree cost of concealing a quadratic parameter

For unequal c,d, an L-edge chain of nonconstant polynomial observation
maps has degree divisible by 2^(L-2) for L >= 2.  Every power-of-two
threshold is attained for arbitrary nonzero parameter pairs.  This is
an exact clock-complexity law, not an assumption of injectivity or
quasiconformality.
-/

namespace PolynomialClockDelay

open Polynomial
noncomputable section
set_option maxHeartbeats 4000000

def Chain (c d : ℂ) (n : ℕ) (p : ℕ → P) : Prop :=
  ∀ i < n, Edge c d (p i) (p (i+1))

theorem chain_degree {c d : ℂ} {n : ℕ} {p : ℕ → P}
    (h : Chain c d n p) : ∀ i ≤ n, (p i).natDegree = (p 0).natDegree := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have he := edge_degree (h i (by omega))
    exact he.symm.trans (ih (by omega))

/-- Remove the first quadratic input from every nonterminal chart,
then move its target quadratic out of the next chart. This reduces
both the clock length and the degree without changing the parameters. -/
theorem chain_peel {c d : ℂ} {n : ℕ} {p : ℕ → P}
    (h : Chain c d (n+1) p) (hp : 0 < (p 0).natDegree)
    (he : Even (p 0).natDegree) :
    ∃ a : ℕ → P, Chain c d n a ∧
      0 < (a 0).natDegree ∧ (p 0).natDegree = 2*(a 0).natDegree := by
  classical
  have hpeel (i : ℕ) (hi : i < n+1) : ∃ a : P, p i = a.comp (F c) := by
    have hdeg := chain_degree h i (by omega)
    have hnz : p i ≠ 0 := by
      intro hz
      rw [hz,natDegree_zero] at hdeg
      omega
    exact even_peel c (p i) (edge_even hnz (by rwa [hdeg]) (h i hi))
  let a : ℕ → P := fun i =>
    if hi : i < n+1 then Classical.choose (hpeel i hi) else 0
  have ha (i : ℕ) (hi : i < n+1) : p i = (a i).comp (F c) := by
    simpa only [a,dif_pos hi] using Classical.choose_spec (hpeel i hi)
  have hdeg := congrArg natDegree (ha 0 (by omega))
  rw [natDegree_comp,F_degree] at hdeg
  refine ⟨a,?_,by omega,by omega⟩
  intro i hi
  have hq := peel_edge (h i (by omega)) (ha i (by omega))
  exact (ha (i+1) (by omega)).symm.trans hq

/-- The main delay theorem: for an unequal parameter pair a chain of
k+2 exact transitions consumes at least k binary factors of degree. -/
theorem unequal_degree_dvd (c d : ℂ) (hcd : c ≠ d) (k : ℕ)
    (p : ℕ → P) (h : Chain c d (k+2) p) (hp : 0 < (p 0).natDegree) :
    2^k ∣ (p 0).natDegree := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have he : Even (p 0).natDegree := by
      rcases Nat.even_or_odd (p 0).natDegree with he | ho
      · exact he
      · exact False.elim (hcd (odd_three_edges
          (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) hp ho))
    obtain ⟨a,ha,hap,hd⟩ := chain_peel (n := k+2)
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h) hp he
    obtain ⟨j,hj⟩ := ih a ha hap
    refine ⟨j,?_⟩
    rw [hd,hj,pow_succ]
    ring

theorem degree_budget_rigid (c d : ℂ) (k B : ℕ) (p : ℕ → P)
    (h : Chain c d (k+2) p) (hp : 0 < (p 0).natDegree)
    (hbound : (p 0).natDegree ≤ B) (hbudget : B < 2^k) : c = d := by
  by_contra hcd
  have hdiv := unequal_degree_dvd c d hcd k p h hp
  have hle := Nat.le_of_dvd hp hdiv
  omega

/-- Finite probes suffice for the genuine polynomial equations.
The finite sets may differ at every clock. -/
theorem edge_of_probes (c d : ℂ) (p q : P) (B : ℕ)
    (hp : p.natDegree ≤ B) (hq : q.natDegree ≤ B)
    (z : Fin (2*B+1) → ℂ) (hz : Function.Injective z)
    (h : ∀ i, q.eval ((z i)^2+c) = (p.eval (z i))^2+d) :
    Edge c d p q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hz
  · intro i
    simpa [F,eval_comp] using h i
  · rw [natDegree_comp,F_degree,natDegree_add_C,natDegree_pow,Fintype.card_fin]
    omega

theorem probe_budget_rigid (c d : ℂ) (k B : ℕ) (p : ℕ → P)
    (hp : 0 < (p 0).natDegree)
    (hbound : ∀ i ≤ k+2, (p i).natDegree ≤ B)
    (hbudget : B < 2^k)
    (z : ℕ → Fin (2*B+1) → ℂ)
    (hi : ∀ j < k+2, Function.Injective (z j))
    (he : ∀ j < k+2, ∀ i,
      (p (j+1)).eval ((z j i)^2+c) = ((p j).eval (z j i))^2+d) :
    c = d := by
  apply degree_budget_rigid c d k B p _ hp (hbound 0 (by omega)) hbudget
  intro j hj
  exact edge_of_probes c d (p j) (p (j+1)) B
    (hbound j (by omega)) (hbound (j+1) (by omega))
    (z j) (hi j hj) (he j hj)

/-- The two-edge alias, with independent affine clocks, in polynomial
form.  All nonzero complex parameter pairs are allowed. -/
theorem two_edge_polynomial_alias (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ p : ℕ → P, Chain c d 2 p ∧ (p 0).natDegree = 1 := by
  let s : ℂ := d/c
  have hs : s ≠ 0 := div_ne_zero hd hc
  have hsc : s*c=d := div_mul_cancel₀ d hc
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq s (by decide : 0 < (2:ℕ))
  have hr0 : r ≠ 0 := by intro hz; apply hs; simpa [hz] using hr.symm
  let p : ℕ → P := fun i =>
    if i=0 then C r*X else if i=1 then C s*X else C (s^2)*X+C (d-s^2*c)
  have hrp : (C r:P)^2=C s := by rw [← map_pow,hr]
  have hscp : C s * (C c:P)=C d := by rw [← map_mul,hsc]
  refine ⟨p,?_,?_⟩
  · intro i hi
    interval_cases i
    · change (p 1).comp (F c)=(p 0)^2+C d
      simp only [p,if_pos rfl,if_neg (by decide : (1:ℕ) ≠ 0),mul_comp,
        C_comp,X_comp]
      unfold F
      linear_combination (X^2)*(hrp.symm)+hscp
    · change (p 2).comp (F c)=(p 1)^2+C d
      simp only [p,if_neg (by decide : (2:ℕ) ≠ 0),
        if_neg (by decide : (2:ℕ) ≠ 1),if_neg (by decide : (1:ℕ) ≠ 0),
        if_pos rfl,add_comp,mul_comp,C_comp,X_comp]
      unfold F
      rw [map_sub,map_mul,map_pow]
      ring
  · change (p 0).natDegree=1
    simp [p,natDegree_C_mul hr0]

/-- Add one exact edge by placing a quadratic input before the initial
chart and quadratic outputs after each earlier chart. The degree doubles. -/
def liftChain (c d : ℂ) (p : ℕ → P) (i : ℕ) : P :=
  match i with
  | 0 => (p 0).comp (F c)
  | j+1 => (p j)^2+C d

theorem liftChain_edge {c d : ℂ} {n : ℕ} {p : ℕ → P} (h : Chain c d n p) :
    Chain c d (n+1) (liftChain c d p) := by
  intro i hi
  cases i with
  | zero => simp [Edge,liftChain,add_comp,pow_comp,C_comp]
  | succ j =>
    change ((p (j+1))^2+C d).comp (F c) = ((p j)^2+C d)^2+C d
    rw [add_comp,pow_comp,C_comp,h j (by omega)]

theorem liftChain_degree (c d : ℂ) (p : ℕ → P) :
    (liftChain c d p 0).natDegree=2*(p 0).natDegree := by
  simp [liftChain,natDegree_comp,F_degree,Nat.mul_comm]

/-- Exact attainment: for any nonzero parameter pair, k+2 edges are
possible at the minimum degree 2^k. In particular the exponential
lower bound for unequal pairs cannot be strengthened. -/
theorem sharp_delay (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) (k : ℕ) :
    ∃ p : ℕ → P, Chain c d (k+2) p ∧ (p 0).natDegree = 2^k := by
  induction k with
  | zero => simpa using two_edge_polynomial_alias c d hc hd
  | succ k ih =>
    obtain ⟨p,hp,hdeg⟩ := ih
    refine ⟨liftChain c d p,?_,?_⟩
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using liftChain_edge hp
    · rw [liftChain_degree,hdeg,pow_succ]
      ring

theorem sharp_minimum (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ≠ d)
    (k : ℕ) :
    (∃ p : ℕ → P, Chain c d (k+2) p ∧ (p 0).natDegree=2^k) ∧
      (∀ p : ℕ → P, Chain c d (k+2) p → 0 < (p 0).natDegree →
        2^k ≤ (p 0).natDegree) :=
  ⟨sharp_delay c d hc hd k,
    fun p h hp => Nat.le_of_dvd hp (unequal_degree_dvd c d hcd k p h hp)⟩

end
end PolynomialClockDelay
