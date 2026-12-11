import RationalClockDebt
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Exact cancellation of degenerate rational observations

The limiting coefficient pairs may share arbitrary common factors.
They are not assumed reduced, and their leading coefficients may vanish.
All that is required is that each pair is nonzero, and that one initial
pair distinguishes two actual finite probes. Reduction via RatFunc
cannot increase degree and preserves every cross-multiplied clock.
-/

namespace PolynomialClockDelay

open Polynomial
noncomputable section
set_option maxHeartbeats 4000000

abbrev RawFrame := P × P

def RawLive (M : RawFrame) : Prop := M.1 ≠ 0 ∨ M.2 ≠ 0

def rawDegree (M : RawFrame) : ℕ := max M.1.natDegree M.2.natDegree

def RawEdge (c d : ℂ) (M N : RawFrame) : Prop :=
  (N.1.comp (F c))*M.2^2 =
    (M.1^2+C d*M.2^2)*(N.2.comp (F c))

def RawChain (c d : ℂ) (n : ℕ) (p : ℕ → RawFrame) : Prop :=
  ∀ i < n, RawEdge c d (p i) (p (i+1))

def rawWedge (M : RawFrame) (x y : ℂ) : ℂ :=
  M.1.eval x*M.2.eval y-M.1.eval y*M.2.eval x

theorem anchor_den_ne_zero (M : RawFrame) (x y : ℂ)
    (h : rawWedge M x y ≠ 0) : M.2 ≠ 0 := by
  intro hz
  apply h
  simp [rawWedge,hz]

/-- A zero denominator cannot suddenly appear or disappear on an exact
edge between live homogeneous pairs, even before cancellation. -/
theorem raw_den_nonzero_iff {c d : ℂ} {M N : RawFrame}
    (hM : RawLive M) (hN : RawLive N) (h : RawEdge c d M N) :
    M.2 ≠ 0 ↔ N.2 ≠ 0 := by
  constructor
  · intro hm hn
    have hnum := hN.resolve_right (by simpa using hn)
    have he : (N.1.comp (F c))*M.2^2=0 := by simpa [RawEdge,hn] using h
    exact mul_ne_zero (comp_F_ne_zero c hnum) (pow_ne_zero 2 hm) he
  · intro hn hm
    have hnum := hM.resolve_right (by simpa using hm)
    have he : M.1^2*(N.2.comp (F c))=0 := by
      simpa [RawEdge,hm] using h.symm
    exact mul_ne_zero (pow_ne_zero 2 hnum) (comp_F_ne_zero c hn) he

def normalizeRaw (M : RawFrame) : RationalFrame :=
  let x : RatFunc ℂ := algebraMap P (RatFunc ℂ) M.1 / algebraMap P (RatFunc ℂ) M.2
  ⟨x.num,x.denom,RatFunc.monic_denom x,RatFunc.isCoprime_num_denom x⟩

theorem normalize_cross (M : RawFrame) (hb : M.2 ≠ 0) :
    (normalizeRaw M).num*M.2 = M.1*(normalizeRaw M).den := by
  unfold normalizeRaw
  exact (RatFunc.num_mul_eq_mul_denom_iff hb).mpr rfl

theorem normalize_degree (M : RawFrame) (hb : M.2 ≠ 0) :
    ratDegree (normalizeRaw M) ≤ rawDegree M := by
  have hn : (normalizeRaw M).num ∣ M.1 := RatFunc.num_div_dvd M.1 hb
  have hd : (normalizeRaw M).den ∣ M.2 := RatFunc.denom_div_dvd M.1 M.2
  have hnum : (normalizeRaw M).num.natDegree ≤ M.1.natDegree := by
    by_cases h : M.1=0
    · simp [normalizeRaw,h]
    · exact dvd_natDegree_le h hn
  exact max_le_max hnum (dvd_natDegree_le hb hd)

/-- A nonzero evaluation wedge survives all possible common-factor
cancellation as positive rational degree. -/
theorem normalize_anchor_degree (M : RawFrame) (x y : ℂ)
    (h : rawWedge M x y ≠ 0) : 0 < ratDegree (normalizeRaw M) := by
  have hb := anchor_den_ne_zero M x y h
  by_contra hn
  have hz : ratDegree (normalizeRaw M) = 0 := by omega
  have hp : (normalizeRaw M).num.natDegree=0 := by
    have hh : (normalizeRaw M).num.natDegree ≤ ratDegree (normalizeRaw M) := le_max_left _ _
    omega
  have hq : (normalizeRaw M).den.natDegree=0 := by
    have hh : (normalizeRaw M).den.natDegree ≤ ratDegree (normalizeRaw M) := le_max_right _ _
    omega
  have hd := eq_one_of_monic_natDegree_zero (normalizeRaw M).monic_den hq
  have hc := normalize_cross M hb
  rw [eq_C_of_natDegree_eq_zero hp,hd,mul_one] at hc
  have hx := congrArg (fun q : P => q.eval x) hc
  have hy := congrArg (fun q : P => q.eval y) hc
  simp only [eval_mul,eval_C] at hx hy
  apply h
  unfold rawWedge
  rw [← hx,← hy]
  ring

/-- Cancellation is compatible with the actual quadratic edge. The proof
multiplies through by the nonzero raw denominators and then cancels them,
rather than assuming a positive resultant in the limit. -/
theorem normalize_edge {c d : ℂ} {M N : RawFrame}
    (hm : M.2 ≠ 0) (hn : N.2 ≠ 0) (h : RawEdge c d M N) :
    RatEdge c d (normalizeRaw M) (normalizeRaw N) := by
  let A := normalizeRaw M
  let B := normalizeRaw N
  have hM : A.num*M.2=M.1*A.den := normalize_cross M hm
  have hN := congrArg (fun p : P => p.comp (F c)) (normalize_cross N hn)
  change (B.num*N.2).comp (F c)=(N.1*B.den).comp (F c) at hN
  rw [mul_comp,mul_comp] at hN
  change (B.num.comp (F c))*A.den^2 =
    (A.num^2+C d*A.den^2)*(B.den.comp (F c))
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hm) (comp_F_ne_zero c hn))
  calc
    (B.num.comp (F c)*A.den^2)*(M.2^2*N.2.comp (F c)) =
        (B.num.comp (F c)*N.2.comp (F c))*(A.den*M.2)^2 := by ring
    _ = (N.1.comp (F c)*B.den.comp (F c))*(A.den*M.2)^2 := by rw [hN]
    _ = (N.1.comp (F c)*M.2^2)*(A.den^2*B.den.comp (F c)) := by ring
    _ = ((M.1^2+C d*M.2^2)*N.2.comp (F c))*(A.den^2*B.den.comp (F c)) := by rw [h]
    _ = ((M.1*A.den)^2+C d*(A.den*M.2)^2)*
        (B.den.comp (F c)*N.2.comp (F c)) := by ring
    _ = ((A.num*M.2)^2+C d*(A.den*M.2)^2)*
        (B.den.comp (F c)*N.2.comp (F c)) := by rw [← hM]
    _ = _ := by ring

theorem raw_chain_den {c d : ℂ} {n : ℕ} {p : ℕ → RawFrame}
    (h : RawChain c d n p) (hl : ∀ i ≤ n, RawLive (p i))
    (h0 : (p 0).2 ≠ 0) : ∀ i ≤ n, (p i).2 ≠ 0 := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    exact (raw_den_nonzero_iff (hl i (by omega)) (hl (i+1) hi)
      (h i (by omega))).mp (ih (by omega))

/-- Exact rigidity on a compactification that permits all finite base
factors. A single initial wedge prevents constant limits. -/
theorem raw_budget_rigid (c d : ℂ) (hc : c ≠ 0) (k B : ℕ)
    (p : ℕ → RawFrame) (h : RawChain c d (k+2) p)
    (hl : ∀ i ≤ k+2, RawLive (p i)) (hcap : rawDegree (p 0) ≤ B)
    (hbudget : B < 2^k) (x y : ℂ) (ha : rawWedge (p 0) x y ≠ 0) : c=d := by
  have hden := raw_chain_den h hl (anchor_den_ne_zero _ x y ha)
  let q : ℕ → RationalFrame := fun i => normalizeRaw (p i)
  have hq : RatChain c d (k+2) q :=
    fun i hi => normalize_edge (hden i (by omega)) (hden (i+1) (by omega)) (h i hi)
  exact rational_budget_rigid c d hc k B q hq (normalize_anchor_degree _ x y ha)
    ((normalize_degree _ (hden 0 (by omega))).trans hcap) hbudget

def rawResidualPoly (c d : ℂ) (M N : RawFrame) : P :=
  (N.1.comp (F c))*M.2^2 -
    (M.1^2+C d*M.2^2)*(N.2.comp (F c))

def rawResidual (c d : ℂ) (M N : RawFrame) (z : ℂ) : ℂ :=
  N.1.eval (z^2+c)*(M.2.eval z)^2 -
    ((M.1.eval z)^2+d*(M.2.eval z)^2)*N.2.eval (z^2+c)

theorem rawResidual_eval (c d : ℂ) (M N : RawFrame) (z : ℂ) :
    (rawResidualPoly c d M N).eval z = rawResidual c d M N z := by
  simp [rawResidualPoly,rawResidual,F,eval_comp]

theorem rawResidual_degree (c d : ℂ) (M N : RawFrame) (B : ℕ)
    (hm : rawDegree M ≤ B) (hn : rawDegree N ≤ B) :
    (rawResidualPoly c d M N).natDegree ≤ 4*B := by
  have hm1 := (max_le_iff.mp hm).1
  have hm2 := (max_le_iff.mp hm).2
  have hn1 := (max_le_iff.mp hn).1
  have hn2 := (max_le_iff.mp hn).2
  have hp : ((N.1.comp (F c))*M.2^2).natDegree ≤ 4*B := by
    calc
      _ ≤ (N.1.comp (F c)).natDegree+(M.2^2).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_comp,F_degree,natDegree_pow]; omega
  have hconst : (C d*M.2^2).natDegree ≤ 2*B := by
    calc
      _ ≤ (C d:P).natDegree+(M.2^2).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_C,natDegree_pow]; omega
  have hadd : (M.1^2+C d*M.2^2).natDegree ≤ 2*B := by
    apply le_trans (natDegree_add_le _ _)
    rw [max_le_iff,natDegree_pow]
    exact ⟨by omega,hconst⟩
  have hq : ((M.1^2+C d*M.2^2)*(N.2.comp (F c))).natDegree ≤ 4*B := by
    calc
      _ ≤ (M.1^2+C d*M.2^2).natDegree+(N.2.comp (F c)).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_comp,F_degree]; omega
  exact (natDegree_sub_le _ _).trans (max_le hp hq)

/-- Distinct probes detect the raw polynomial identity even at holes:
no evaluation at a pole requires dividing by zero. -/
theorem raw_edge_of_probes (c d : ℂ) (M N : RawFrame) (B : ℕ)
    (hm : rawDegree M ≤ B) (hn : rawDegree N ≤ B)
    (z : Fin (4*B+1) → ℂ) (hi : Function.Injective z)
    (he : ∀ i, rawResidual c d M N (z i) = 0) : RawEdge c d M N := by
  have hzero : rawResidualPoly c d M N = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
      (fun i => (rawResidual_eval c d M N (z i)).trans (he i))
      (by simpa using (lt_of_le_of_lt (rawResidual_degree c d M N B hm hn)
        (Nat.lt_succ_self (4*B))))
  exact sub_eq_zero.mp hzero

end
end PolynomialClockDelay
