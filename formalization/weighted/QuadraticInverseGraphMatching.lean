import Mathlib
import QuadraticPeriodicMotion
import QuadraticCriticalFiberCensus

/-!
# Actual quadratic inverse graphs and multiplicity-preserving matching

All fibers are those of the genuine polynomial, not an abstract branch model.
The final estimate is in the original polynomial plane; it does not identify
a normalized marked renormalization.
-/

namespace LoopsQuadraticInverseGraphMatching

open Set Function Polynomial
open LoopsQuadraticTransversality LoopsQuadraticCylinderCensus
open LoopsQuadraticCriticalFiberCensus
open scoped Topology ContDiff

noncomputable section

def inverseGraph (n : ℕ) : Set (ℂ × ℂ × ℂ) :=
  {p | returnOrbit p.1 p.2.1 n = p.2.2}

def graphParam (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1, p.2, returnOrbit p.1 p.2 n)

def graphParent (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1, p.2.1^2+p.1, p.2.2)

theorem graphParam_range (n : ℕ) :
    range (graphParam n) = inverseGraph n := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · rcases p with ⟨c,z,w⟩
    intro hp
    change returnOrbit c z n = w at hp
    exact ⟨(c,z), by simp [graphParam, hp]⟩

theorem graphParam_contDiff (n : ℕ) :
    ContDiff ℂ ω (graphParam n) := by
  exact contDiff_fst.prodMk (contDiff_snd.prodMk (returnOrbit_contDiff n))

theorem inverseGraph_closed (n : ℕ) : IsClosed (inverseGraph n) := by
  have hpair : Continuous (fun p : ℂ × ℂ × ℂ => (p.1,p.2.1)) := by fun_prop
  exact isClosed_eq ((returnOrbit_contDiff n).continuous.comp hpair)
    (continuous_snd.comp continuous_snd)

theorem return_shift (c x : ℂ) (n : ℕ) :
    returnOrbit c x (n+1) = returnOrbit c (x^2+c) n := by
  rw [returnOrbit_eq_iterate, returnOrbit_eq_iterate, Function.iterate_succ_apply]

theorem graphParent_contDiff : ContDiff ℂ ω graphParent := by
  unfold graphParent
  fun_prop

theorem graphParent_image (n : ℕ) :
    graphParent '' inverseGraph (n+1) = inverseGraph n := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change returnOrbit q.1 (q.2.1^2+q.1) n = q.2.2
    rw [← return_shift]
    exact hq
  · rcases p with ⟨c,z,w⟩
    intro hp
    obtain ⟨x,hx⟩ := quadratic_surjective c z
    change x^2+c = z at hx
    refine ⟨(c,x,w), ?_, ?_⟩
    · change returnOrbit c x (n+1) = w
      rw [return_shift, hx]
      exact hp
    · simp [graphParent, hx]

/-- Choose the closer of the two signed inverse points to a given point. -/
def nearRoot (d v a : ℂ) : ℂ :=
  if ‖a-fiberRoot d v‖ ≤ ‖a+fiberRoot d v‖ then fiberRoot d v
  else -fiberRoot d v

theorem nearRoot_spec (d v a : ℂ) : (nearRoot d v a)^2+d = v := by
  unfold nearRoot
  split_ifs
  · exact fiberRoot_spec d v
  · rw [neg_sq]
    exact fiberRoot_spec d v

theorem nearRoot_nearest (d v a : ℂ) :
    ‖a-nearRoot d v a‖ ≤ ‖a+nearRoot d v a‖ := by
  unfold nearRoot
  split_ifs with h
  · exact h
  · have h₁ : a - -fiberRoot d v = a + fiberRoot d v := by ring
    have h₂ : a + -fiberRoot d v = a - fiberRoot d v := by ring
    rw [h₁,h₂]
    exact le_of_not_ge h

theorem nearRoot_square_bound (c d u v a : ℂ) (ha : a^2+c = u) :
    ‖a-nearRoot d v a‖^2 ≤ ‖u-v‖+‖c-d‖ := by
  let b := nearRoot d v a
  have hb : b^2+d = v := nearRoot_spec d v a
  have hmin : ‖a-b‖ ≤ ‖a+b‖ := nearRoot_nearest d v a
  have hprod : (a-b)*(a+b) = (u-v)-(c-d) := by
    linear_combination ha-hb
  change ‖a-b‖^2 ≤ ‖u-v‖+‖c-d‖
  calc
    ‖a-b‖^2 ≤ ‖a-b‖*‖a+b‖ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hmin (norm_nonneg _)
    _ = ‖(a-b)*(a+b)‖ := (norm_mul _ _).symm
    _ ≤ ‖u-v‖+‖c-d‖ := by rw [hprod]; exact norm_sub_le _ _

theorem nearRoot_linear_bound (c d u v a : ℂ) (ha : a^2+c = u) :
    ‖a-nearRoot d v a‖*‖a‖ ≤ ‖u-v‖+‖c-d‖ := by
  let b := nearRoot d v a
  have hb : b^2+d = v := nearRoot_spec d v a
  have hmin : ‖a-b‖ ≤ ‖a+b‖ := nearRoot_nearest d v a
  have hprod : (a-b)*(a+b) = (u-v)-(c-d) := by
    linear_combination ha-hb
  have htriangle := norm_add_le (a-b) (a+b)
  have he : (a-b)+(a+b) = (2:ℂ)*a := by ring
  rw [he,norm_mul] at htriangle
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [htwo] at htriangle
  have hsum : ‖a‖ ≤ ‖a+b‖ := by linarith
  change ‖a-b‖*‖a‖ ≤ ‖u-v‖+‖c-d‖
  calc
    ‖a-b‖*‖a‖ ≤ ‖a-b‖*‖a+b‖ :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ‖(a-b)*(a+b)‖ := (norm_mul _ _).symm
    _ ≤ ‖u-v‖+‖c-d‖ := by rw [hprod]; exact norm_sub_le _ _

/-- Every binary leaf is retained, even when both signs are the same point. -/
def pairedLeaves (c d : ℂ) : ℕ → ℂ → ℂ → Multiset (ℂ × ℂ)
  | 0,u,v => {(u,v)}
  | n+1,u,v =>
    let a := fiberRoot c u
    let b := nearRoot d v a
    pairedLeaves c d n a b + pairedLeaves c d n (-a) (-b)

theorem pairedLeaves_card (c d : ℂ) (n : ℕ) (u v : ℂ) :
    (pairedLeaves c d n u v).card = 2^n := by
  induction n generalizing u v with
  | zero => simp [pairedLeaves]
  | succ n ih =>
    simp only [pairedLeaves, Multiset.card_add, ih, pow_succ]
    omega

/-- A polynomial factorization, not a count of distinct geometric points. -/
theorem pairedLeaves_factor_left (c d : ℂ) (n : ℕ) (u v : ℂ) :
    ((pairedLeaves c d n u v).map (fun p => X - C p.1)).prod =
      iteratePolynomial c n - C u := by
  induction n generalizing u v with
  | zero => simp [pairedLeaves,iteratePolynomial]
  | succ n ih =>
    let a := fiberRoot c u
    let b := nearRoot d v a
    have ha : (C a : ℂ[X])^2+C c = C u := by
      rw [← map_pow, ← map_add, fiberRoot_spec]
    change (((pairedLeaves c d n a b + pairedLeaves c d n (-a) (-b)).map
      (fun p => X-C p.1)).prod) = iteratePolynomial c (n+1)-C u
    rw [Multiset.map_add, Multiset.prod_add, ih, ih]
    rw [iteratePolynomial, map_neg]
    linear_combination -ha

theorem pairedLeaves_factor_right (c d : ℂ) (n : ℕ) (u v : ℂ) :
    ((pairedLeaves c d n u v).map (fun p => X - C p.2)).prod =
      iteratePolynomial d n - C v := by
  induction n generalizing u v with
  | zero => simp [pairedLeaves,iteratePolynomial]
  | succ n ih =>
    let a := fiberRoot c u
    let b := nearRoot d v a
    have hb : (C b : ℂ[X])^2+C d = C v := by
      rw [← map_pow, ← map_add, nearRoot_spec]
    change (((pairedLeaves c d n a b + pairedLeaves c d n (-a) (-b)).map
      (fun p => X-C p.2)).prod) = iteratePolynomial d (n+1)-C v
    rw [Multiset.map_add, Multiset.prod_add, ih, ih]
    rw [iteratePolynomial, map_neg]
    linear_combination -hb

/-- The two projections are the actual algebraic root multisets. -/
theorem pairedLeaves_roots_left (c d : ℂ) (n : ℕ) (u v : ℂ) :
    (pairedLeaves c d n u v).map Prod.fst = (iteratePolynomial c n - C u).roots := by
  rw [← pairedLeaves_factor_left c d n u v]
  simpa only [Multiset.map_map, Function.comp_def] using
    (Polynomial.roots_multiset_prod_X_sub_C
      ((pairedLeaves c d n u v).map Prod.fst)).symm

theorem pairedLeaves_roots_right (c d : ℂ) (n : ℕ) (u v : ℂ) :
    (pairedLeaves c d n u v).map Prod.snd = (iteratePolynomial d n - C v).roots := by
  rw [← pairedLeaves_factor_right c d n u v]
  simpa only [Multiset.map_map, Function.comp_def] using
    (Polynomial.roots_multiset_prod_X_sub_C
      ((pairedLeaves c d n u v).map Prod.snd)).symm

/-- Apply the square-root estimate once per inverse step. -/
def errorRadius (δ : ℝ) : ℕ → ℝ → ℝ
  | 0,e => e
  | n+1,e => errorRadius δ n (Real.sqrt (e+δ))

theorem errorRadius_continuous (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => errorRadius p.1 n p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    exact ih.comp (continuous_fst.prodMk
      (Real.continuous_sqrt.comp (continuous_snd.add continuous_fst)))

theorem errorRadius_zero (n : ℕ) : errorRadius 0 n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [errorRadius] using ih

theorem pairedLeaves_close (c d : ℂ) (δ : ℝ) (hc : ‖c-d‖ ≤ δ)
    (n : ℕ) (u v : ℂ) (e : ℝ) (hu : ‖u-v‖ ≤ e)
    (p : ℂ × ℂ) (hp : p ∈ pairedLeaves c d n u v) :
    ‖p.1-p.2‖ ≤ errorRadius δ n e := by
  induction n generalizing u v e p with
  | zero =>
    have he : p = (u,v) := by simpa [pairedLeaves] using hp
    subst p
    exact hu
  | succ n ih =>
    let a := fiberRoot c u
    let b := nearRoot d v a
    have ha : a^2+c = u := fiberRoot_spec c u
    have hsq : ‖a-b‖^2 ≤ ‖u-v‖+‖c-d‖ :=
      nearRoot_square_bound c d u v a ha
    have hnext : ‖a-b‖ ≤ Real.sqrt (e+δ) :=
      Real.le_sqrt_of_sq_le (hsq.trans (add_le_add hu hc))
    have hneg : ‖-a- -b‖ ≤ Real.sqrt (e+δ) := by
      rw [show -a- -b = -(a-b) by ring, norm_neg]
      exact hnext
    change p ∈ pairedLeaves c d n a b + pairedLeaves c d n (-a) (-b) at hp
    change ‖p.1-p.2‖ ≤ errorRadius δ n (Real.sqrt (e+δ))
    rcases Multiset.mem_add.mp hp with hp | hp
    · exact ih a b _ hnext p hp
    · exact ih (-a) (-b) _ hneg p hp

/-- Uniform over all complex parameters and targets at a fixed depth,
with multiplicity-preserving matching of the full fibers. -/
theorem fixed_depth_multiset_matching (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ c d u v : ℂ, ‖c-d‖ ≤ δ → ‖u-v‖ ≤ δ →
      ∃ M : Multiset (ℂ × ℂ),
        M.map Prod.fst = (iteratePolynomial c n-C u).roots ∧
        M.map Prod.snd = (iteratePolynomial d n-C v).roots ∧
        M.card = 2^n ∧ ∀ p ∈ M, ‖p.1-p.2‖ < ε := by
  have hcont : Continuous (fun t : ℝ => errorRadius t n t) :=
    (errorRadius_continuous n).comp (continuous_id.prodMk continuous_id)
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  have hhalf : dist (r/2) (0:ℝ) < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    linarith
  have hclose := h hhalf
  change dist (errorRadius (r/2) n (r/2)) (errorRadius 0 n 0) < ε at hclose
  rw [errorRadius_zero, Real.dist_eq, sub_zero] at hclose
  have hbound := (abs_lt.mp hclose).2
  refine ⟨r/2, by positivity, ?_⟩
  intro c d u v hc hu
  refine ⟨pairedLeaves c d n u v, pairedLeaves_roots_left c d n u v,
    pairedLeaves_roots_right c d n u v, pairedLeaves_card c d n u v, ?_⟩
  intro p hp
  exact (pairedLeaves_close c d (r/2) hc n u v (r/2) hu p hp).trans_lt hbound

/-- Count actual source orbit vertices where the linear estimate is not
used. No bound on the total number of orbit vertices is imposed. -/
def exceptionCount (c : ℂ) (R : ℝ) : ℕ → ℂ → ℕ
  | 0,_ => 0
  | n+1,x => exceptionCount c R n (x^2+c) + if R ≤ ‖x‖ then 0 else 1

def exceptionBudget (δ E : ℝ) : ℕ → ℝ
  | 0 => E
  | n+1 => max (exceptionBudget δ E n) (Real.sqrt (exceptionBudget δ E n+δ))

theorem exceptionBudget_monotone (δ E : ℝ) : Monotone (exceptionBudget δ E) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

theorem exceptionBudget_stable (δ E R : ℝ) (hR : 1 ≤ R)
    (h : E+δ ≤ R*E) (m : ℕ) :
    exceptionBudget δ E m+δ ≤ R*exceptionBudget δ E m := by
  have hm : E ≤ exceptionBudget δ E m :=
    (exceptionBudget_monotone δ E) (Nat.zero_le m)
  have hmul := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hR)
  nlinarith only [hmul,h]

theorem exceptionBudget_continuous (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => exceptionBudget p.1 p.2 m) := by
  induction m with
  | zero => exact continuous_snd
  | succ m ih =>
    exact ih.max (Real.continuous_sqrt.comp (ih.add continuous_fst))

theorem exceptionBudget_zero (m : ℕ) : exceptionBudget 0 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [exceptionBudget,ih]

/-- Construct an actual inverse point of arbitrary depth. Only the counted
exceptional vertices consume the square-root budget. -/
theorem shadow_by_exception_budget (c d : ℂ) (δ E R : ℝ)
    (hc : ‖c-d‖ ≤ δ) (hR : 1 ≤ R) (hstable : E+δ ≤ R*E)
    (n : ℕ) (x v : ℂ) (hv : ‖returnOrbit c x n-v‖ ≤ E) :
    ∃ y : ℂ, returnOrbit d y n = v ∧
      ‖x-y‖ ≤ exceptionBudget δ E (exceptionCount c R n x) := by
  induction n generalizing x with
  | zero =>
    exact ⟨v,rfl,hv⟩
  | succ n ih =>
    have hv' : ‖returnOrbit c (x^2+c) n-v‖ ≤ E := by
      rw [← return_shift]
      exact hv
    obtain ⟨w,hw,hwclose⟩ := ih (x^2+c) hv'
    let y := nearRoot d w x
    have hy : y^2+d = w := nearRoot_spec d w x
    refine ⟨y, ?_, ?_⟩
    · rw [return_shift,hy,hw]
    · let m := exceptionCount c R n (x^2+c)
      let B := exceptionBudget δ E m
      have hu : ‖(x^2+c)-w‖ ≤ B := hwclose
      by_cases hx : R ≤ ‖x‖
      · have hp : ‖x-y‖*‖x‖ ≤ ‖(x^2+c)-w‖+‖c-d‖ :=
          nearRoot_linear_bound c d (x^2+c) w x rfl
        have hB : B+δ ≤ R*B := exceptionBudget_stable δ E R hR hstable m
        have hmul : ‖x-y‖*R ≤ B*R := calc
          ‖x-y‖*R ≤ ‖x-y‖*‖x‖ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
          _ ≤ ‖(x^2+c)-w‖+‖c-d‖ := hp
          _ ≤ B+δ := add_le_add hu hc
          _ ≤ R*B := hB
          _ = B*R := mul_comm _ _
        have he : ‖x-y‖ ≤ B := by
          by_contra! hlt
          have hh := mul_lt_mul_of_pos_right hlt (by linarith : 0 < R)
          linarith
        simpa only [exceptionCount, if_pos hx, Nat.add_zero, m, B] using he
      · have hp : ‖x-y‖^2 ≤ ‖(x^2+c)-w‖+‖c-d‖ :=
          nearRoot_square_bound c d (x^2+c) w x rfl
        have he : ‖x-y‖ ≤ Real.sqrt (B+δ) :=
          Real.le_sqrt_of_sq_le (hp.trans (add_le_add hu hc))
        have hB : ‖x-y‖ ≤ max B (Real.sqrt (B+δ)) :=
          he.trans (le_max_right _ _)
        simpa only [exceptionCount, if_neg hx, exceptionBudget, m, B] using hB

/-- Genuine depth-independent inverse-point stability on histories having
at most m exceptional vertices. The condition is on the actual orbit. -/
theorem bounded_exception_shadowing (R : ℝ) (hR : 1 < R) (m : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (c d x v : ℂ) (n : ℕ),
      ‖c-d‖ ≤ δ → ‖returnOrbit c x n-v‖ ≤ δ →
      exceptionCount c R n x ≤ m →
      ∃ y : ℂ, returnOrbit d y n = v ∧ ‖x-y‖ < ε := by
  let K : ℝ := max 1 (1/(R-1))
  have hK : 1 ≤ K := le_max_left _ _
  have hKR : 1 ≤ (R-1)*K := by
    have hdiv : 1/(R-1) ≤ K := le_max_right _ _
    simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hR)).mp hdiv
  have hcont : Continuous (fun t : ℝ => exceptionBudget t (K*t) m) :=
    (exceptionBudget_continuous m).comp
      (continuous_id.prodMk (continuous_const.mul continuous_id))
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  let δ := r/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hhalf : dist δ (0:ℝ) < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hδ.le]
    dsimp [δ]
    linarith
  have hclose := h hhalf
  change dist (exceptionBudget δ (K*δ) m) (exceptionBudget 0 (K*0) m) < ε at hclose
  rw [mul_zero, exceptionBudget_zero, Real.dist_eq, sub_zero] at hclose
  have hbound := (abs_lt.mp hclose).2
  have hE : δ ≤ K*δ := by
    simpa using mul_le_mul_of_nonneg_right hK hδ.le
  have hstable : K*δ+δ ≤ R*(K*δ) := by
    have hh := mul_le_mul_of_nonneg_right hKR hδ.le
    nlinarith only [hh]
  refine ⟨δ,hδ,?_⟩
  intro c d x v n hc hv hm
  obtain ⟨y,hy,he⟩ :=
    shadow_by_exception_budget c d δ (K*δ) R hc hR.le hstable n x v (hv.trans hE)
  exact ⟨y,hy,(he.trans ((exceptionBudget_monotone δ (K*δ)) hm)).trans_lt hbound⟩

end
end LoopsQuadraticInverseGraphMatching
