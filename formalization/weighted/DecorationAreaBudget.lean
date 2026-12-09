import Mathlib
import DecorationCriticalCycle

/-!
# A quantitative area budget for physical decoration cylinders

The geometric input is a certified discarded gap and the two-sided
distortion calibration of the actual inverse sheets. This module
formalizes finite-measure accounting, variable-depth budgets, exact
rational block recognition, and a parabolic obstruction.

The Koebe and change-of-variables derivation of the geometric inputs
is in the contribution's written proof. No uniform collar is assumed
to follow merely from compactness of each individual puzzle.
-/

namespace DecorationAreaBudget

open Set Metric MeasureTheory
open scoped ENNReal

/-- The children are genuine disjoint measurable subsets of the parent.
The gap is the actual physical difference, not a separate weight. -/
theorem measure_gap_step {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P L R : Set X) (hfin : μ P ≠ ⊤)
    (hL : L ⊆ P) (hR : R ⊆ P)
    (hmL : MeasurableSet L) (hmR : MeasurableSet R)
    (hd : Disjoint L R) (η : ℝ)
    (hgap : η * μ.real P ≤ μ.real (P \ (L ∪ R))) :
    μ.real L + μ.real R ≤ (1-η) * μ.real P := by
  have hfL : μ L ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hL)
  have hfR : μ R ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hR)
  rw [measureReal_sdiff (union_subset hL hR) (hmL.union hmR) hfin,
    measureReal_union hd hmR hfL hfR] at hgap
  linarith

/-- Transfer a lower gap-area fraction through two-sided Jacobian
bounds. The common derivative scale is absorbed into m and M. -/
theorem transported_gap_ratio (P G p g m M τ : ℝ)
    (hM : 0 < M)
    (hgap : τ^2 * p ≤ g)
    (hparent : P ≤ M^2 * p)
    (htransport : m^2 * g ≤ G) :
    (τ^2 * (m/M)^2) * P ≤ G := by
  calc
    (τ^2 * (m/M)^2) * P ≤
        (τ^2 * (m/M)^2) * (M^2 * p) :=
      mul_le_mul_of_nonneg_left hparent (by positivity)
    _ = m^2 * (τ^2 * p) := by field_simp [ne_of_gt hM] <;> ring
    _ ≤ m^2 * g := mul_le_mul_of_nonneg_left hgap (sq_nonneg m)
    _ ≤ G := htransport

/-- The same gap disk simultaneously calibrates the full cylinder's
diameter by its area. No connectedness-to-area inference is used. -/
theorem diameter_area_from_gap_disk (P D d m M τ : ℝ)
    (hD : 0 ≤ D) (hM : 0 < M)
    (hdiam : D ≤ M*d)
    (harea : Real.pi * (m*τ*d)^2 ≤ P) :
    (τ^2 * (m/M)^2) * D^2 ≤ P / Real.pi := by
  calc
    (τ^2 * (m/M)^2) * D^2 ≤
        (τ^2 * (m/M)^2) * (M*d)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hdiam 2) (by positivity)
    _ = (m*τ*d)^2 := by field_simp [ne_of_gt hM] <;> ring
    _ ≤ P / Real.pi := (le_div_iff₀ Real.pi_pos).2 (by
      simpa [mul_comm] using harea)

/-- Sum all depth-n descendants, retaining the binary word genealogy. -/
noncomputable def treeMass (A : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0,w => A w
  | n+1,w => treeMass A n (w ++ [false]) + treeMass A n (w ++ [true])

/-- Ordered product of the survival coefficients, starting at depth j. -/
noncomputable def survivalProduct (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | n+1,j => b j * survivalProduct b n (j+1)

theorem treeMass_nonneg (A : List Bool → ℝ) (hA : ∀ w, 0 ≤ A w)
    (n : ℕ) (w : List Bool) : 0 ≤ treeMass A n w := by
  induction n generalizing w with
  | zero => exact hA w
  | succ n ih =>
    exact add_nonneg (ih (w ++ [false])) (ih (w ++ [true]))

theorem survivalProduct_nonneg (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (n j : ℕ) : 0 ≤ survivalProduct b n j := by
  induction n generalizing j with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (hb j) (ih (j+1))

theorem constant_survival_product (b : ℝ) (n j : ℕ) :
    survivalProduct (fun _ => b) n j = b^n := by
  induction n generalizing j with
  | zero => simp [survivalProduct]
  | succ n ih => simp [survivalProduct,ih,pow_succ,mul_comm]

/-- The exact nonstationary budget, with no common cardinality bound
on the finite template inventory and no constant-loss assumption. -/
theorem tree_mass_decay (A : List Bool → ℝ) (b : ℕ → ℝ)
    (hb : ∀ j, 0 ≤ b j)
    (hstep : ∀ w, A (w ++ [false]) + A (w ++ [true]) ≤ b w.length * A w)
    (n : ℕ) (w : List Bool) :
    treeMass A n w ≤ survivalProduct b n w.length * A w := by
  induction n generalizing w with
  | zero => simp [treeMass,survivalProduct]
  | succ n ih =>
    have h0 : treeMass A n (w ++ [false]) ≤
        survivalProduct b n (w.length+1) * A (w ++ [false]) := by
      simpa using ih (w ++ [false])
    have h1 : treeMass A n (w ++ [true]) ≤
        survivalProduct b n (w.length+1) * A (w ++ [true]) := by
      simpa using ih (w ++ [true])
    calc
      treeMass A (n+1) w =
          treeMass A n (w ++ [false]) + treeMass A n (w ++ [true]) := rfl
      _ ≤ survivalProduct b n (w.length+1) * A (w ++ [false]) +
          survivalProduct b n (w.length+1) * A (w ++ [true]) := add_le_add h0 h1
      _ = survivalProduct b n (w.length+1) *
          (A (w ++ [false]) + A (w ++ [true])) := by ring
      _ ≤ survivalProduct b n (w.length+1) * (b w.length * A w) :=
        mul_le_mul_of_nonneg_left (hstep w)
          (survivalProduct_nonneg b hb n (w.length+1))
      _ = survivalProduct b (n+1) w.length * A w := by
        rw [survivalProduct]
        ring

/-- A particular descendant's area is bounded by the entire level
budget. Sibling terms are nonnegative, not silently discarded. -/
theorem descendant_mass_le_level (A : List Bool → ℝ)
    (hA : ∀ w, 0 ≤ A w) (w t : List Bool) :
    A (w ++ t) ≤ treeMass A t.length w := by
  induction t generalizing w with
  | nil => simp [treeMass]
  | cons b t ih =>
    have h := ih (w ++ [b])
    cases b
    · have h' : A (w ++ (false :: t)) ≤ treeMass A t.length (w ++ [false]) := by
        simpa [List.append_assoc] using h
      change A (w ++ (false :: t)) ≤
        treeMass A t.length (w ++ [false]) + treeMass A t.length (w ++ [true])
      exact h'.trans (le_add_of_nonneg_right
        (treeMass_nonneg A hA t.length (w ++ [true])))
    · have h' : A (w ++ (true :: t)) ≤ treeMass A t.length (w ++ [true]) := by
        simpa [List.append_assoc] using h
      change A (w ++ (true :: t)) ≤
        treeMass A t.length (w ++ [false]) + treeMass A t.length (w ++ [true])
      exact h'.trans (le_add_of_nonneg_left
        (treeMass_nonneg A hA t.length (w ++ [false])))

/-- Variable geometric calibration may deteriorate with depth. The
conclusion shows exactly what its cumulative area budget must pay. -/
theorem variable_calibrated_mesh (A D : List Bool → ℝ) (b C : ℕ → ℝ)
    (hA : ∀ w, 0 ≤ A w) (hb : ∀ j, 0 ≤ b j) (hC : ∀ j, 0 ≤ C j)
    (hstep : ∀ w, A (w ++ [false]) + A (w ++ [true]) ≤ b w.length * A w)
    (hcal : ∀ w, (D w)^2 ≤ C w.length * A w) (w t : List Bool) :
    (D (w ++ t))^2 ≤
      C (w ++ t).length * (survivalProduct b t.length w.length * A w) :=
  (hcal (w ++ t)).trans (mul_le_mul_of_nonneg_left
    ((descendant_mass_le_level A hA w t).trans
      (tree_mass_decay A b hb hstep t.length w)) (hC (w ++ t).length))

/-- If A is area divided by pi, the gap certificate uses the same η
for contraction and diameter calibration. No root-size comparability
between different template states is required. -/
theorem relative_mesh_from_area (A D : List Bool → ℝ) (η : ℝ)
    (hη : η ≤ 1) (hA : ∀ w, 0 ≤ A w)
    (hstep : ∀ w, A (w ++ [false]) + A (w ++ [true]) ≤ (1-η) * A w)
    (hcal : ∀ w, η * (D w)^2 ≤ A w) (hupper : ∀ w, A w ≤ (D w)^2)
    (w t : List Bool) :
    η * (D (w ++ t))^2 ≤ (1-η)^t.length * (D w)^2 := by
  have hb : 0 ≤ 1-η := sub_nonneg.mpr hη
  have hmass := tree_mass_decay A (fun _ => 1-η) (fun _ => hb) hstep t.length w
  rw [constant_survival_product] at hmass
  exact (hcal (w ++ t)).trans ((descendant_mass_le_level A hA w t).trans
    (hmass.trans (mul_le_mul_of_nonneg_left (hupper w) (pow_nonneg hb _))))

/-- The measure theorem is directly about actual nested sets and their
physical gaps. Its conclusion counts every descendant once. -/
theorem physical_area_tree_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : List Bool → Set X) (η : ℕ → ℝ)
    (hfin : ∀ w, μ (Q w) ≠ ⊤) (hmeas : ∀ w, MeasurableSet (Q w))
    (hsub : ∀ w a, Q (w ++ [a]) ⊆ Q w)
    (hdisj : ∀ w, Disjoint (Q (w ++ [false])) (Q (w ++ [true])))
    (hη : ∀ j, η j ≤ 1)
    (hgap : ∀ w, η w.length * μ.real (Q w) ≤
      μ.real (Q w \ (Q (w ++ [false]) ∪ Q (w ++ [true]))))
    (n : ℕ) (w : List Bool) :
    treeMass (fun w => μ.real (Q w)) n w ≤
      survivalProduct (fun j => 1-η j) n w.length * μ.real (Q w) := by
  apply tree_mass_decay (fun w => μ.real (Q w)) (fun j => 1-η j)
    (fun j => sub_nonneg.mpr (hη j))
  intro v
  exact measure_gap_step μ (Q v) (Q (v ++ [false])) (Q (v ++ [true]))
    (hfin v) (hsub v false) (hsub v true)
    (hmeas _) (hmeas _) (hdisj v) (η v.length) (hgap v)

/-- Eliminate the common unknown conformal derivative scale using
a diameter-realizing source pair. Both two-point distortion bounds
are essential; an upper derivative bound alone is not sufficient. -/
theorem normalized_pair_bound {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (S : Set X) (K a dS dI : ℝ)
    (hK : 0 ≤ K) (hdS : 0 ≤ dS)
    (hup : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ K*a*dist x y)
    (hlow : ∀ x ∈ S, ∀ y ∈ S, a*dist x y ≤ K*dist (f x) (f y))
    (hatt : ∃ p ∈ S, ∃ q ∈ S, dS = dist p q)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ dI)
    (x y : X) (hx : x ∈ S) (hy : y ∈ S) :
    dS * dist (f x) (f y) ≤ K^2*dI*dist x y := by
  obtain ⟨p,hp,q,hq,he⟩ := hatt
  have ha : a*dS ≤ K*dI := by
    rw [he]
    exact (hlow p hp q hq).trans (mul_le_mul_of_nonneg_left (hdiam p hp q hq) hK)
  calc
    dS * dist (f x) (f y) ≤ dS * (K*a*dist x y) :=
      mul_le_mul_of_nonneg_left (hup x hx y hy) hdS
    _ = K*(a*dS)*dist x y := by ring
    _ ≤ K*(K*dI)*dist x y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hK) dist_nonneg
    _ = K^2*dI*dist x y := by ring

/-- Exact rational recognition of a half-Lipschitz block in the
source and destination template's own diameter-normalized metrics. -/
theorem normalized_half_block (η K dS dI dT dx dy p : ℝ)
    (hη : 0 < η) (hdI : 0 ≤ dI) (hdT : 0 ≤ dT) (hdx : 0 ≤ dx)
    (hmesh : η*dI^2 ≤ p*dT^2) (hbudget : 4*K^4*p ≤ η)
    (hpair : dS*dy ≤ K^2*dI*dx) :
    2*dS*dy ≤ dT*dx := by
  have hh : η*(2*K^2*dI)^2 ≤ η*dT^2 := by
    calc
      η*(2*K^2*dI)^2 = 4*K^4*(η*dI^2) := by ring
      _ ≤ 4*K^4*(p*dT^2) := mul_le_mul_of_nonneg_left hmesh (by positivity)
      _ = (4*K^4*p)*dT^2 := by ring
      _ ≤ η*dT^2 := mul_le_mul_of_nonneg_right hbudget (sq_nonneg dT)
  have hsq : (2*K^2*dI)^2 ≤ dT^2 := by
    by_contra hn
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hη)
  have hc : 2*K^2*dI ≤ dT := by
    by_contra hn
    have hlt : dT < 2*K^2*dI := lt_of_not_ge hn
    have hpos : 0 < 2*K^2*dI+dT := by linarith
    have hp := mul_pos (sub_pos.mpr hlt) hpos
    nlinarith only [hsq,hp]
  calc
    2*dS*dy = 2*(dS*dy) := by ring
    _ ≤ 2*(K^2*dI*dx) := mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ = (2*K^2*dI)*dx := by ring
    _ ≤ dT*dx := mul_le_mul_of_nonneg_right hc hdx

/-- A rational Bernoulli estimate in a form requiring no reciprocal
division and no transcendental evaluation. -/
theorem survival_bernoulli (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (n : ℕ) :
    (1-η)^n * (1+(n:ℝ)*η) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hh : (1-η)*(1+((n:ℝ)+1)*η) ≤ 1+(n:ℝ)*η := by
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg η)]
    rw [pow_succ,Nat.cast_succ]
    calc
      (1-η)^n * (1-η) * (1+((n:ℝ)+1)*η) =
          (1-η)^n * ((1-η)*(1+((n:ℝ)+1)*η)) := by ring
      _ ≤ (1-η)^n * (1+(n:ℝ)*η) :=
        mul_le_mul_of_nonneg_left hh (pow_nonneg (sub_nonneg.mpr hη1) _)
      _ ≤ 1 := ih

theorem survival_half (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (N : ℕ) (hN : 1 ≤ (N:ℝ)*η) :
    (1-η)^N ≤ 1/2 := by
  have hb := survival_bernoulli η hη0 hη1 N
  have hh := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 1+(N:ℝ)*η by linarith)
    (pow_nonneg (sub_nonneg.mpr hη1) N)
  linarith

/-- Choose N with Nη≥1, then k with η 2^k≥4K^4. The block clock
Nk is certified by rational arithmetic rather than computing logs
or huge exact powers of (1-η). -/
theorem dyadic_block_budget (η K : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (N k : ℕ) (hN : 1 ≤ (N:ℝ)*η) (hk : 4*K^4 ≤ η*(2:ℝ)^k) :
    4*K^4*(1-η)^(N*k) ≤ η := by
  have hhalf := survival_half η hη0 hη1 N hN
  have hp := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hη1) N) hhalf k
  have hid : (2:ℝ)^k*(1/2:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  calc
    4*K^4*(1-η)^(N*k) = 4*K^4*((1-η)^N)^k := by rw [pow_mul]
    _ ≤ 4*K^4*(1/2:ℝ)^k := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (η*(2:ℝ)^k)*(1/2:ℝ)^k :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = η := by rw [mul_assoc,hid,mul_one]

/-- A real parabolic quadratic at c=1/4, recentered at its fixed
point 1/2, has the exact local form x ↦ x+x². -/
theorem parabolic_quadratic_normal_form (x : ℝ) :
    QuadraticEscape.orbit (1/4:ℂ) 1 ((1/2+x:ℝ):ℂ) =
      ((1/2+x+x^2:ℝ):ℂ) := by
  change (((1/2+x:ℝ):ℂ)^2 + (1/4:ℂ)) = ((1/2+x+x^2:ℝ):ℂ)
  push_cast <;> ring

theorem parabolic_reciprocal_step (x y : ℝ) (hy : 0 < y)
    (h : x = y+y^2) : 1/y-1/x = 1/(1+y) := by
  have hx : 0 < y+y^2 := by positivity
  have h1 : 0 < 1+y := by linarith
  rw [h]
  field_simp [ne_of_gt hy,ne_of_gt hx,ne_of_gt h1] <;> ring

/-- Actual positive real inverse iterates at the parabolic point
cannot decay faster than the reciprocal clock. This is not a
native two-child decoration example. -/
theorem parabolic_inverse_reciprocal_bound (x : ℕ → ℝ)
    (hp : ∀ n, 0 < x n) (hrec : ∀ n, x n = x (n+1)+(x (n+1))^2)
    (n : ℕ) : 1/x n ≤ 1/x 0+(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := parabolic_reciprocal_step (x n) (x (n+1)) (hp _) (hrec n)
    have h1 : 0 < 1+x (n+1) := by linarith [hp (n+1)]
    have h2 : 1/(1+x (n+1)) ≤ 1 := (div_le_iff₀ h1).2 (by linarith [hp (n+1)])
    rw [Nat.cast_succ]
    linarith

end DecorationAreaBudget
