import QuadraticCriticalTransversality
import QuadraticEscape
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Algebraic necklaces: actual escape phase and a finite-sampling criterion

The necklace polynomial uses the genuine critical orbit. The logarithmic
correction is the actual complex principal logarithm. The metric sampling
theorem is independent of a choice of conformal coordinate; the classical
conformal identification and the circle interpolation are in NOTE.md.
-/
namespace AlgebraicNecklaces

open LoopsQuadraticTransversality
open Filter Topology Polynomial

noncomputable section
set_option maxHeartbeats 800000

def necklacePoly (n : ℕ) : ℤ[X] :=
  orbitPoly (n+1) ^ (2^n) - Polynomial.C ((4:ℤ) ^ (2^n))

theorem necklace_root_iff (c : ℂ) (n : ℕ) :
    Polynomial.aeval c (necklacePoly n) = 0 ↔
      orbit c (n+1) ^ (2^n) = (4:ℂ) ^ (2^n) := by
  simp only [necklacePoly, map_sub, map_pow, orbitPoly_aeval, Polynomial.aeval_C,
    map_pow, map_ofNat, sub_eq_zero]

theorem necklace_monic_degree (n : ℕ) :
    (necklacePoly n).Monic ∧ (necklacePoly n).natDegree = (2^n)^2 := by
  obtain ⟨hm,hd⟩ := orbitPoly_monic_degree n
  have hp := hm.pow (2^n)
  have hdeg : (orbitPoly (n+1) ^ (2^n)).natDegree = (2^n)^2 := by
    rw [hm.natDegree_pow, hd]
    ring
  have hlt : (Polynomial.C ((4:ℤ)^(2^n))).natDegree <
      (orbitPoly (n+1)^(2^n)).natDegree := by
    rw [Polynomial.natDegree_C, hdeg]
    positivity
  unfold necklacePoly
  exact ⟨hp.sub_of_left (Polynomial.degree_lt_degree hlt),
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg⟩

theorem necklace_root_norm (c : ℂ) (n : ℕ)
    (h : Polynomial.aeval c (necklacePoly n) = 0) :
    ‖orbit c (n+1)‖ = 4 := by
  have hp : (2:ℕ)^n ≠ 0 := pow_ne_zero _ (by decide)
  have hfour : ‖(4:ℂ)‖ = (4:ℝ) := by norm_num
  have he : ‖orbit c (n+1)‖^(2^n) = (4:ℝ)^(2^n) := by
    simpa only [norm_pow, hfour] using
      congrArg (fun z : ℂ => ‖z‖) ((necklace_root_iff c n).mp h)
  rcases lt_trichotomy ‖orbit c (n+1)‖ (4:ℝ) with hlt | heq | hgt
  · exfalso
    exact (ne_of_lt (pow_lt_pow_left₀ hlt (norm_nonneg _) hp)) he
  · exact heq
  · exfalso
    exact (ne_of_gt (pow_lt_pow_left₀ hgt (by norm_num) hp)) he

theorem quadratic_lower (c z : ℂ) :
    ‖z‖^2 - ‖c‖ ≤ ‖z^2+c‖ := by
  have h : ‖z‖^2 ≤ ‖z^2+c‖ + ‖c‖ := by
    calc
      ‖z‖^2 = ‖(z^2+c)-c‖ := by rw [add_sub_cancel_right, norm_pow]
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- At all positive times a large parameter is no larger than its orbit. -/
theorem parameter_le_orbit (c : ℂ) (hc : 2 ≤ ‖c‖) (n : ℕ) :
    ‖c‖ ≤ ‖orbit c (n+1)‖ := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have hz : 2 ≤ ‖orbit c (n+1)‖ := hc.trans ih
    have hm := mul_nonneg (norm_nonneg (orbit c (n+1))) (sub_nonneg.mpr hz)
    have hs := quadratic_lower c (orbit c (n+1))
    change ‖c‖ ≤ ‖orbit c (n+1)^2+c‖
    nlinarith only [ih, hm, hs]

theorem parameter_le_of_four (c : ℂ) (n : ℕ)
    (h : 4 ≤ ‖orbit c (n+1)‖) : ‖c‖ ≤ ‖orbit c (n+1)‖ := by
  by_cases hc : 2 ≤ ‖c‖
  · exact parameter_le_orbit c hc n
  · linarith

theorem necklace_parameter_bound (c : ℂ) (n : ℕ)
    (h : Polynomial.aeval c (necklacePoly n) = 0) : ‖c‖ ≤ 4 := by
  have he := necklace_root_norm c n h
  have hh := parameter_le_of_four c n (by rw [he])
  rwa [he] at hh

theorem escape_step_three (c z : ℂ) (hz : 4 ≤ ‖z‖) (hc : ‖c‖ ≤ ‖z‖) :
    3*‖z‖ ≤ ‖z^2+c‖ := by
  have h := quadratic_lower c z
  have hm := mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)
  nlinarith only [h, hm, hc]

theorem escape_tail_four (c : ℂ) (n : ℕ)
    (h : 4 ≤ ‖orbit c (n+1)‖) (k : ℕ) :
    4 ≤ ‖orbit c (n+1+k)‖ ∧ ‖c‖ ≤ ‖orbit c (n+1+k)‖ := by
  induction k with
  | zero => exact ⟨h, parameter_le_of_four c n h⟩
  | succ k ih =>
    have hs := escape_step_three c (orbit c (n+1+k)) ih.1 ih.2
    change 4 ≤ ‖orbit c (n+1+k)^2+c‖ ∧
      ‖c‖ ≤ ‖orbit c (n+1+k)^2+c‖
    constructor <;> linarith only [hs, ih.1, ih.2]

theorem escape_log_argument_bound (c : ℂ) (n : ℕ)
    (h : 4 ≤ ‖orbit c (n+1)‖) (k : ℕ) :
    ‖c / orbit c (n+1+k)^2‖ ≤ 1/4 := by
  obtain ⟨hz,hc⟩ := escape_tail_four c n h k
  rw [norm_div, norm_pow]
  have hzpos : 0 < ‖orbit c (n+1+k)‖ := by linarith
  apply (div_le_iff₀ (pow_pos hzpos 2)).mpr
  have hm := mul_nonneg (norm_nonneg (orbit c (n+1+k))) (sub_nonneg.mpr hz)
  nlinarith only [hm,hc]

def phaseTerm (c : ℂ) (n k : ℕ) : ℂ :=
  Complex.log (1+c/orbit c (n+1+k)^2)

theorem phase_term_bound (c : ℂ) (n : ℕ)
    (h : 4 ≤ ‖orbit c (n+1)‖) (k : ℕ) : ‖phaseTerm c n k‖ ≤ 3/8 := by
  have hb := escape_log_argument_bound c n h k
  have hh := Complex.norm_log_one_add_half_le_self
    (show ‖c / orbit c (n+1+k)^2‖ ≤ 1/2 by linarith)
  unfold phaseTerm
  linarith only [hh,hb]

theorem phase_term_exp (c : ℂ) (n : ℕ)
    (h : 4 ≤ ‖orbit c (n+1)‖) (k : ℕ) :
    Complex.exp (phaseTerm c n k) = 1+c/orbit c (n+1+k)^2 := by
  unfold phaseTerm
  apply Complex.exp_log
  apply Complex.slitPlane_ne_zero
  apply Complex.mem_slitPlane_of_norm_lt_one
  have hb := escape_log_argument_bound c n h k
  linarith

/-- The unnormalized phase correction doubles when the orbit squares. -/
def phaseLedger (ell : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => 2*phaseLedger ell k + ell k

def phaseClock (ell : ℕ → ℂ) (k : ℕ) : ℂ :=
  phaseLedger ell k / (2:ℂ)^k

theorem exponential_ledger (c : ℂ) (n : ℕ) (ell : ℕ → ℂ)
    (hnz : ∀ k, orbit c (n+k) ≠ 0)
    (hell : ∀ k, Complex.exp (ell k) = 1+c/orbit c (n+k)^2) (k : ℕ) :
    orbit c (n+k) = orbit c n ^ (2^k) * Complex.exp (phaseLedger ell k) := by
  induction k with
  | zero => simp [phaseLedger]
  | succ k ih =>
    have hs : orbit c (n+k+1) =
        orbit c (n+k)^2 * Complex.exp (ell k) := by
      rw [orbit, hell]
      field_simp [hnz k] <;> ring
    have hp : (2:ℕ)^(k+1) = (2:ℕ)^k * 2 := by rw [pow_succ]
    rw [Nat.add_succ, hs, ih, phaseLedger, hp, pow_mul, two_mul,
      Complex.exp_add, Complex.exp_add]
    ring

theorem phase_clock_succ (ell : ℕ → ℂ) (k : ℕ) :
    phaseClock ell (k+1) = phaseClock ell k + ell k/(2:ℂ)^(k+1) := by
  simp only [phaseClock, phaseLedger, pow_succ]
  have h : (2:ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h] <;> ring

theorem phase_clock_step (ell : ℕ → ℂ) (B : ℝ)
    (hb : ∀ k, ‖ell k‖ ≤ B) (k : ℕ) :
    ‖phaseClock ell (k+1)-phaseClock ell k‖ ≤ B*QuadraticEscape.weight (k+1) := by
  have he : phaseClock ell (k+1)-phaseClock ell k = ell k/(2:ℂ)^(k+1) := by
    rw [phase_clock_succ]
    ring
  rw [he,norm_div,norm_pow]
  have htwo : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [htwo]
  calc
    ‖ell k‖/(2:ℝ)^(k+1) ≤ B/(2:ℝ)^(k+1) :=
      div_le_div_of_nonneg_right (hb k) (by positivity)
    _ = B*QuadraticEscape.weight (k+1) := by
      simp [QuadraticEscape.weight, one_div, inv_pow, div_eq_mul_inv]

theorem phase_clock_tail (ell : ℕ → ℂ) (B : ℝ)
    (hb : ∀ k, ‖ell k‖ ≤ B) (m k : ℕ) :
    ‖phaseClock ell (m+k)-phaseClock ell m‖ ≤
      B*(QuadraticEscape.weight m-QuadraticEscape.weight (m+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ]
    calc
      ‖phaseClock ell (m+k+1)-phaseClock ell m‖ =
          ‖(phaseClock ell (m+k+1)-phaseClock ell (m+k))+
            (phaseClock ell (m+k)-phaseClock ell m)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ B*QuadraticEscape.weight (m+k+1)+
          B*(QuadraticEscape.weight m-QuadraticEscape.weight (m+k)) :=
        add_le_add (phase_clock_step ell B hb (m+k)) ih
      _ = _ := by rw [QuadraticEscape.weight_succ]; ring

theorem phase_clock_limit (ell : ℕ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ k, ‖ell k‖ ≤ B) :
    ∃ L : ℂ, Tendsto (phaseClock ell) atTop (𝓝 L) ∧
      ∀ m, ‖L-phaseClock ell m‖ ≤ B*QuadraticEscape.weight m := by
  have hC : CauchySeq (phaseClock ell) := by
    apply cauchySeq_of_le_tendsto_0' (fun n => B*QuadraticEscape.weight n)
    · intro n m hnm
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [dist_comm,dist_eq_norm]
      exact (phase_clock_tail ell B hb n k).trans (by
        have hh := mul_nonneg hB (QuadraticEscape.weight_pos (n+k)).le
        nlinarith only [hh])
    · simpa using (tendsto_const_nhds (x := B)).mul QuadraticEscape.weight_tendsto
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨L,hL,?_⟩
  intro m
  have ht : Tendsto (fun j => ‖phaseClock ell j-phaseClock ell m‖)
      atTop (𝓝 ‖L-phaseClock ell m‖) := (hL.sub tendsto_const_nhds).norm
  apply le_of_tendsto ht
  apply eventually_atTop.mpr
  refine ⟨m,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (phase_clock_tail ell B hb m k).trans (by
    have hh := mul_nonneg hB (QuadraticEscape.weight_pos (m+k)).le
    nlinarith only [hh])

/-- An actual escaped parameter has a convergent complex phase correction,
with an explicit uniform error at every further orbit time. -/
theorem actual_phase_correction (c : ℂ) (n : ℕ)
    (h : 4 ≤ ‖orbit c (n+1)‖) :
    ∃ L : ℂ, Tendsto (phaseClock (phaseTerm c n)) atTop (𝓝 L) ∧
      ‖L‖ ≤ 3/8 ∧
      (∀ m, ‖L-phaseClock (phaseTerm c n) m‖ ≤ (3/8)*QuadraticEscape.weight m) ∧
      (∀ k, orbit c (n+1+k) =
        orbit c (n+1)^(2^k) * Complex.exp (phaseLedger (phaseTerm c n) k)) := by
  obtain ⟨L,hL,ht⟩ :=
    phase_clock_limit (phaseTerm c n) (3/8) (by norm_num) (phase_term_bound c n h)
  have hb := ht 0
  have hb' : ‖L‖ ≤ 3/8 := by
    simpa [phaseClock,phaseLedger,QuadraticEscape.weight] using hb
  refine ⟨L,hL,hb',ht,?_⟩
  intro k
  apply exponential_ledger
  · intro k
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (escape_tail_four c n h k).1)
  · exact phase_term_exp c n h

/-- The inner and outer powers of a radius 1/(4d) collar are controlled
uniformly in the polynomial degree. -/
theorem bernoulli_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    1-(d:ℝ)*x ≤ (1-x)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ]
    have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have hh := mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (sq_nonneg x)
    nlinarith only [hm,hh]

theorem collar_power_bounds (d : ℕ) (hd : 0 < d) :
    (3/4:ℝ) ≤ (1-1/(4*(d:ℝ)))^d ∧
      (1+1/(4*(d:ℝ)))^d ≤ 4/3 := by
  let x : ℝ := 1/(4*(d:ℝ))
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity : 0 < 4*(d:ℝ))).mpr
    linarith
  have he : (d:ℝ)*x = 1/4 := by
    dsimp [x]
    have hne : (d:ℝ) ≠ 0 := by linarith
    field_simp [hne] <;> ring
  have hlo := bernoulli_lower x hx hx1 d
  rw [he] at hlo
  have hlo' : (3/4:ℝ) ≤ (1-x)^d := by linarith
  have hbase : (1+x)*(1-x) ≤ 1 := by nlinarith only [sq_nonneg x]
  have hbase0 : 0 ≤ (1+x)*(1-x) := mul_nonneg (by linarith) (sub_nonneg.mpr hx1)
  have hp : (1+x)^d*(1-x)^d ≤ 1 := by
    rw [← mul_pow]
    simpa using pow_le_pow_left₀ hbase0 hbase d
  have hm := mul_le_mul_of_nonneg_left hlo' (pow_nonneg (by linarith : 0 ≤ 1+x) d)
  change (3/4:ℝ) ≤ (1-x)^d ∧ (1+x)^d ≤ 4/3
  exact ⟨hlo',by nlinarith only [hm,hp]⟩

section Sampling

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The relation permits either comparisons within one level or between levels. -/
def TailModulus (F : ℕ → X → Y) (scope : ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ m ≥ N, scope n m → ∀ x y,
      dist x y < δ → dist (F n x) (F m y) < ε

def GridModulus (F : ℕ → X → Y) (G : ℕ → Set X)
    (scope : ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ m ≥ N, scope n m → ∀ x ∈ G n, ∀ y ∈ G m,
      dist x y < δ → dist (F n x) (F m y) < ε

def VanishingMesh (F : ℕ → X → Y) (G : ℕ → Set X) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ N : ℕ, ∀ n ≥ N, ∀ x,
    ∃ a ∈ G n, dist x a < t ∧ dist (F n x) (F n a) < t

/-- Explicit input and output interpolation are both needed. A dense grid
alone is not sufficient when the polynomial degrees grow. -/
theorem grid_iff_tail (F : ℕ → X → Y) (G : ℕ → Set X)
    (scope : ℕ → ℕ → Prop) (hmesh : VanishingMesh F G) :
    GridModulus F G scope ↔ TailModulus F scope := by
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,N,hN⟩ := h (ε/3) (by linarith)
    let t : ℝ := min (δ/3) (ε/3)
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    obtain ⟨M,hM⟩ := hmesh t ht
    refine ⟨δ/3,by linarith,max N M,?_⟩
    intro n hn m hm hs x y hxy
    obtain ⟨a,ha,hxa,hfa⟩ := hM n ((le_max_right N M).trans hn) x
    obtain ⟨b,hb,hyb,hfb⟩ := hM m ((le_max_right N M).trans hm) y
    have hax : dist a x < δ/3 := by
      rw [dist_comm]
      exact hxa.trans_le (min_le_left _ _)
    have hyb' : dist y b < δ/3 := hyb.trans_le (min_le_left _ _)
    have hab : dist a b < δ := by
      linarith only [hax,hyb',hxy,dist_triangle a x b,dist_triangle x y b]
    have hmid := hN n ((le_max_left N M).trans hn) m ((le_max_left N M).trans hm)
      hs a ha b hb hab
    have hleft : dist (F n x) (F n a) < ε/3 := hfa.trans_le (min_le_right _ _)
    have hright : dist (F m b) (F m y) < ε/3 := by
      rw [dist_comm]
      exact hfb.trans_le (min_le_right _ _)
    linarith only [hleft,hmid,hright,dist_triangle (F n x) (F n a) (F m y),
      dist_triangle (F n a) (F m b) (F m y)]
  · intro h ε hε
    obtain ⟨δ,hδ,N,hN⟩ := h ε hε
    exact ⟨δ,hδ,N,fun n hn m hm hs x _ y _ hxy => hN n hn m hm hs x y hxy⟩

def UniformLimit (F : ℕ → X → Y) (g : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, dist (F n x) (g x) < ε

theorem uniform_limit_tail (F : ℕ → X → Y) (g : X → Y)
    (hg : UniformLimit F g) (hu : UniformContinuous g) :
    TailModulus F (fun _ _ => True) := by
  intro ε hε
  obtain ⟨δ,hδ,hδg⟩ := Metric.uniformContinuous_iff.mp hu (ε/3) (by linarith)
  obtain ⟨N,hN⟩ := hg (ε/3) (by linarith)
  refine ⟨δ,hδ,N,?_⟩
  intro n hn m hm _ x y hxy
  have h1 := hN n hn x
  have h2 := hδg hxy
  have h3 := hN m hm y
  rw [dist_comm] at h3
  linarith only [h1,h2,h3,dist_triangle (F n x) (g x) (F m y),
    dist_triangle (g x) (g y) (F m y)]

theorem tail_modulus_limit [CompleteSpace Y] (F : ℕ → X → Y)
    (h : TailModulus F (fun _ _ => True)) :
    ∃ g : X → Y, UniformLimit F g ∧ UniformContinuous g := by
  have hseq (x : X) : ∃ z : Y, Tendsto (fun n => F n x) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,N,hN⟩ := h ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn trivial x x (by simpa using hδ)⟩
  choose g hg using hseq
  have hconv : UniformLimit F g := by
    intro ε hε
    obtain ⟨δ,hδ,N,hN⟩ := h (ε/2) (by linarith)
    refine ⟨N,?_⟩
    intro n hn x
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (hg x) (ε/2) (by linarith)
    have h1 := hN n hn (max N M) (le_max_left _ _) trivial x x (by simpa using hδ)
    have h2 := hM (max N M) (le_max_right _ _)
    linarith only [h1,h2,dist_triangle (F n x) (F (max N M) x) (g x)]
  refine ⟨g,hconv,?_⟩
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,N,hN⟩ := h (ε/3) (by linarith)
  obtain ⟨M,hM⟩ := hconv (ε/3) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  let n := max N M
  have h1 := hM n (le_max_right N M) x
  have h2 := hN n (le_max_left N M) n (le_max_left N M) trivial x y hxy
  have h3 := hM n (le_max_right N M) y
  rw [dist_comm] at h1
  linarith only [h1,h2,h3,dist_triangle (g x) (F n x) (g y),
    dist_triangle (F n x) (F n y) (g y)]

theorem grid_limit_iff [CompleteSpace Y] (F : ℕ → X → Y) (G : ℕ → Set X)
    (hmesh : VanishingMesh F G) :
    GridModulus F G (fun _ _ => True) ↔
      ∃ g : X → Y, UniformLimit F g ∧ UniformContinuous g := by
  constructor
  · intro h
    exact tail_modulus_limit F ((grid_iff_tail F G _ hmesh).mp h)
  · rintro ⟨g,hg,hu⟩
    exact (grid_iff_tail F G _ hmesh).mpr (uniform_limit_tail F g hg hu)

/-- A bounded needle defeats the adjacent-sample-only test, even on a
quadratically oversampled mesh. -/
def needle (d : ℕ) (x : ℝ) : ℝ := min 1 ((d:ℝ)*x)

theorem needle_short_pair (d : ℕ) (hd : 0 < d) :
    needle d 0 = 0 ∧ needle d (1/(d:ℝ)) = 1 := by
  have hne : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  constructor
  · simp [needle]
  · unfold needle
    rw [show (d:ℝ)*(1/(d:ℝ)) = 1 by field_simp [hne], min_self]

theorem needle_adjacent (d j : ℕ) (hd : 0 < d) :
    |needle d (((j:ℝ)+1)/(d:ℝ)^2)-needle d ((j:ℝ)/(d:ℝ)^2)| ≤ 1/(d:ℝ) := by
  have hpos : 0 < (d:ℝ) := by exact_mod_cast hd
  have hne : (d:ℝ) ≠ 0 := hpos.ne'
  have hleft : (d:ℝ)*(j:ℝ)/(d:ℝ)^2 = (j:ℝ)/(d:ℝ) := by
    field_simp [hne] <;> ring
  have hright : (d:ℝ)*((j:ℝ)+1)/(d:ℝ)^2 = ((j:ℝ)+1)/(d:ℝ) := by
    field_simp [hne] <;> ring
  have hle : (j:ℝ)/(d:ℝ) ≤ ((j:ℝ)+1)/(d:ℝ) := by gcongr <;> linarith
  have he : ((j:ℝ)+1)/(d:ℝ)-(j:ℝ)/(d:ℝ) = 1/(d:ℝ) := by ring
  unfold needle
  rw [← mul_div_assoc,← mul_div_assoc,hright,hleft]
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min le_rfl hle))]
  by_cases ha : ((j:ℝ)+1)/(d:ℝ) ≤ 1
  · rw [min_eq_right ha,min_eq_right (hle.trans ha),he]
  · rw [min_eq_left (le_of_not_ge ha)]
    by_cases hb : (j:ℝ)/(d:ℝ) ≤ 1
    · rw [min_eq_right hb]
      linarith
    · rw [min_eq_left (le_of_not_ge hb)]
      have h : 0 ≤ 1/(d:ℝ) := by positivity
      simpa using h

end Sampling
end
end AlgebraicNecklaces
