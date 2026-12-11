import QuadraticExtremalMultiplier
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Phase-locked escape shells

Actual finite orbit estimates and the raw phase alias obstruction.
The relational completion theorems below retain the exact hypotheses
needed to identify finite polynomial phase graphs with exterior coordinates.
The global normalized-root and prime-end identification is a written
analytic argument in the accompanying packet, not a kernel claim here.
-/

namespace PhaseLockedEscapeShells
open QuadraticEscape Filter Set
open scoped Topology

noncomputable section

/-- Critical-value clock: P₀(c)=c. -/
def P (n : ℕ) (c : ℂ) : ℂ := orbit c n c

theorem P_succ (n : ℕ) (c : ℂ) : P (n+1) c = (P n c)^2+c := rfl

/-- Escape at radius four persists and outruns the parameter modulus. -/
theorem exterior_step (c z : ℂ) (hc : ‖c‖ ≤ ‖z‖) (hz : 4 ≤ ‖z‖) :
    3*‖z‖ ≤ ‖z^2+c‖ ∧ ‖c‖ ≤ ‖z^2+c‖ ∧ 4 ≤ ‖z^2+c‖ := by
  have hl := norm_step_lower c z
  have hm := mul_nonneg (show 0 ≤ ‖z‖-4 by linarith) (norm_nonneg z)
  have h : 3*‖z‖ ≤ ‖z^2+c‖ := by nlinarith only [hl,hc,hm]
  exact ⟨h, by linarith, by linarith⟩

theorem exterior_forever (c : ℂ) (n : ℕ)
    (hc : ‖c‖ ≤ ‖P n c‖) (hz : 4 ≤ ‖P n c‖) (k : ℕ) :
    ‖c‖ ≤ ‖P (n+k) c‖ ∧ 4 ≤ ‖P (n+k) c‖ := by
  induction k with
  | zero => simpa using And.intro hc hz
  | succ k ih =>
    rw [Nat.add_succ, P_succ]
    exact (exterior_step c (P (n+k) c) ih.1 ih.2).2

theorem parameter_le_at_escape (c : ℂ) (n : ℕ) (h : 4 ≤ ‖P n c‖) :
    ‖c‖ ≤ ‖P n c‖ := by
  by_cases hc : ‖c‖ ≤ 4
  · exact hc.trans h
  · have h0 : 4 ≤ ‖c‖ := le_of_lt (lt_of_not_ge hc)
    simpa [P, orbit] using
      (exterior_forever c 0 (by simp [P, orbit]) (by simpa [P, orbit] using h0) n).1

/-- The argument of the logarithmic correction is genuinely small on
every escaped orbit, with no bounded-parameter hypothesis. -/
theorem defect_le_quarter (c : ℂ) (n : ℕ) (h : 4 ≤ ‖P n c‖) :
    ‖c/(P n c)^2‖ ≤ 1/4 := by
  have hp : 0 < ‖P n c‖ := by linarith
  rw [norm_div, norm_pow]
  apply (div_le_iff₀ (pow_pos hp 2)).2
  have hm := mul_nonneg (show 0 ≤ ‖P n c‖-4 by linarith) hp.le
  nlinarith only [parameter_le_at_escape c n h, hm]

def correction (c : ℂ) (n : ℕ) : ℂ :=
  weight (n+1) • Complex.log (1+c/(P n c)^2)

theorem correction_bound (c : ℂ) (n : ℕ) (h : 4 ≤ ‖P n c‖) :
    ‖correction c n‖ ≤ weight (n+1)*(3/8) := by
  have hd := defect_le_quarter c n h
  have hl := Complex.norm_log_one_add_half_le_self
    (z := c/(P n c)^2) (by linarith : ‖c/(P n c)^2‖ ≤ 1/2)
  unfold correction
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos (n+1))]
  exact mul_le_mul_of_nonneg_left (by linarith) (weight_pos (n+1)).le

def logTail (c : ℂ) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | k+1 => logTail c n k + correction c (n+k)

theorem logTail_add (c : ℂ) (n k l : ℕ) :
    logTail c n (k+l) = logTail c n k + logTail c (n+k) l := by
  induction l with
  | zero => simp [logTail]
  | succ l ih =>
    change logTail c n (k+l) + correction c (n+(k+l)) =
      logTail c n k + (logTail c (n+k) l + correction c ((n+k)+l))
    rw [ih, Nat.add_assoc n k l, add_assoc]

/-- Finite complex, not merely radial, logarithmic error budget. -/
theorem logTail_bound (c : ℂ) (n : ℕ) (h : 4 ≤ ‖P n c‖) (k : ℕ) :
    ‖logTail c n k‖ ≤ (weight n-weight (n+k))*(3/8) := by
  induction k with
  | zero => simp [logTail]
  | succ k ih =>
    have hk := (exterior_forever c n (parameter_le_at_escape c n h) h k).2
    calc
      ‖logTail c n (k+1)‖ ≤ ‖logTail c n k‖+‖correction c (n+k)‖ :=
        norm_add_le _ _
      _ ≤ (weight n-weight (n+k))*(3/8)+weight (n+k+1)*(3/8) :=
        add_le_add ih (correction_bound c (n+k) hk)
      _ = (weight n-weight (n+(k+1)))*(3/8) := by
        have he : n+(k+1) = (n+k)+1 := by omega
        rw [he, weight_succ (n+k)]; ring

theorem logTail_cauchy (c : ℂ) (n : ℕ) (h : 4 ≤ ‖P n c‖) :
    CauchySeq (logTail c n) := by
  apply cauchySeq_of_le_tendsto_0' (fun k => weight (n+k)*(3/8))
  · intro i j hij
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [dist_comm, dist_eq_norm, logTail_add]
    have he : logTail c n i + logTail c (n+i) l - logTail c n i =
        logTail c (n+i) l := by abel
    rw [he]
    have hi := (exterior_forever c n (parameter_le_at_escape c n h) h i).2
    exact (logTail_bound c (n+i) hi l).trans
      (by nlinarith only [(weight_pos (n+i+l)).le])
  · have ht : Tendsto (fun k : ℕ => weight (n+k)) atTop (𝓝 0) := by
      simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).2 weight_tendsto
    simpa using ht.mul (tendsto_const_nhds (x := (3/8 : ℝ)))

theorem logTail_limit (c : ℂ) (n : ℕ) (h : 4 ≤ ‖P n c‖) :
    ∃ L : ℂ, Tendsto (logTail c n) atTop (𝓝 L) ∧ ‖L‖ ≤ weight n*(3/8) := by
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (logTail_cauchy c n h)
  refine ⟨L,hL,le_of_tendsto hL.norm (Eventually.of_forall ?_)⟩
  intro k
  exact (logTail_bound c n h k).trans (by nlinarith only [(weight_pos (n+k)).le])

/-- Every escaping parameter in the radius-four disk has a finite first
escape shell. Its upper radius twenty follows from the preceding iterate. -/
theorem first_escape_shell (c : ℂ) (hc : ‖c‖ ≤ 4)
    (he : 0 < parameterEscape c) :
    ∃ n : ℕ, 4 ≤ ‖P n c‖ ∧ ‖P n c‖ ≤ 20 ∧ ∀ j < n, ‖P j c‖ < 4 := by
  have hex : ∃ n : ℕ, 4 ≤ ‖P n c‖ := by
    by_contra hn
    push Not at hn
    have hz : escape c c = 0 :=
      (escape_zero_iff_bounded c c).2 ⟨4, fun j => (hn j).le⟩
    exact (ne_of_gt he) hz
  let n := Nat.find hex
  have hn : 4 ≤ ‖P n c‖ := Nat.find_spec hex
  have hmin : ∀ j < n, ‖P j c‖ < 4 := by
    intro j hj
    by_contra h
    exact (not_le_of_gt hj) (Nat.find_min' hex (le_of_not_gt h))
  refine ⟨n,hn,?_,hmin⟩
  cases hn0 : n with
  | zero => simpa [hn0,P,orbit] using hc.trans (by norm_num : (4:ℝ) ≤ 20)
  | succ k =>
    have hk := hmin k (by omega)
    rw [P_succ]
    calc
      ‖(P k c)^2+c‖ ≤ ‖(P k c)^2‖+‖c‖ := norm_add_le _ _
      _ = ‖P k c‖^2+‖c‖ := by rw [norm_pow]
      _ ≤ 20 := by
        have hs := pow_le_pow_left₀ (norm_nonneg (P k c)) hk.le 2
        linarith

theorem shell_escapes (c : ℂ) (n : ℕ) (h : 4 ≤ ‖P n c‖) :
    0 < parameterEscape c := by
  apply (escape_pos_iff_crossing c c).2
  refine ⟨n+1,?_⟩
  have hc := parameter_le_at_escape c n h
  have hs := (exterior_step c (P n c) hc h).1
  change 1+‖c‖ < ‖P (n+1) c‖
  rw [P_succ]
  linarith

/-- Raw real-algebraic relation: all root sheets, not a normalized graph. -/
def RawShell (n : ℕ) (u c : ℂ) : Prop :=
  ‖u‖ = 1 ∧ ∃ r : ℝ, 4 ≤ r ∧ r ≤ 20 ∧ P n c = (r : ℂ)*u^(2^n : ℕ)

def realP : ℕ → ℝ → ℝ
  | 0, c => c
  | n+1, c => (realP n c)^2+c

theorem realP_cast (n : ℕ) (c : ℝ) : (realP n c : ℂ) = P n (c : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [realP, P_succ, Complex.ofReal_add, Complex.ofReal_pow, ih]

theorem realP_continuous (n : ℕ) : Continuous (realP n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    change Continuous (fun c : ℝ => (realP n c)^2+c)
    exact (ih.pow 2).add continuous_id

private theorem quarter_bound (n : ℕ) : 0 ≤ realP n (1/4) ∧ realP n (1/4) ≤ 1/2 := by
  induction n with
  | zero => norm_num [realP]
  | succ n ih =>
    simp only [realP]
    have hs := pow_le_pow_left₀ ih.1 ih.2 2
    constructor <;> nlinarith [sq_nonneg (realP n (1/4))]

private theorem positive_four_bound (n : ℕ) : 4 ≤ realP n 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [realP]
    nlinarith [sq_nonneg (realP n 4)]

private theorem negative_four_bound (n : ℕ) : 4 ≤ realP (n+1) (-4) := by
  induction n with
  | zero => norm_num [realP]
  | succ n ih =>
    change 4 ≤ (realP (n+1) (-4))^2-4
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) ih 2
    linarith

private theorem negative_two_value (n : ℕ) : realP (n+1) (-2) = 2 := by
  induction n with
  | zero => norm_num [realP]
  | succ n ih =>
    change (realP (n+1) (-2))^2-2 = 2
    rw [ih]
    norm_num

/-- Every positive depth has a spurious raw phase collision of separation
strictly greater than 9/4, on the positive and negative real axes.
This is an actual polynomial statement at all depths. -/
theorem raw_alias_all_depths (n : ℕ) :
    ∃ a b : ℝ, 1/4 < a ∧ b < -2 ∧
      RawShell (n+1) 1 (a : ℂ) ∧ RawShell (n+1) 1 (b : ℂ) ∧
      (9/4 : ℝ) < a-b := by
  have ha' : (4:ℝ) ∈ Icc (realP (n+1) (1/4)) (realP (n+1) 4) :=
    ⟨by linarith [(quarter_bound (n+1)).2],positive_four_bound (n+1)⟩
  obtain ⟨a,ha,hea⟩ := intermediate_value_Icc
    (by norm_num : (1/4:ℝ) ≤ 4) (realP_continuous (n+1)).continuousOn ha'
  have hb' : (4:ℝ) ∈ Icc (realP (n+1) (-2)) (realP (n+1) (-4)) :=
    ⟨by rw [negative_two_value]; norm_num,negative_four_bound n⟩
  obtain ⟨b,hb,heb⟩ := intermediate_value_Icc'
    (by norm_num : (-4:ℝ) ≤ -2) (realP_continuous (n+1)).continuousOn hb'
  have hap : 1/4 < a := by
    by_contra h
    have he : a = 1/4 := le_antisymm (le_of_not_gt h) ha.1
    rw [he] at hea
    linarith [(quarter_bound (n+1)).2]
  have hbn : b < -2 := by
    by_contra h
    have he : b = -2 := le_antisymm hb.2 (le_of_not_gt h)
    rw [he,negative_two_value] at heb
    norm_num at heb
  have hca : P (n+1) (a : ℂ) = 4 := by rw [← realP_cast,hea]; norm_num
  have hcb : P (n+1) (b : ℂ) = 4 := by rw [← realP_cast,heb]; norm_num
  refine ⟨a,b,hap,hbn,?_,?_,by linarith⟩
  · exact ⟨norm_one,4,by norm_num,by norm_num,by simpa using hca⟩
  · exact ⟨norm_one,4,by norm_num,by norm_num,by simpa using hcb⟩

section Relational
variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]

/-- Finite shell observations Q n a x use an approximate angular label a. -/
def TailCauchy (Q : ℕ → A → B → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ a b : A, ∀ x y : B,
      Q n a x → Q m b y → dist a b < δ → dist x y < ε

/-- A Cauchy criterion for a complete near-boundary collar, in both height
and angle, not just pointwise convergence along a single ray. -/
def CollarCauchy (F : A → ℝ → B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t δ : ℝ, 0 < t ∧ 0 < δ ∧
    ∀ a b : A, ∀ r s : ℝ, 0 < r → r < t → 0 < s → s < t →
      dist a b < δ → dist (F a r) (F b s) < ε

def Shadow (Q : ℕ → A → B → Prop) (F : A → ℝ → B) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : A, ∀ x : B,
    Q n a x → ∃ b : A, ∃ t : ℝ, 0 < t ∧ t < η ∧ dist a b < η ∧ x = F b t

def Covers (Q : ℕ → A → B → Prop) (F : A → ℝ → B) : Prop :=
  ∀ N : ℕ, ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧
    ∀ a : A, ∀ s : ℝ, 0 < s → s < t →
      ∃ n : ℕ, N ≤ n ∧ ∃ b : A, Q n b (F a s) ∧ dist b a < η

private theorem three_links {a b c d : A} {δ : ℝ}
    (h1 : dist a b < δ/3) (h2 : dist b c < δ/3) (h3 : dist d c < δ/3) :
    dist a d < δ := by
  have ht := dist_triangle a b c
  have hu := dist_triangle a c d
  rw [dist_comm c d] at hu
  linarith

/-- A vanishing-error, cofinal physical observation is equivalent to the
full collar Cauchy test. Neither direction assumes continuity at the rim. -/
theorem tail_iff_collar (Q : ℕ → A → B → Prop) (F : A → ℝ → B)
    (hshadow : Shadow Q F) (hcover : Covers Q F) :
    TailCauchy Q ↔ CollarCauchy F := by
  constructor
  · intro h ε hε
    obtain ⟨N,δ,hδ,hN⟩ := h ε hε
    have hδ3 : 0 < δ/3 := by linarith
    obtain ⟨t,ht,hcov⟩ := hcover N (δ/3) hδ3
    refine ⟨t,δ/3,ht,hδ3,?_⟩
    intro a b r s hr hrt hs hst hab
    obtain ⟨n,hn,p,hp,hpa⟩ := hcov a r hr hrt
    obtain ⟨m,hm,q,hq,hqb⟩ := hcov b s hs hst
    exact hN n m hn hm p q _ _ hp hq (three_links hpa hab hqb)
  · intro h ε hε
    obtain ⟨t,δ,ht,hδ,hnear⟩ := h ε hε
    have hδ3 : 0 < δ/3 := by linarith
    obtain ⟨N,hN⟩ := hshadow (min t (δ/3)) (lt_min ht hδ3)
    refine ⟨N,δ/3,hδ3,?_⟩
    intro n m hn hm a b x y hx hy hab
    obtain ⟨p,r,hr,hrt,hpa,rfl⟩ := hN n hn a x hx
    obtain ⟨q,s,hs,hst,hqb,rfl⟩ := hN m hm b y hy
    have hp : dist p a < δ/3 := by rw [dist_comm]; exact hpa.trans_le (min_le_right _ _)
    have hq : dist q b < δ/3 := by rw [dist_comm]; exact hqb.trans_le (min_le_right _ _)
    exact hnear p q r s hr (hrt.trans_le (min_le_left _ _)) hs
      (hst.trans_le (min_le_left _ _)) (three_links hp hab hq)

/-- Cluster membership defined by angular and physical neighborhoods. -/
def ShellImpression (Q : ℕ → A → B → Prop) (a : A) (x : B) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ b : A, ∃ y : B,
    Q n b y ∧ dist b a < δ ∧ dist y x < δ

def CollarImpression (F : A → ℝ → B) (a : A) (x : B) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ b : A, ∃ t : ℝ,
    0 < t ∧ t < δ ∧ dist b a < δ ∧ dist (F b t) x < δ

/-- Equality of pointwise impressions, including non-singleton ones. -/
theorem impression_iff (Q : ℕ → A → B → Prop) (F : A → ℝ → B)
    (hshadow : Shadow Q F) (hcover : Covers Q F) (a : A) (x : B) :
    ShellImpression Q a x ↔ CollarImpression F a x := by
  constructor
  · intro h δ hδ
    have hh : 0 < δ/2 := by linarith
    obtain ⟨N,hN⟩ := hshadow (δ/2) hh
    obtain ⟨n,hn,b,y,hy,hba,hyx⟩ := h (δ/2) hh N
    obtain ⟨p,t,ht,htt,hbp,rfl⟩ := hN n hn b y hy
    refine ⟨p,t,ht,by linarith,?_,by linarith⟩
    have htri := dist_triangle p b a
    rw [dist_comm p b] at htri
    linarith
  · intro h δ hδ N
    have hh : 0 < δ/2 := by linarith
    obtain ⟨s,hs,hcov⟩ := hcover N (δ/2) hh
    obtain ⟨b,t,ht,htt,hba,hyx⟩ := h (min s (δ/2)) (lt_min hs hh)
    obtain ⟨n,hn,p,hp,hpb⟩ := hcov b t ht (htt.trans_le (min_le_left _ _))
    have hba' := hba.trans_le (min_le_right s (δ/2))
    refine ⟨n,hn,p,F b t,hp,?_,?_⟩
    · linarith [dist_triangle p b a]
    · have := hyx.trans_le (min_le_right s (δ/2)); linarith

/-- Every positive-radius pair test bounds the separation of two limiting
points in one impression. The strict finite predicate yields a weak
limiting bound, rather than a falsely strict inequality. -/
theorem impression_pair_bound (Q : ℕ → A → B → Prop) (a : A) (x y : B)
    (hx : ShellImpression Q a x) (hy : ShellImpression Q a y)
    (N : ℕ) (δ R : ℝ) (hδ : 0 < δ)
    (h : ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ b c : A, ∀ p q : B,
      Q n b p → Q m c q → dist b c < δ → dist p q ≤ R) :
    dist x y ≤ R := by
  by_contra hn
  have hg : 0 < dist x y-R := sub_pos.mpr (lt_of_not_ge hn)
  let e := min (δ/3) ((dist x y-R)/3)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  obtain ⟨n,hn,b,p,hp,hba,hpx⟩ := hx e he N
  obtain ⟨m,hm,c,q,hq,hca,hqy⟩ := hy e he N
  have eδ : e ≤ δ/3 := min_le_left _ _
  have eg : e ≤ (dist x y-R)/3 := min_le_right _ _
  have hd : dist b c < δ := by
    have ht := dist_triangle b a c
    rw [dist_comm a c] at ht
    linarith
  have hpq := h n m hn hm b c p q hp hq hd
  have ht := dist_triangle x p q
  have hu := dist_triangle x q y
  rw [dist_comm x p] at ht
  linarith

end Relational

section CompactCollision
variable {A B : Type*} [MetricSpace A] [MetricSpace B]
  [CompactSpace A] [CompactSpace B]

/-- All depths admit two almost phase-equal observations whose separation
approaches or exceeds R. The slack permits thresholds at an unattained
supremum over the unbounded depth indices. -/
def PersistentCollision (Q : ℕ → A → B → Prop) (R : ℝ) : Prop :=
  ∀ N : ℕ, ∃ (n m : ℕ) (a b : A) (x y : B),
    N ≤ n ∧ N ≤ m ∧ Q n a x ∧ Q m b y ∧
    dist a b ≤ weight N ∧ R-weight N ≤ dist x y

/-- The quantitative compactness principle: persistent collisions at
threshold R are equivalent to two points at distance at least R in
one impression. No boundary extension or singleton assumption. -/
theorem persistent_collision_iff_impression
    (Q : ℕ → A → B → Prop) (R : ℝ) :
    PersistentCollision Q R ↔
      ∃ (a : A) (x y : B), ShellImpression Q a x ∧
        ShellImpression Q a y ∧ R ≤ dist x y := by
  classical
  constructor
  · intro h
    unfold PersistentCollision at h
    choose n m a b x y hN using h
    let z : ℕ → A × A × B × B := fun k => (a k,b k,x k,y k)
    obtain ⟨w,σ,hσ,hlim⟩ := CompactSpace.tendsto_subseq z
    have hpa : Continuous (fun p : A × A × B × B => p.1) := continuous_fst
    have hpb : Continuous (fun p : A × A × B × B => p.2.1) :=
      continuous_fst.comp continuous_snd
    have hpx : Continuous (fun p : A × A × B × B => p.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hpy : Continuous (fun p : A × A × B × B => p.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have ha := (hpa.tendsto w).comp hlim
    have hb := (hpb.tendsto w).comp hlim
    have hx := (hpx.tendsto w).comp hlim
    have hy := (hpy.tendsto w).comp hlim
    change Tendsto (fun k => a (σ k)) atTop (𝓝 w.1) at ha
    change Tendsto (fun k => b (σ k)) atTop (𝓝 w.2.1) at hb
    change Tendsto (fun k => x (σ k)) atTop (𝓝 w.2.2.1) at hx
    change Tendsto (fun k => y (σ k)) atTop (𝓝 w.2.2.2) at hy
    have hw : Tendsto (fun k => weight (σ k)) atTop (𝓝 0) :=
      weight_tendsto.comp hσ.tendsto_atTop
    have hz : dist w.1 w.2.1 ≤ 0 :=
      le_of_tendsto_of_tendsto' (ha.dist hb) hw
        (fun k => (hN (σ k)).2.2.2.2.1)
    have he : w.1 = w.2.1 := dist_eq_zero.mp (le_antisymm hz dist_nonneg)
    have hlow : Tendsto (fun k => R-weight (σ k)) atTop (𝓝 R) := by
      simpa using (tendsto_const_nhds (x := R)).sub hw
    have hsep : R ≤ dist w.2.2.1 w.2.2.2 :=
      le_of_tendsto_of_tendsto' hlow (hx.dist hy)
        (fun k => (hN (σ k)).2.2.2.2.2)
    refine ⟨w.1,w.2.2.1,w.2.2.2,?_,?_,hsep⟩
    · intro δ hδ N
      obtain ⟨i,hi⟩ := Metric.tendsto_atTop.mp ha δ hδ
      obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp hx δ hδ
      let k := max N (max i j)
      have hk : k ≤ σ k := hσ.id_le k
      have hNk : N ≤ σ k := (le_max_left N (max i j)).trans hk
      exact ⟨n (σ k),hNk.trans (hN (σ k)).1,a (σ k),x (σ k),
        (hN (σ k)).2.2.1,hi k (by dsimp [k]; omega),
        hj k (by dsimp [k]; omega)⟩
    · rw [he]
      intro δ hδ N
      obtain ⟨i,hi⟩ := Metric.tendsto_atTop.mp hb δ hδ
      obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp hy δ hδ
      let k := max N (max i j)
      have hk : k ≤ σ k := hσ.id_le k
      have hNk : N ≤ σ k := (le_max_left N (max i j)).trans hk
      exact ⟨m (σ k),hNk.trans (hN (σ k)).2.1,b (σ k),y (σ k),
        (hN (σ k)).2.2.2.1,hi k (by dsimp [k]; omega),
        hj k (by dsimp [k]; omega)⟩
  · rintro ⟨a,x,y,hx,hy,hsep⟩
    intro N
    have hh : 0 < weight N / 3 := by linarith [weight_pos N]
    obtain ⟨n,hn,b,p,hp,hba,hpx⟩ := hx (weight N/3) hh N
    obtain ⟨m,hm,c,q,hq,hca,hqy⟩ := hy (weight N/3) hh N
    refine ⟨n,m,b,c,p,q,hn,hm,hp,hq,?_,?_⟩
    · have ht := dist_triangle b a c
      rw [dist_comm a c] at ht
      linarith [weight_pos N]
    · have ht := dist_triangle x p q
      have hu := dist_triangle x q y
      rw [dist_comm x p] at ht
      linarith [weight_pos N]

end CompactCollision

end
end PhaseLockedEscapeShells


/-!
## Single-depth harmonic localization

The scalar barrier is a maximum-modulus theorem applied to the exponential
of a holomorphic function. No boundary extension of a limiting map is
assumed. The harmonic fill keeps the conjugate linear term explicitly;
dropping it would incorrectly apply a disk maximum principle to a pole.
-/

namespace PhaseLockedEscapeShells
open Set Metric
open scoped ComplexConjugate

noncomputable section

/-- A real-part maximum principle derived from the kernel's maximum
modulus principle, with the actual exponential test. -/
theorem real_part_maximum (f : ℂ → ℂ)
    (hf : DiffContOnCl ℂ f (ball 0 1)) (s : ℝ)
    (hrim : ∀ v : ℂ, ‖v‖ = 1 → (f v).re ≤ s)
    (z : ℂ) (hz : ‖z‖ < 1) : (f z).re ≤ s := by
  have he : DiffContOnCl ℂ (fun w => Complex.exp (f w)) (ball 0 1) :=
    Complex.differentiable_exp.comp_diffContOnCl hf
  have hb : ∀ v ∈ frontier (ball (0 : ℂ) 1),
      ‖Complex.exp (f v)‖ ≤ Real.exp s := by
    intro v hv
    have hvs : v ∈ sphere (0 : ℂ) 1 := frontier_ball_subset_sphere hv
    have hvn : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hvs
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hrim v hvn)
  have hzc : z ∈ closure (ball (0 : ℂ) 1) :=
    subset_closure (by simpa [mem_ball, dist_zero_right] using hz)
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball he hb hzc
  change ‖Complex.exp (f z)‖ ≤ Real.exp s at h
  rwa [Complex.norm_exp, Real.exp_le_exp] at h

/-- The exact quadratic chord identity on the unit circle. -/
theorem unit_chord_sq (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖v-u‖^2 = 2*(1-(v*conj u).re) := by
  have h := Complex.normSq_sub v u
  simp only [Complex.normSq_eq_norm_sq,hu,hv] at h
  nlinarith

/-- The localization defect is no larger than the distance to the
unit-circle anchor. The interior point need not have unit modulus. -/
theorem anchor_defect_le (u z : ℂ) (hu : ‖u‖ = 1) :
    1-(z*conj u).re ≤ ‖z-u‖ := by
  have h : ((u-z)*conj u).re = 1-(z*conj u).re := by
    rw [sub_mul,Complex.sub_re,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    norm_num
  rw [← h]
  calc
    ((u-z)*conj u).re ≤ ‖(u-z)*conj u‖ := Complex.re_le_norm _
    _ = ‖z-u‖ := by rw [norm_mul,Complex.norm_conj,hu,mul_one,norm_sub_rev]

private theorem affine_barrier_re (u z : ℂ) (s K : ℝ) :
    ((s:ℂ)+(K:ℂ)*(1-z*conj u)).re = s+K*(1-(z*conj u).re) := by
  simp [Complex.add_re,Complex.sub_re,Complex.mul_re]

/-- Local rim support controls the entire interior by one explicit
harmonic barrier. The coefficient is chosen to dominate the global rim
bound on the complement of the angular window. -/
theorem localized_support_barrier (f : ℂ → ℂ)
    (hf : DiffContOnCl ℂ f (ball 0 1))
    (u : ℂ) (hu : ‖u‖ = 1) (δ B s K : ℝ)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hgap : B ≤ s+K*δ^2/2)
    (hglobal : ∀ v : ℂ, ‖v‖ = 1 → (f v).re ≤ B)
    (hlocal : ∀ v : ℂ, ‖v‖ = 1 → ‖v-u‖ < δ → (f v).re ≤ s)
    (z : ℂ) (hz : ‖z‖ < 1) :
    (f z).re ≤ s+K*(1-(z*conj u).re) := by
  let b : ℂ → ℂ := fun w => (s:ℂ)+(K:ℂ)*(1-w*conj u)
  have hb : Differentiable ℂ b := by dsimp [b]; fun_prop
  have hsub : DiffContOnCl ℂ (f-b) (ball 0 1) :=
    hf.sub hb.diffContOnCl
  have hbound : ∀ v : ℂ, ‖v‖ = 1 → ((f-b) v).re ≤ 0 := by
    intro v hv
    change (f v-b v).re ≤ 0
    rw [Complex.sub_re]
    change (f v).re - ((s:ℂ)+(K:ℂ)*(1-v*conj u)).re ≤ 0
    rw [affine_barrier_re]
    have hc := unit_chord_sq u v hu hv
    have hdef : 0 ≤ 1-(v*conj u).re := by nlinarith [sq_nonneg ‖v-u‖]
    by_cases hin : ‖v-u‖ < δ
    · have hp := mul_nonneg hK hdef
      linarith [hlocal v hv hin]
    · have hs := pow_le_pow_left₀ hδ.le (le_of_not_gt hin) 2
      have ht : δ^2/2 ≤ 1-(v*conj u).re := by linarith
      have hm := mul_le_mul_of_nonneg_left ht hK
      linarith [hglobal v hv]
  have h := real_part_maximum (f-b) hsub 0 hbound z hz
  change (f z-b z).re ≤ 0 at h
  rw [Complex.sub_re] at h
  change (f z).re - ((s:ℂ)+(K:ℂ)*(1-z*conj u)).re ≤ 0 at h
  rw [affine_barrier_re] at h
  linarith

/-- A scalar value approached by interior observations at every sufficiently
large depth cannot disappear from any fixed angular rim window. -/
theorem eventual_rim_support (f : ℕ → ℂ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (B H : ℝ) (hf : ∀ n, DiffContOnCl ℂ (f n) (ball 0 1))
    (hglobal : ∀ n v, ‖v‖ = 1 → (f n v).re ≤ B)
    (hinterior : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N,
      ∃ z : ℂ, ‖z‖ < 1 ∧ ‖z-u‖ < η ∧ H-η < (f n z).re)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : ℂ, ‖v‖ = 1 ∧ ‖v-u‖ < δ ∧
      H-ε < (f n v).re := by
  let s := H-ε
  let K := 2*(|B|+|s|+1)/δ^2
  have hden : 0 < δ^2 := by positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hprod : K*δ^2 = 2*(|B|+|s|+1) := by
    dsimp [K]
    exact div_mul_cancel₀ _ hden.ne'
  have hgap : B ≤ s+K*δ^2/2 := by
    linarith [le_abs_self B,neg_le_abs s,hprod]
  let η := ε/(2*(K+1))
  have hpos : 0 < 2*(K+1) := by linarith
  have hη : 0 < η := div_pos hε hpos
  have heta : η*(2*(K+1)) = ε := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨N,hN⟩ := hinterior η hη
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨z,hz,hzu,hval⟩ := hN n hn
  by_contra hex
  have hl : ∀ v : ℂ, ‖v‖ = 1 → ‖v-u‖ < δ → (f n v).re ≤ s := by
    intro v hv hd
    exact le_of_not_gt (fun h => hex ⟨v,hv,hd,h⟩)
  have hb := localized_support_barrier (f n) (hf n) u hu δ B s K
    hδ hK hgap (hglobal n) hl z hz
  have hp := mul_le_mul_of_nonneg_left (anchor_defect_le u z hu) hK
  have hq := mul_le_mul_of_nonneg_left hzu.le hK
  have hs : s = H-ε := rfl
  linarith [heta]

/-- Harmonic fill of a normalized exterior function after inversion.
The second term restores the positive Laurent mode on the rim. -/
def harmonicFill (g : ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  g z+(r:ℂ)*conj z

/-- A holomorphic test whose real part equals a directional projection of
the harmonic fill, including in the interior. -/
def supportTest (g : ℂ → ℂ) (r : ℝ) (lam z : ℂ) : ℂ :=
  lam*g z+((r:ℂ)*conj lam)*z

theorem support_test_re (g : ℂ → ℂ) (r : ℝ) (lam z : ℂ) :
    (supportTest g r lam z).re = (lam*harmonicFill g r z).re := by
  simp only [supportTest,harmonicFill,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem support_test_analytic (g : ℂ → ℂ) (r : ℝ) (lam : ℂ)
    (hg : DiffContOnCl ℂ g (ball 0 1)) :
    DiffContOnCl ℂ (supportTest g r lam) (ball 0 1) := by
  have h1 : Differentiable ℂ (fun w : ℂ => lam*w) := by fun_prop
  have h2 : Differentiable ℂ (fun z : ℂ => ((r:ℂ)*conj lam)*z) := by fun_prop
  exact (h1.comp_diffContOnCl hg).add h2.diffContOnCl

/-- The eventually-at-every-depth interior approach condition. This is
strictly stronger than having a subsequence of rim samples. In the
physical application it is discharged using a fixed exterior parameter
and the normalized-root convergence, not assumed for arbitrary shells. -/
def InteriorApproach (g : ℕ → ℂ → ℂ) (r : ℕ → ℝ) (u x : ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℂ,
    ‖z‖ < 1 ∧ ‖z-u‖ < η ∧ ‖harmonicFill (g n) (r n) z-x‖ < η

/-- Directional support survives on the rim at every sufficiently large
depth, for every fixed positive angular window and error tolerance. -/
theorem directional_rim_support (g : ℕ → ℂ → ℂ) (r : ℕ → ℝ)
    (u x lam : ℂ) (hu : ‖u‖ = 1) (hlam : ‖lam‖ = 1) (B : ℝ)
    (hg : ∀ n, DiffContOnCl ℂ (g n) (ball 0 1))
    (hB : ∀ n v, ‖v‖ = 1 → ‖harmonicFill (g n) (r n) v‖ ≤ B)
    (hx : InteriorApproach g r u x)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : ℂ, ‖v‖ = 1 ∧ ‖v-u‖ < δ ∧
      (lam*x).re-ε < (lam*harmonicFill (g n) (r n) v).re := by
  let f := fun n => supportTest (g n) (r n) lam
  have ha : ∀ n, DiffContOnCl ℂ (f n) (ball 0 1) :=
    fun n => support_test_analytic (g n) (r n) lam (hg n)
  have hb : ∀ n v, ‖v‖ = 1 → (f n v).re ≤ B := by
    intro n v hv
    change (supportTest (g n) (r n) lam v).re ≤ B
    rw [support_test_re]
    have hh := Complex.re_le_norm (lam*harmonicFill (g n) (r n) v)
    rw [norm_mul,hlam,one_mul] at hh
    exact hh.trans (hB n v hv)
  have hc : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N,
      ∃ z : ℂ, ‖z‖ < 1 ∧ ‖z-u‖ < η ∧ (lam*x).re-η < (f n z).re := by
    intro η hη
    obtain ⟨N,hN⟩ := hx η hη
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨z,hz,hzu,hzx⟩ := hN n hn
    refine ⟨z,hz,hzu,?_⟩
    have hh := Complex.re_le_norm (lam*(x-harmonicFill (g n) (r n) z))
    rw [norm_mul,hlam,one_mul,norm_sub_rev,mul_sub,Complex.sub_re] at hh
    change (lam*x).re-η < (supportTest (g n) (r n) lam z).re
    rw [support_test_re]
    linarith
  obtain ⟨N,hN⟩ := eventual_rim_support f u hu B (lam*x).re ha hb hc δ ε hδ hε
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨v,hv,hvu,hval⟩ := hN n hn
  refine ⟨v,hv,hvu,?_⟩
  simpa only [f,support_test_re] using hval

/-- Both endpoints of a directional separation are witnessed at the SAME
depth, and at EVERY sufficiently large depth. This avoids any exchange
of limsup and liminf or a presumed uniform boundary extension. -/
theorem synchronized_directional_collision
    (g : ℕ → ℂ → ℂ) (r : ℕ → ℝ) (u x y lam : ℂ)
    (hu : ‖u‖ = 1) (hlam : ‖lam‖ = 1) (B : ℝ)
    (hg : ∀ n, DiffContOnCl ℂ (g n) (ball 0 1))
    (hB : ∀ n v, ‖v‖ = 1 → ‖harmonicFill (g n) (r n) v‖ ≤ B)
    (hx : InteriorApproach g r u x) (hy : InteriorApproach g r u y)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v w : ℂ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖v-u‖ < δ/2 ∧ ‖w-u‖ < δ/2 ∧ ‖v-w‖ < δ ∧
      (lam*(x-y)).re-ε <
        ‖harmonicFill (g n) (r n) v-harmonicFill (g n) (r n) w‖ := by
  have hδ2 : 0 < δ/2 := by positivity
  have hε2 : 0 < ε/2 := by positivity
  obtain ⟨N₁,h₁⟩ := directional_rim_support g r u x lam hu hlam B hg hB hx
    (δ/2) (ε/2) hδ2 hε2
  have hnlam : ‖-lam‖ = 1 := by simpa using hlam
  obtain ⟨N₂,h₂⟩ := directional_rim_support g r u y (-lam) hu hnlam B hg hB hy
    (δ/2) (ε/2) hδ2 hε2
  refine ⟨max N₁ N₂,?_⟩
  intro n hn
  obtain ⟨v,hv,hvu,hval⟩ := h₁ n ((le_max_left N₁ N₂).trans hn)
  obtain ⟨w,hw,hwu,hwval⟩ := h₂ n ((le_max_right N₁ N₂).trans hn)
  refine ⟨v,w,hv,hw,hvu,hwu,?_,?_⟩
  · have hh := norm_add_le (v-u) (u-w)
    have he : v-u+(u-w) = v-w := by ring
    rw [he,norm_sub_rev u w] at hh
    linarith
  · have hh := Complex.re_le_norm
      (lam*(harmonicFill (g n) (r n) v-harmonicFill (g n) (r n) w))
    rw [norm_mul,hlam,one_mul,mul_sub,Complex.sub_re] at hh
    rw [neg_mul,Complex.neg_re,neg_mul,Complex.neg_re] at hwval
    rw [mul_sub,Complex.sub_re]
    linarith

/-- A unit complex direction realizing Euclidean separation, with no
choice of angle or trigonometric inverse. -/
theorem exists_separating_unit (x y : ℂ) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ (lam*(x-y)).re = ‖x-y‖ := by
  by_cases he : x = y
  · exact ⟨1,norm_one,by simp [he]⟩
  · let d := x-y
    have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    let lam := conj d/(‖d‖:ℂ)
    have hnorm : ‖(‖d‖:ℂ)‖ = ‖d‖ := by simp [abs_of_nonneg (norm_nonneg d)]
    have hlam : ‖lam‖ = 1 := by
      dsimp [lam]
      rw [norm_div,Complex.norm_conj,hnorm,div_self hd.ne']
    have hc : (‖d‖:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hm : lam*d = (‖d‖:ℂ) := by
      dsimp [lam]
      calc
        conj d/(‖d‖:ℂ)*d = (d*conj d)/(‖d‖:ℂ) := by ring
        _ = (‖d‖:ℂ) := by
          rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
          push_cast
          field_simp
    refine ⟨lam,hlam,?_⟩
    change (lam*d).re = ‖d‖
    rw [hm,Complex.ofReal_re]

/-- Euclidean same-depth version: all pairs of eventually approachable
interior limit points force an asymptotically full collision at every
sufficiently late single depth. -/
theorem synchronized_euclidean_collision
    (g : ℕ → ℂ → ℂ) (r : ℕ → ℝ) (u x y : ℂ)
    (hu : ‖u‖ = 1) (B : ℝ)
    (hg : ∀ n, DiffContOnCl ℂ (g n) (ball 0 1))
    (hB : ∀ n v, ‖v‖ = 1 → ‖harmonicFill (g n) (r n) v‖ ≤ B)
    (hx : InteriorApproach g r u x) (hy : InteriorApproach g r u y)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v w : ℂ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖v-u‖ < δ/2 ∧ ‖w-u‖ < δ/2 ∧ ‖v-w‖ < δ ∧
      ‖x-y‖-ε <
        ‖harmonicFill (g n) (r n) v-harmonicFill (g n) (r n) w‖ := by
  obtain ⟨lam,hlam,hsep⟩ := exists_separating_unit x y
  simpa only [hsep] using synchronized_directional_collision g r u x y lam hu hlam B
    hg hB hx hy δ ε hδ hε

end
end PhaseLockedEscapeShells


namespace PhaseLockedEscapeShells
open Set Metric
open scoped ComplexConjugate
noncomputable section

/-- Quantitative finite, same-rim inequality. No sequential limit is
needed: one angular-window width controls the separation of two actual
interior harmonic-fill observations, with explicit localization defects. -/
theorem finite_rim_width_bound (g : ℂ → ℂ) (r : ℝ) (u z t : ℂ)
    (hu : ‖u‖ = 1) (hz : ‖z‖ < 1) (ht : ‖t‖ < 1)
    (B D K δ : ℝ) (hδ : 0 < δ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hgap : 2*B ≤ K*(δ/2)^2/2)
    (hg : DiffContOnCl ℂ g (ball 0 1))
    (hB : ∀ v, ‖v‖ = 1 → ‖harmonicFill g r v‖ ≤ B)
    (hwidth : ∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 → ‖v-w‖ < δ →
      ‖harmonicFill g r v-harmonicFill g r w‖ ≤ D) :
    ‖harmonicFill g r z-harmonicFill g r t‖ ≤
      D+K*((1-(z*conj u).re)+(1-(t*conj u).re)) := by
  obtain ⟨lam,hlam,hsep⟩ := exists_separating_unit (harmonicFill g r z) (harmonicFill g r t)
  let p := supportTest g r lam
  let q := supportTest g r (-lam)
  have ha : DiffContOnCl ℂ p (ball 0 1) := support_test_analytic g r lam hg
  have hb : DiffContOnCl ℂ q (ball 0 1) := support_test_analytic g r (-lam) hg
  have hp (v : ℂ) : (p v).re = (lam*harmonicFill g r v).re := support_test_re g r lam v
  have hq (v : ℂ) : (q v).re = -(p v).re := by
    dsimp [q]
    rw [support_test_re,neg_mul,Complex.neg_re,hp]
  have hpr : ∀ v, ‖v‖ = 1 → (p v).re ≤ B := by
    intro v hv
    rw [hp]
    have hh := Complex.re_le_norm (lam*harmonicFill g r v)
    rw [norm_mul,hlam,one_mul] at hh
    exact hh.trans (hB v hv)
  have hqr : ∀ v, ‖v‖ = 1 → (q v).re ≤ B := by
    intro v hv
    change (supportTest g r (-lam) v).re ≤ B
    rw [support_test_re]
    have hh := Complex.re_le_norm ((-lam)*harmonicFill g r v)
    rw [norm_mul,norm_neg,hlam,one_mul] at hh
    exact hh.trans (hB v hv)
  have htl := real_part_maximum q hb B hqr t ht
  rw [hq] at htl
  have htd : 0 ≤ 1-(t*conj u).re := by
    have hh := Complex.re_le_norm (t*conj u)
    rw [norm_mul,Complex.norm_conj,hu,mul_one] at hh
    linarith
  have htdK := mul_nonneg hK htd
  have hδ2 : 0 < δ/2 := by positivity
  have hloc : ∀ v : ℂ, ‖v‖ = 1 → ‖v-u‖ < δ/2 →
      (p v).re ≤ (p t).re+D+K*(1-(t*conj u).re) := by
    intro v hv hvu
    have hlocalq : ∀ w : ℂ, ‖w‖ = 1 → ‖w-u‖ < δ/2 →
        (q w).re ≤ -(p v).re+D := by
      intro w hw hwu
      have hdist : ‖v-w‖ < δ := by
        have hh := norm_add_le (v-u) (u-w)
        have he : v-u+(u-w) = v-w := by ring
        rw [he,norm_sub_rev u w] at hh
        linarith
      have hwd := hwidth v w hv hw hdist
      have hh := Complex.re_le_norm
        (lam*(harmonicFill g r v-harmonicFill g r w))
      rw [norm_mul,hlam,one_mul,mul_sub,Complex.sub_re] at hh
      rw [hq,hp v,hp w]
      linarith
    have hgapq : B ≤ -(p v).re+D+K*(δ/2)^2/2 := by
      linarith [hpr v hv]
    have h := localized_support_barrier q hb u hu (δ/2) B (-(p v).re+D) K
      hδ2 hK hgapq hqr hlocalq t ht
    rw [hq] at h
    linarith
  have hgap2 : B ≤ (p t).re+D+K*(1-(t*conj u).re)+K*(δ/2)^2/2 := by
    linarith
  have h := localized_support_barrier p ha u hu (δ/2) B
    ((p t).re+D+K*(1-(t*conj u).re)) K hδ2 hK hgap2 hpr hloc z hz
  have he : (p z).re-(p t).re = ‖harmonicFill g r z-harmonicFill g r t‖ := by
    rw [hp z,hp t,← Complex.sub_re,← mul_sub,hsep]
  linarith

/-- A finite lower-witness inequality for a physical pair and two
interior observations. The four certified errors may be replaced by any
upper bounds valid at all subsequent depths. -/
theorem finite_physical_witness (g : ℂ → ℂ) (r : ℝ) (u z t c d : ℂ)
    (hu : ‖u‖ = 1) (hz : ‖z‖ < 1) (ht : ‖t‖ < 1)
    (B D K δ e₁ e₂ a₁ a₂ : ℝ)
    (hδ : 0 < δ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hgap : 2*B ≤ K*(δ/2)^2/2)
    (hg : DiffContOnCl ℂ g (ball 0 1))
    (hB : ∀ v, ‖v‖ = 1 → ‖harmonicFill g r v‖ ≤ B)
    (hwidth : ∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 → ‖v-w‖ < δ →
      ‖harmonicFill g r v-harmonicFill g r w‖ ≤ D)
    (he₁ : ‖c-harmonicFill g r z‖ ≤ e₁)
    (he₂ : ‖d-harmonicFill g r t‖ ≤ e₂)
    (ha₁ : ‖z-u‖ ≤ a₁) (ha₂ : ‖t-u‖ ≤ a₂) :
    ‖c-d‖ ≤ D+e₁+e₂+K*(a₁+a₂) := by
  have hw := finite_rim_width_bound g r u z t hu hz ht B D K δ hδ hD hK hgap hg hB hwidth
  have hd₁ := (anchor_defect_le u z hu).trans ha₁
  have hd₂ := (anchor_defect_le u t hu).trans ha₂
  have hm := mul_le_mul_of_nonneg_left (add_le_add hd₁ hd₂) hK
  have htri₁ := norm_add_le (c-harmonicFill g r z)
    (harmonicFill g r z-harmonicFill g r t)
  have htri₂ := norm_add_le (c-harmonicFill g r t) (harmonicFill g r t-d)
  have h₁ : c-harmonicFill g r z+(harmonicFill g r z-harmonicFill g r t) =
      c-harmonicFill g r t := by ring
  have h₂ : c-harmonicFill g r t+(harmonicFill g r t-d) = c-d := by ring
  rw [h₁] at htri₁
  rw [h₂,norm_sub_rev (harmonicFill g r t) d] at htri₂
  linarith

end
end PhaseLockedEscapeShells


namespace PhaseLockedEscapeShells
noncomputable section

theorem realP_nonneg_of_nonneg (c : ℝ) (hc : 0 ≤ c) (j : ℕ) :
    0 ≤ realP j c := by
  cases j with
  | zero => exact hc
  | succ j => change 0 ≤ (realP j c)^2+c; positivity

/-- A parabolic bottleneck for the actual real critical-value recurrence.
The quadratic perturbation stays at most e throughout the prescribed
initial time window. -/
theorem parabolic_bottleneck (c e : ℝ) (m j : ℕ)
    (he : 0 ≤ e) (he8 : e ≤ 1/8) (hc : 1/4 ≤ c)
    (hc2 : c ≤ 1/4+2*e) (hbudget : 9*(m:ℝ)^2*e ≤ 1)
    (hj : j ≤ m) :
    0 ≤ realP j c ∧ realP j c ≤ 1/2+3*(j:ℝ)*e := by
  induction j with
  | zero =>
    simp only [realP,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    constructor <;> linarith
  | succ j ih =>
    obtain ⟨hlo,hhi⟩ := ih (Nat.le_of_succ_le hj)
    have hnm : (j:ℝ) ≤ (m:ℝ) := by exact_mod_cast (Nat.le_of_succ_le hj)
    have hjsq := pow_le_pow_left₀ (Nat.cast_nonneg j : 0 ≤ (j:ℝ)) hnm 2
    have hb : 9*(j:ℝ)^2*e ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right hjsq he
      linarith
    have hsmall : (3*(j:ℝ)*e)^2 ≤ e := by
      have hh := mul_le_mul_of_nonneg_right hb he
      nlinarith only [hh]
    have hsq := pow_le_pow_left₀ hlo hhi 2
    rw [realP,Nat.cast_succ]
    constructor
    · nlinarith [sq_nonneg (realP j c)]
    · nlinarith only [hsq,hsmall,hc2]

/-- Exact initial bottleneck with e=1/(16*m^2), valid for every real
parameter in the indicated interval, not just sampled parameters. -/
theorem cusp_bottleneck_unit (m : ℕ) (hm : 1 ≤ m) (c : ℝ)
    (hc : 1/4 ≤ c) (hc2 : c ≤ 1/4+2/(16*(m:ℝ)^2)) :
    realP m c ≤ 1 := by
  let e : ℝ := 1/(16*(m:ℝ)^2)
  have hmR : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm2 : (1:ℝ) ≤ (m:ℝ)^2 :=
    by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hmR 2
  have hden : 0 < 16*(m:ℝ)^2 := by positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he8 : e ≤ 1/8 := (div_le_iff₀ hden).mpr (by linarith)
  have hprod : e*(16*(m:ℝ)^2) = 1 := div_mul_cancel₀ _ hden.ne'
  have hbudget : 9*(m:ℝ)^2*e ≤ 1 := by nlinarith only [hprod]
  have hc2' : c ≤ 1/4+2*e := by
    have hh : 2/(16*(m:ℝ)^2) = 2*e := by dsimp [e]; ring
    linarith
  have hb := (parabolic_bottleneck c e m m he he8 hc hc2' hbudget le_rfl).2
  have hme : 3*(m:ℝ)*e ≤ 1/2 := by
    have hh : 3*(m:ℝ)*e = (3*(m:ℝ))/(16*(m:ℝ)^2) := by dsimp [e]; ring
    rw [hh]
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ((m:ℝ)-1)]
  linarith

/-- The exact lower drift through the real cusp forces eventual escape;
the lower bound on the escape depth is not inferred from a float. -/
theorem realP_parabolic_drift (c : ℝ) (j : ℕ) :
    c+(j:ℝ)*(c-1/4) ≤ realP j c := by
  induction j with
  | zero => simp [realP]
  | succ j ih =>
    rw [realP,Nat.cast_succ]
    nlinarith only [ih,sq_nonneg (realP j c-1/2)]

/-- After any unit-bounded initial value, a dyadic growth envelope for
the actual positive real orbit. -/
theorem real_growth_after_unit (c : ℝ) (m k : ℕ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hm : realP m c ≤ 1) :
    2*max 1 (realP (m+k) c) ≤ (2:ℝ)^(2^k : ℕ) := by
  induction k with
  | zero => norm_num [max_eq_left hm]
  | succ k ih =>
    let M := max 1 (realP (m+k) c)
    have hM : 1 ≤ M := le_max_left _ _
    have hp : realP (m+k) c ≤ M := le_max_right _ _
    have hs := pow_le_pow_left₀ (realP_nonneg_of_nonneg c hc (m+k)) hp 2
    have hM2 : (1:ℝ) ≤ M^2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hM 2
    have hn : max 1 ((realP (m+k) c)^2+c) ≤ 2*M^2 := by
      apply max_le <;> linarith
    rw [Nat.add_succ,realP]
    calc
      2*max 1 ((realP (m+k) c)^2+c) ≤ (2*M)^2 := by nlinarith only [hn]
      _ ≤ ((2:ℝ)^(2^k : ℕ))^2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      _ = (2:ℝ)^(2^(k+1) : ℕ) := by rw [pow_succ (2:ℕ),pow_mul]

/-- Bernoulli converts the finite growth estimate to an algebraic root
budget. The positive root is the relevant sheet on the positive axis. -/
theorem positive_real_root_budget (c q : ℝ) (m k : ℕ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hm : realP m c ≤ 1)
    (hq : 1 ≤ q) (hroot : q^(2^(m+k) : ℕ) = realP (m+k) c) :
    q ≤ 1+1/(2:ℝ)^m := by
  let b : ℝ := 1/(2:ℝ)^m
  have hb : 0 < b := by dsimp [b]; positivity
  have hbern := one_add_mul_le_pow (a:=b) (by linarith : (-2:ℝ) ≤ b) (2^m)
  have hprod : ((2^m : ℕ):ℝ)*b = 1 := by
    dsimp [b]
    push_cast
    field_simp
  have htwo : (2:ℝ) ≤ (1+b)^(2^m : ℕ) := by linarith only [hbern,hprod]
  have hpow : (2:ℝ)^(2^k : ℕ) ≤ (1+b)^(2^(m+k) : ℕ) := by
    calc
      (2:ℝ)^(2^k : ℕ) ≤ ((1+b)^(2^m : ℕ))^(2^k : ℕ) :=
        pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [pow_add (2:ℕ) m k,pow_mul]
  have hg := real_growth_after_unit c m k hc hc1 hm
  have hmax : realP (m+k) c ≤ max 1 (realP (m+k) c) := le_max_right _ _
  have hmax1 : (1:ℝ) ≤ max 1 (realP (m+k) c) := le_max_left _ _
  have hP : realP (m+k) c ≤ (2:ℝ)^(2^k : ℕ) := by linarith
  change q ≤ 1+b
  by_contra h
  have hlt : 1+b < q := lt_of_not_ge h
  have hstrict := pow_lt_pow_left₀ hlt (by positivity : 0 ≤ 1+b)
    (show (2^(m+k) : ℕ) ≠ 0 by positivity)
  rw [hroot] at hstrict
  exact (not_lt_of_ge (hP.trans hpow)) hstrict

/-- The physical and angular errors of the positive-axis harmonic fill
from an algebraic root budget, with no logarithm or trigonometry. -/
theorem positive_real_fill_errors (q R b : ℝ)
    (hR : 1 ≤ R) (hRq : R ≤ q) (hq : q ≤ 1+b) :
    0 ≤ q-R^2/q ∧ q-R^2/q ≤ 2*b ∧ 0 ≤ 1-R/q ∧ 1-R/q ≤ b := by
  have hq1 : 1 ≤ q := hR.trans hRq
  have hqp : 0 < q := by linarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ R) hRq 2
  have hR2 : (1:ℝ) ≤ R^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hR 2
  have ha : R^2/q ≤ q := (div_le_iff₀ hqp).mpr (by nlinarith)
  have hb : 2-q ≤ R^2/q := (le_div_iff₀ hqp).mpr
    (by nlinarith [sq_nonneg (q-1)])
  have hc : R/q ≤ 1 := (div_le_iff₀ hqp).mpr (by simpa using hRq)
  have hd : 2-q ≤ R/q := (le_div_iff₀ hqp).mpr
    (by nlinarith [sq_nonneg (q-1)])
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end PhaseLockedEscapeShells


namespace PhaseLockedEscapeShells

open Set Metric MeasureTheory QuadraticEscape
open scoped BigOperators ENNReal NNReal ComplexConjugate

noncomputable section

/-- The true parameter tangent, not the phase-space multiplier. -/
def J (n : ℕ) (c : ℂ) : ℂ :=
  match n with
  | 0 => 1
  | k+1 => 2*P k c*J k c+1

theorem P_parameter_hasDerivAt (n : ℕ) (c : ℂ) :
    HasDerivAt (P n) (J n c) c := by
  induction n with
  | zero =>
    change HasDerivAt (fun w : ℂ => w) 1 c
    exact hasDerivAt_id c
  | succ n ih =>
    have h := (ih.pow 2).add (hasDerivAt_id c)
    have he : P (n+1) = (P n)^2 + id := by
      funext w
      exact P_succ n w
    rw [he]
    simpa only [J, Nat.cast_ofNat, Nat.reduceSub, pow_one] using h

theorem J_eq_deriv (n : ℕ) (c : ℂ) : deriv (P n) c = J n c :=
  (P_parameter_hasDerivAt n c).deriv

/-- Radius three, rather than four, already suffices for an isolated
one-generation escape band. -/
theorem band_step (c z : ℂ) (hc : ‖c‖ ≤ ‖z‖) (hz : 3 ≤ ‖z‖) :
    2*‖z‖ ≤ ‖z^2+c‖ ∧ ‖c‖ ≤ ‖z^2+c‖ ∧ 3 ≤ ‖z^2+c‖ := by
  have hl := norm_step_lower c z
  have hm := mul_nonneg (show 0 ≤ ‖z‖-3 by linarith) (norm_nonneg z)
  have h : 2*‖z‖ ≤ ‖z^2+c‖ := by nlinarith only [hl,hc,hm]
  exact ⟨h,by linarith,by linarith⟩

theorem band_forever (c : ℂ) (n : ℕ)
    (hc : ‖c‖ ≤ ‖P n c‖) (hz : 3 ≤ ‖P n c‖) (k : ℕ) :
    ‖c‖ ≤ ‖P (n+k) c‖ ∧ 3 ≤ ‖P (n+k) c‖ ∧ ‖P n c‖ ≤ ‖P (n+k) c‖ := by
  induction k with
  | zero => simpa using And.intro hc (And.intro hz (le_refl ‖P n c‖))
  | succ k ih =>
    have h := band_step c (P (n+k) c) ih.1 ih.2.1
    rw [Nat.add_succ,P_succ]
    exact ⟨h.2.1,h.2.2,by linarith [ih.2.2,ih.2.1,h.1]⟩

theorem parameter_le_at_three (c : ℂ) (n : ℕ) (h : 3 ≤ ‖P n c‖) :
    ‖c‖ ≤ ‖P n c‖ := by
  by_cases hc : ‖c‖ ≤ 3
  · exact hc.trans h
  · have h0 : 3 ≤ ‖c‖ := (lt_of_not_ge hc).le
    simpa [P,orbit] using
      (band_forever c 0 (by simp [P,orbit]) (by simpa [P,orbit] using h0) n).1

def EscapeBand (n : ℕ) : Set ℂ := {c | 3 < ‖P n c‖ ∧ ‖P n c‖ < 5}

theorem later_band_excluded (c : ℂ) (n m : ℕ) (hnm : n < m)
    (h : 3 < ‖P n c‖) : 6 < ‖P m c‖ := by
  have hp := band_step c (P n c) (parameter_le_at_three c n h.le) h.le
  have hnext : 6 < ‖P (n+1) c‖ := by rw [P_succ]; linarith [hp.1]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m by omega)
  rw [hk]
  have hfore := band_forever c (n+1) (parameter_le_at_three c (n+1) (by linarith)) (by linarith) k
  exact hnext.trans_le hfore.2.2

/-- Every two distinct generations have disjoint actual parameter bands. -/
theorem escapeBands_disjoint (n m : ℕ) (h : n ≠ m) :
    Disjoint (EscapeBand n) (EscapeBand m) := by
  apply Set.disjoint_left.mpr
  intro c hc hd
  change 3 < ‖P n c‖ ∧ ‖P n c‖ < 5 at hc
  change 3 < ‖P m c‖ ∧ ‖P m c‖ < 5 at hd
  rcases lt_or_gt_of_ne h with hnm | hmn
  · linarith [later_band_excluded c n m hnm hc.1,hd.2]
  · linarith [later_band_excluded c m n hmn hd.1,hc.2]

/-- The entire positive-depth band lies inside a fixed radius-three disk. -/
theorem escapeBand_inside_three (n : ℕ) (hn : 1 ≤ n) :
    EscapeBand n ⊆ ball (0:ℂ) 3 := by
  intro c hc
  change 3 < ‖P n c‖ ∧ ‖P n c‖ < 5 at hc
  rw [mem_ball,dist_zero_right]
  by_contra h
  have hc3 : 3 ≤ ‖c‖ := le_of_not_gt h
  have hstep := band_step c c le_rfl hc3
  have hp : 6 ≤ ‖P 1 c‖ := by
    change 6 ≤ ‖c^2+c‖
    linarith [hstep.1]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have hf := band_forever c 1 (parameter_le_at_three c 1 (by linarith)) (by linarith) k
  rw [hk] at hc
  linarith [hf.2.2,hc.2]

/-- Once an escaped tangent is at least one, at a fixed parameter it
expands at least fivefold in each further radius-three step. This does
not compare derivatives at two moving contour parameters. -/
theorem fixed_parameter_tangent_growth (n : ℕ) (c : ℂ)
    (hp : 3 ≤ ‖P n c‖) (hj : 1 ≤ ‖J n c‖) :
    5*‖J n c‖ ≤ ‖J (n+1) c‖ := by
  have h := norm_sub_le (2*P n c*J n c+1) (1:ℂ)
  rw [add_sub_cancel_right,norm_mul,norm_mul] at h
  norm_num at h
  have hm := mul_nonneg (show 0 ≤ ‖P n c‖-3 by linarith) (norm_nonneg (J n c))
  change 5*‖J n c‖ ≤ ‖2*P n c*J n c+1‖
  nlinarith only [h,hm,hj]

private theorem norm_sq_translate_real (a : ℝ) (z : ℂ) :
    ‖(a:ℂ)+z‖^2 = a^2+2*a*z.re+‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Uniform half-plane coordinate for the actual raw transport 4 -> 16+z.
The disk |z|<=4 gives the exact rational endpoints for Koebe growth. -/
theorem raw_mobius_ratio_bounds (z : ℂ) (hz : ‖z‖ ≤ 4) :
    (2/5:ℝ) ≤ ‖(12+z)/(16+z)‖ ∧ ‖(12+z)/(16+z)‖ ≤ 4/5 := by
  have h12 : 8 ≤ ‖(12:ℂ)+z‖ := by
    have h := norm_sub_le ((12:ℂ)+z) z
    rw [add_sub_cancel_right] at h
    norm_num at h
    linarith
  have h16 : 12 ≤ ‖(16:ℂ)+z‖ := by
    have h := norm_sub_le ((16:ℂ)+z) z
    rw [add_sub_cancel_right] at h
    norm_num at h
    linarith
  have h20 : ‖(16:ℂ)+z‖ ≤ 20 := by
    have h := norm_add_le (16:ℂ) z
    norm_num at h
    linarith
  have hz2 : ‖z‖^2 ≤ 16 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
    norm_num at h
    exact h
  have hcmp : 25*‖(12:ℂ)+z‖^2 ≤ 16*‖(16:ℂ)+z‖^2 := by
    rw [show (12:ℂ)=((12:ℝ):ℂ) by norm_num,
        show (16:ℂ)=((16:ℝ):ℂ) by norm_num,
        norm_sq_translate_real,norm_sq_translate_real]
    nlinarith [Complex.re_le_norm z,hz2]
  have hm : ‖(12:ℂ)+z‖ ≤ (4/5)*‖(16:ℂ)+z‖ := by
    by_contra h
    have hprod : 0 < (5*‖(12:ℂ)+z‖-4*‖(16:ℂ)+z‖)*
        (5*‖(12:ℂ)+z‖+4*‖(16:ℂ)+z‖) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hcmp,hprod]
  rw [norm_div]
  have hpos : 0 < ‖(16:ℂ)+z‖ := by linarith
  exact ⟨(le_div_iff₀ hpos).2 (by linarith),
    (div_le_iff₀ hpos).2 hm⟩

/-- Finite two-sided numerical consequence of the standard normalized
Koebe growth inequality. The analytic branch realization remains an
explicit separate input. -/
theorem koebe_step_constants (a r d : ℝ) (ha : 0 ≤ a)
    (hr₁ : 2/5 ≤ r) (hr₂ : r ≤ 4/5)
    (hl : 4*a*r/(1+r)^2 ≤ d)
    (hu : d ≤ 4*a*r/(1-r)^2) :
    (2/5)*a ≤ d ∧ d ≤ 80*a := by
  have hr0 : 0 ≤ r := by linarith
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := by linarith
  have hs : (1+r)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1+r)
      (show 1+r ≤ 2 by linarith) 2
    norm_num at h
    exact h
  have ht : (1/25:ℝ) ≤ (1-r)^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/5)
      (show 1/5 ≤ 1-r by linarith) 2
    norm_num at h
    exact h
  have hlow : (2/5)*a ≤ 4*a*r/(1+r)^2 := by
    apply (le_div_iff₀ (pow_pos hp 2)).2
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (2/5)*a by positivity)
    have h2 := mul_le_mul_of_nonneg_left hr₁ (show 0 ≤ 4*a by positivity)
    nlinarith only [h1,h2]
  have hhigh : 4*a*r/(1-r)^2 ≤ 80*a := by
    apply (div_le_iff₀ (pow_pos hm 2)).2
    have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 80*a by positivity)
    have h2 := mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ 4*a by positivity)
    nlinarith only [h1,h2]
  exact ⟨hlow.trans hl,hu.trans hhigh⟩

private theorem ball_area_real (c : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    (volume (ball c s)).toReal = Real.pi*s^2 := by
  rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs]
  simp [NNReal.coe_real_pi,mul_comm]

/-- A genuine finite packing theorem in the physical parameter plane:
cross-generation disjointness is supplied by the actual orbit recurrence.
Within-generation disjoint inverse neighborhoods are explicit inputs. -/
theorem physical_band_disk_budget {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (c : ι → ℂ) (r : ι → ℝ)
    (hn : ∀ i ∈ s, 1 ≤ n i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hsub : ∀ i ∈ s, ball (c i) (r i) ⊆ EscapeBand (n i))
    (hsame : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n i = n j →
      Disjoint (ball (c i) (r i)) (ball (c j) (r j))) :
    ∑ i ∈ s, (r i)^2 ≤ 9 := by
  classical
  let f : ι → Set ℂ := fun i => ball (c i) (r i)
  have hd : Set.PairwiseDisjoint (↑s : Set ι) f := by
    intro i hi j hj hij
    have hi' : i ∈ s := by simpa using hi
    have hj' : j ∈ s := by simpa using hj
    by_cases h : n i = n j
    · exact hsame i hi' j hj' hij h
    · exact (escapeBands_disjoint (n i) (n j) h).mono (hsub i hi') (hsub j hj')
  have hU : (⋃ i ∈ s, f i) ⊆ ball (0:ℂ) 3 := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp hz
    exact escapeBand_inside_three (n i) (hn i hi) (hsub i hi hzi)
  have hvol := measure_mono (μ := volume) hU
  rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)] at hvol
  have hreal := ENNReal.toReal_mono
    (show volume (ball (0:ℂ) 3) ≠ ⊤ from measure_ball_lt_top.ne) hvol
  rw [ENNReal.toReal_sum (fun i _ => (show volume (f i) ≠ ⊤ from measure_ball_lt_top.ne)),
    ball_area_real (0:ℂ) 3 (by norm_num)] at hreal
  have hcalc : (∑ i ∈ s, (volume (f i)).toReal) =
      Real.pi * ∑ i ∈ s, (r i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact ball_area_real (c i) (r i) (hr i hi)
  rw [hcalc] at hreal
  apply le_of_mul_le_mul_left _ Real.pi_pos
  norm_num at hreal
  exact hreal

/-- If the inverse branches supply the Koebe quarter disks, the actual
derivative recurrence and disk disjointness give an absolute squared
reciprocal-tangent budget. No mass is counted twice across depths. -/
theorem inverse_tangent_disk_budget {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (c : ι → ℂ)
    (hn : ∀ i ∈ s, 1 ≤ n i)
    (hsub : ∀ i ∈ s, ball (c i) (1/(4*‖J (n i) (c i)‖)) ⊆ EscapeBand (n i))
    (hsame : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n i = n j →
      Disjoint (ball (c i) (1/(4*‖J (n i) (c i)‖)))
        (ball (c j) (1/(4*‖J (n j) (c j)‖)))) :
    ∑ i ∈ s, (1/‖J (n i) (c i)‖)^2 ≤ 144 := by
  let R : ι → ℝ := fun i => 1/(4*‖J (n i) (c i)‖)
  have h := physical_band_disk_budget s n c R hn (fun i _ => by dsimp [R]; positivity)
    hsub hsame
  have he : (∑ i ∈ s, (1/‖J (n i) (c i)‖)^2) =
      16*∑ i ∈ s, (R i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [R]
    by_cases hz : ‖J (n i) (c i)‖ = 0
    · simp [hz]
    · field_simp
      <;> ring
  rw [he]
  linarith

/-- Count the cells above an arbitrary positive threshold using their
quadratic energy. This applies to actual sampled reciprocal tangents. -/
theorem active_cell_count {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (t E : ℝ) (ht : 0 < t) (ha : ∀ i ∈ s, t ≤ a i)
    (hE : ∑ i ∈ s, (a i)^2 ≤ E) :
    (s.card:ℝ)*t^2 ≤ E := by
  calc
    (s.card:ℝ)*t^2 = ∑ i ∈ s, t^2 := by simp
    _ ≤ ∑ i ∈ s, (a i)^2 :=
      Finset.sum_le_sum (fun i hi => pow_le_pow_left₀ ht.le (ha i hi) 2)
    _ ≤ E := hE

/-- Quantitative obstruction to bounded overlap: a block displacement
attributed to active cells of squared mass E must visit many levels. -/
theorem active_overlap_required {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (E ε : ℝ) (hε : 0 ≤ ε) (hE : ∑ i ∈ s, (a i)^2 ≤ E)
    (hdisplacement : ε ≤ 80*∑ i ∈ s, a i) :
    ε^2 ≤ 6400*(s.card:ℝ)*E := by
  have hcs : (∑ i ∈ s, a i)^2 ≤ (s.card:ℝ)*∑ i ∈ s, (a i)^2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1:ℝ)) a)
  have hh : ε^2 ≤ (80*∑ i ∈ s, a i)^2 :=
    pow_le_pow_left₀ hε hdisplacement 2
  have hmul := mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ s.card by positivity)
  nlinarith only [hh,hcs,hmul]

/-- Dropping subthreshold displacements incurs only a summable scalar
error, independently of all cancellations in the retained signed sum. -/
theorem masked_displacement_error {ι : Type*} (s : Finset ι)
    (d : ι → ℂ) (τ : ι → ℝ) (active : ι → Prop) [DecidablePred active]
    (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hsmall : ∀ i ∈ s, ¬active i → ‖d i‖ ≤ 80*τ i) :
    ‖∑ i ∈ s, (if active i then (0:ℂ) else d i)‖ ≤ 80*∑ i ∈ s, τ i := by
  calc
    ‖∑ i ∈ s, (if active i then (0:ℂ) else d i)‖ ≤
        ∑ i ∈ s, ‖if active i then (0:ℂ) else d i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, 80*τ i := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases ha : active i
      · simp [ha]
        linarith [hτ i hi]
      · simpa [ha] using hsmall i hi ha
    _ = _ := by rw [Finset.mul_sum]

end
end PhaseLockedEscapeShells


namespace PhaseLockedEscapeShells
open scoped BigOperators
noncomputable section

/-- An actual parameter-orbit interval enclosure step. The center
recurrence can be rounded separately with a certified additive error. -/
theorem orbit_disk_error (p a c b : ℂ) (e r : ℝ)
    (he : ‖p-a‖ ≤ e) (hr : ‖c-b‖ ≤ r) :
    ‖(p^2+c)-(a^2+b)‖ ≤ 2*‖a‖*e+e^2+r := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hfac : (p^2+c)-(a^2+b) = (2*a)*(p-a)+(p-a)^2+(c-b) := by ring
  rw [hfac]
  calc
    ‖2*a*(p-a)+(p-a)^2+(c-b)‖ ≤ ‖2*a*(p-a)+(p-a)^2‖+‖c-b‖ :=
      norm_add_le _ _
    _ ≤ ‖2*a*(p-a)‖+‖(p-a)^2‖+‖c-b‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 2*‖a‖*e+e^2+r := by
      rw [norm_mul,norm_mul,norm_pow]
      norm_num
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) he 2)) hr

/-- The parameter derivative enclosure retains the mixed error term. -/
theorem tangent_disk_error (p a j b : ℂ) (e f : ℝ)
    (he : ‖p-a‖ ≤ e) (hf : ‖j-b‖ ≤ f) :
    ‖(2*p*j+1)-(2*a*b+1)‖ ≤ 2*(‖a‖*f+‖b‖*e+e*f) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hf0 : 0 ≤ f := (norm_nonneg _).trans hf
  have hfac : (2*p*j+1)-(2*a*b+1) =
      2*(a*(j-b)+b*(p-a)+(p-a)*(j-b)) := by ring
  rw [hfac,norm_mul]
  norm_num
  calc
    ‖a*(j-b)+b*(p-a)+(p-a)*(j-b)‖ ≤
        ‖a*(j-b)+b*(p-a)‖+‖(p-a)*(j-b)‖ := norm_add_le _ _
    _ ≤ ‖a*(j-b)‖+‖b*(p-a)‖+‖(p-a)*(j-b)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by
      simp only [norm_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
          (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
        (mul_le_mul he hf (norm_nonneg _) he0)

/-- A dyadic interval is encoded by its finite binary address. -/
def DyadicPrefix (v w : List Bool) : Prop := w.take v.length = v

instance (v w : List Bool) : Decidable (DyadicPrefix v w) :=
  inferInstanceAs (Decidable (w.take v.length = v))

theorem nested_prefix_of_length (v a w : List Bool)
    (hv : DyadicPrefix v w) (ha : DyadicPrefix a w)
    (h : v.length ≤ a.length) : DyadicPrefix v a := by
  unfold DyadicPrefix at *
  rw [← ha,List.take_take,min_eq_left h,hv]

theorem dyadic_prefix_trans (v a w : List Bool)
    (hv : DyadicPrefix v a) (ha : DyadicPrefix a w) : DyadicPrefix v w := by
  have hlen : v.length ≤ a.length := by
    have h := congrArg List.length hv
    simp only [DyadicPrefix,List.length_take] at h
    omega
  unfold DyadicPrefix at *
  rw [← min_eq_left hlen,← List.take_take,ha,hv]

/-- A path's signed sum depends only on its deepest active ancestor.
Hence no exhaustive traversal of empty dyadic leaves is needed. -/
theorem deepest_active_prefix (s : Finset (List Bool)) (w : List Bool)
    (h : (s.filter (fun v => DyadicPrefix v w)).Nonempty) :
    ∃ a ∈ s, DyadicPrefix a w ∧
      s.filter (fun v => DyadicPrefix v w) =
        s.filter (fun v => DyadicPrefix v a) := by
  classical
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image
    (s.filter (fun v => DyadicPrefix v w)) List.length h
  have ha' := Finset.mem_filter.mp ha
  refine ⟨a,ha'.1,ha'.2,?_⟩
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv,hvw⟩
    exact ⟨hv,nested_prefix_of_length v a w hvw ha'.2
      (hm v (Finset.mem_filter.mpr ⟨hv,hvw⟩))⟩
  · rintro ⟨hv,hva⟩
    exact ⟨hv,dyadic_prefix_trans v a w hva ha'.2⟩

theorem signed_path_collapse (s : Finset (List Bool)) (w : List Bool)
    (f : List Bool → ℂ) :
    (∑ v ∈ s.filter (fun v => DyadicPrefix v w), f v) = 0 ∨
      ∃ a ∈ s, DyadicPrefix a w ∧
        (∑ v ∈ s.filter (fun v => DyadicPrefix v w), f v) =
          ∑ v ∈ s.filter (fun v => DyadicPrefix v a), f v := by
  classical
  by_cases h : (s.filter (fun v => DyadicPrefix v w)).Nonempty
  · obtain ⟨a,ha,haw,he⟩ := deepest_active_prefix s w h
    exact Or.inr ⟨a,ha,haw,by rw [he]⟩
  · left
    have he : s.filter (fun v => DyadicPrefix v w) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp h
    rw [he,Finset.sum_empty]

/-- The algebraic positive-orbit mechanism behind a quadratic tangent
lower bound: no cancellation in the reciprocal orbit increments. -/
theorem positive_ratio_step (x y d d' t : ℝ)
    (hx : 0 < x) (hxy : x ≤ y) (hd : 0 < d)
    (ht : 0 ≤ t) (he : d' = (x+y)*d) :
    x*t/d+y/d' ≤ y*(2*x*t+1)/d' := by
  have hy : 0 < y := hx.trans_le hxy
  have hdp : 0 < d' := by rw [he]; positivity
  have hmul : (x+y)*(x*t) ≤ 2*y*(x*t) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply (le_div_iff₀ hdp).2
  have hfirst : (x*t/d)*d' = (x+y)*(x*t) := by
    rw [he]
    field_simp
    <;> ring
  have hsecond : (y/d')*d' = y := div_mul_cancel₀ _ hdp.ne'
  rw [add_mul,hfirst,hsecond]
  nlinarith only [hmul]

/-- The sum of reciprocal positive increments is at least the square
of their count divided by the total increment budget. -/
theorem reciprocal_increment_mass {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (T : ℝ) (hd : ∀ i ∈ s, 0 < d i)
    (hT : ∑ i ∈ s, d i ≤ T) :
    (s.card:ℝ)^2 ≤ T * ∑ i ∈ s, (d i)⁻¹ := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r:=fun _ : ι => (1:ℝ)) (f:=d) (g:=fun i => (d i)⁻¹)
    (fun i hi => (hd i hi).le) (fun i hi => inv_nonneg.mpr (hd i hi).le)
    (fun i hi => by rw [mul_inv_cancel₀ (hd i hi).ne']; norm_num)
  have hs : 0 ≤ ∑ i ∈ s, (d i)⁻¹ :=
    Finset.sum_nonneg (fun i hi => inv_nonneg.mpr (hd i hi).le)
  have h' : (s.card:ℝ)^2 ≤ (∑ i ∈ s, d i) * ∑ i ∈ s, (d i)⁻¹ := by
    simpa using h
  exact h'.trans (mul_le_mul_of_nonneg_right hT hs)

end
end PhaseLockedEscapeShells


namespace PhaseLockedEscapeShells
open Set Filter
noncomputable section

private theorem first_zero_before_negative (f : ℝ → ℝ)
    (hf : Continuous f) (a b : ℝ) (hab : a < b)
    (ha : 0 < f a) (hb : f b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 ∧
      ∀ y : ℝ, a ≤ y → y < x → 0 < f y := by
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc' hab.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f b) (f a) from ⟨hb.le,ha.le⟩)
  let K : Set ℝ := Icc a b ∩ f ⁻¹' ({0}:Set ℝ)
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hzK : z ∈ K := ⟨hz,by simpa using hfz⟩
  obtain ⟨x,hx⟩ := hK.exists_isLeast ⟨z,hzK⟩
  have hxi : x ∈ Icc a b := hx.1.1
  have hx0 : f x = 0 := by simpa using hx.1.2
  have hxa : a < x := by
    by_contra h
    have h' : x = a := le_antisymm (le_of_not_gt h) hxi.1
    rw [h'] at hx0
    linarith
  have hxb : x < b := by
    by_contra h
    have h' : x = b := le_antisymm hxi.2 (le_of_not_gt h)
    rw [h'] at hx0
    linarith
  refine ⟨x,hxa,hxb,hx0,?_⟩
  intro y hy hyx
  by_contra h
  obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc' hy hf.continuousOn
    (show (0:ℝ) ∈ Icc (f y) (f a) from ⟨le_of_not_gt h,ha.le⟩)
  have hwK : w ∈ K := ⟨⟨hw.1,hw.2.trans (hyx.le.trans hxb.le)⟩,by simpa using hw0⟩
  exact (not_lt_of_ge (hx.2 hwK)) (hw.2.trans_lt hyx)

/-- The leftmost real critical zeros form an arbitrarily long positive
initial itinerary before their first zero. The index k uses P_(k+1). -/
theorem nested_negative_real_zeros (k : ℕ) :
    ∃ c : ℝ, -2 < c ∧ c ≤ -1 ∧ realP (k+1) c = 0 ∧
      (∀ j ≤ k, ∀ y : ℝ, -2 ≤ y → y < c → 0 < realP (j+1) y) ∧
      (∀ j < k, 0 < realP (j+1) c) := by
  induction k with
  | zero =>
    refine ⟨-1,by norm_num,le_rfl,by norm_num [realP],?_,?_⟩
    · intro j hj y hy hyc
      have hj0 : j = 0 := by omega
      subst j
      change 0 < y^2+y
      have hp := mul_pos (show 0 < -y by linarith) (show 0 < -y-1 by linarith)
      nlinarith only [hp]
    · intro j hj
      omega
  | succ k ih =>
    obtain ⟨a,ha,ha1,ha0,hleft,hprev⟩ := ih
    have hfa : 0 < realP (k+2) (-2) := by rw [negative_two_value]; norm_num
    have hfb : realP (k+2) a = a := by
      change (realP (k+1) a)^2+a = a
      rw [ha0]
      ring
    obtain ⟨c,hcl,hca,hzero,hnew⟩ := first_zero_before_negative
      (realP (k+2)) (realP_continuous (k+2)) (-2) a ha hfa (by rw [hfb]; linarith)
    refine ⟨c,hcl,hca.le.trans ha1,hzero,?_,?_⟩
    · intro j hj y hy hyc
      by_cases he : j = k+1
      · subst j
        exact hnew y hy hyc
      · exact hleft j (by omega) y hy (hyc.trans hca)
    · intro j hj
      exact hleft j (by omega) c hcl.le hca

theorem near_two_defect_identity (c : ℝ) (j : ℕ) :
    2-realP (j+2) c =
      4*(2-realP (j+1) c)-(2-realP (j+1) c)^2-(c+2) := by
  change 2-((realP (j+1) c)^2+c) = _
  ring

/-- A real orbit staying nonnegative through its first zero must be
exponentially close to the Chebyshev parameter -2. -/
theorem near_two_root_bound (k : ℕ) (c : ℝ)
    (hc : -2 < c) (hc1 : c ≤ -1) (hroot : realP (k+1) c = 0)
    (hprev : ∀ j < k, 0 < realP (j+1) c) :
    c+2 ≤ (2/3:ℝ)^k := by
  let s : ℝ := c+2
  let E : ℕ → ℝ := fun j => 2-realP (j+1) c
  have hs : 0 < s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hupper (j : ℕ) (hj : j ≤ k) : E j ≤ 2 := by
    dsimp [E]
    by_cases h : j = k
    · subst j
      rw [hroot]
      norm_num
    · linarith [hprev j (by omega)]
  have hg (j : ℕ) (hj : j ≤ k) :
      2*s ≤ E j ∧ 2*s*(3/2:ℝ)^j ≤ E j := by
    induction j with
    | zero =>
      have hid : E 0 = 3*s-s^2 := by
        dsimp [E,s]
        change 2-(c^2+c) = 3*(c+2)-(c+2)^2
        ring
      have hp := mul_nonneg hs.le (sub_nonneg.mpr hs1)
      simp only [pow_zero,mul_one]
      constructor <;> nlinarith only [hid,hp]
    | succ j ih =>
      obtain ⟨h1,h2⟩ := ih (Nat.le_of_succ_le hj)
      have hu := hupper j (Nat.le_of_succ_le hj)
      have hid : E (j+1) = 4*E j-(E j)^2-s := by
        dsimp [E,s]
        exact near_two_defect_identity c j
      have hnon : 0 ≤ E j*(2-E j) := mul_nonneg (by linarith) (by linarith)
      have hstep : (3/2:ℝ)*E j ≤ E (j+1) := by
        nlinarith only [hid,hnon,h1]
      constructor
      · linarith [hs,h1,hstep]
      · rw [pow_succ]
        have hm := mul_le_mul_of_nonneg_right h2 (by norm_num : (0:ℝ) ≤ 3/2)
        nlinarith only [hm,hstep]
  have hfinal := (hg k le_rfl).2
  have he : E k = 2 := by simp [E,hroot]
  rw [he] at hfinal
  have hmul := mul_le_mul_of_nonneg_right hfinal (by positivity : (0:ℝ) ≤ (2/3)^k)
  have hinv : (3/2:ℝ)^k*(2/3:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  have heq : (2*s*(3/2:ℝ)^k)*(2/3:ℝ)^k = 2*s := by
    rw [mul_assoc,hinv,mul_one]
  rw [heq] at hmul
  change s ≤ (2/3:ℝ)^k
  linarith

def realJ (n : ℕ) (c : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | j+1 => 2*realP j c*realJ j c+1

theorem realJ_cast (n : ℕ) (c : ℝ) : (realJ n c : ℂ) = J n (c:ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [realJ,J,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_one,realP_cast,ih]

theorem realP_hasDerivAt (n : ℕ) (c : ℝ) : HasDerivAt (realP n) (realJ n c) c := by
  induction n with
  | zero =>
    change HasDerivAt (fun w : ℝ => w) 1 c
    exact hasDerivAt_id c
  | succ n ih =>
    have hh := (ih.pow 2).add (hasDerivAt_id c)
    have he : realP (n+1) = (realP n)^2+id := by funext x; rfl
    rw [he]
    simpa only [realJ,Nat.cast_ofNat,Nat.reduceSub,pow_one] using hh

private theorem minus_one_orbit_lower (n : ℕ) : -1 ≤ realP n (-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    change -1 ≤ (realP n (-1))^2-1
    linarith [sq_nonneg (realP n (-1))]

/-- Actual critical values approach the radius-two barrier. The first
available index is n=3 (k=1), n=k+2. No model critical point is used. -/
theorem actual_critical_values_approach_two (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, c ∈ Ioo (-2:ℝ) (-1) ∧ J (k+2) (c:ℂ) = 0 ∧
      2-(2/3:ℝ)^k ≤ ‖P (k+2) (c:ℂ)‖ := by
  obtain ⟨a,ha,ha1,ha0,hleft,hprev⟩ := nested_negative_real_zeros k
  have ha' : a < -1 := by
    by_contra h
    have he : a = -1 := le_antisymm ha1 (le_of_not_gt h)
    have hp := hprev 0 (by omega)
    rw [he] at hp
    norm_num [realP] at hp
  have hdecay := near_two_root_bound k a ha ha1 ha0 hprev
  have hpa : realP (k+2) a = a := by
    change (realP (k+1) a)^2+a = a
    rw [ha0]
    ring
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-2:ℝ) (-1)).Nonempty from ⟨-2,by norm_num⟩)
    (realP_continuous (k+2)).continuousOn
  have hv : realP (k+2) c ≤ a := by
    rw [← hpa]
    exact hmin (show a ∈ Icc (-2:ℝ) (-1) from ⟨ha.le,ha1⟩)
  have hc' : c ∈ Ioo (-2:ℝ) (-1) := by
    constructor
    · by_contra h
      have he : c = -2 := le_antisymm (le_of_not_gt h) hc.1
      rw [he,negative_two_value] at hv
      linarith
    · by_contra h
      have he : c = -1 := le_antisymm hc.2 (le_of_not_gt h)
      rw [he] at hv
      linarith [minus_one_orbit_lower (k+2)]
  have hj : realJ (k+2) c = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hc'.1 hc'.2)).hasDerivAt_eq_zero
      (realP_hasDerivAt (k+2) c)
  refine ⟨c,hc',?_,?_⟩
  · rw [← realJ_cast,hj,Complex.ofReal_zero]
  · rw [← realP_cast,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
    linarith

end
end PhaseLockedEscapeShells
