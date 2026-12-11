import QuadraticExtremalMultiplier
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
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
