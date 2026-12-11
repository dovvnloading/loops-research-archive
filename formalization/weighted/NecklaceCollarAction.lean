import AlgebraicNecklaces
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Complex

/-!
# Vanishing physical collar action

The finite sets and their area budget are defined using the actual critical
orbit. No uniformization, boundary continuity or local-connectivity premise
is used for the area-limit theorem. The discrete chain estimate is independent
of the conformal area-to-action comparison in COLLAR_ACTION.md.
-/

namespace NecklaceCollarAction

open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators
open LoopsQuadraticTransversality
open AlgebraicNecklaces

noncomputable section
set_option maxHeartbeats 1000000

/-- A degree-d, rather than degree-d², algebraic sample. -/
def linearPoly (n : ℕ) : ℤ[X] := orbitPoly (n+1) - C 4

theorem linear_root_iff (c : ℂ) (n : ℕ) :
    aeval c (linearPoly n) = 0 ↔ orbit c (n+1) = 4 := by
  simp only [linearPoly, map_sub, orbitPoly_aeval, aeval_C, map_ofNat, sub_eq_zero]

theorem linear_monic_degree (n : ℕ) :
    (linearPoly n).Monic ∧ (linearPoly n).natDegree = 2^n := by
  obtain ⟨hm,hd⟩ := orbitPoly_monic_degree n
  have hlt : (C (4:ℤ)).natDegree < (orbitPoly (n+1)).natDegree := by
    rw [natDegree_C,hd]
    positivity
  unfold linearPoly
  exact ⟨hm.sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- The critical orbit is larger than its parameter as soon as it
crosses radius two, including parameters of large modulus. -/
theorem parameter_le_escaped (c : ℂ) (n : ℕ)
    (h : 2 < ‖orbit c (n+1)‖) : ‖c‖ ≤ ‖orbit c (n+1)‖ := by
  by_cases hc : 2 ≤ ‖c‖
  · exact parameter_le_orbit c hc n
  · linarith

/-- No asymptotics or Green function: a fixed positive excess above two
forces an explicit unbounded linear lower growth. -/
theorem critical_escape_growth (c : ℂ) (n : ℕ)
    (h : 2 < ‖orbit c (n+1)‖) (k : ℕ) :
    ‖orbit c (n+1)‖ + (k:ℝ)*(‖orbit c (n+1)‖-2)
      ≤ ‖orbit c (n+1+k)‖ := by
  have hc := parameter_le_escaped c n h
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 0 ≤ (k:ℝ)*(‖orbit c (n+1)‖-2) :=
      mul_nonneg (by positivity) (by linarith)
    have hle : ‖orbit c (n+1)‖ ≤ ‖orbit c (n+1+k)‖ := by linarith
    have htwo : 2 ≤ ‖orbit c (n+1+k)‖ := by linarith
    have hsq := mul_nonneg
      (sub_nonneg.mpr (show 1 ≤ ‖orbit c (n+1+k)‖ by linarith))
      (sub_nonneg.mpr htwo)
    have hs := quadratic_lower c (orbit c (n+1+k))
    have hstep : ‖orbit c (n+1+k)‖ + (‖orbit c (n+1)‖-2) ≤
        ‖orbit c (n+1+k)^2+c‖ := by
      nlinarith only [hc,hle,hsq,hs]
    rw [Nat.cast_succ]
    change ‖orbit c (n+1)‖ + ((k:ℝ)+1)*(‖orbit c (n+1)‖-2) ≤
      ‖orbit c (n+1+k)^2+c‖
    linarith only [ih,hstep]

def filled (R : ℝ) (n : ℕ) : Set ℂ :=
  {c | ‖orbit c (n+1)‖ ≤ R}

def M : Set ℂ := ⋂ n, filled 2 n

theorem mem_M_iff_bounded (c : ℂ) :
    c ∈ M ↔ ∃ B : ℝ, ∀ n, ‖orbit c (n+1)‖ ≤ B := by
  constructor
  · intro h
    exact ⟨2,fun n => mem_iInter.mp h n⟩
  · rintro ⟨B,hB⟩
    apply mem_iInter.mpr
    intro n
    change ‖orbit c (n+1)‖ ≤ 2
    by_contra! h
    obtain ⟨k,hk⟩ := exists_nat_gt
      ((B-‖orbit c (n+1)‖)/(‖orbit c (n+1)‖-2))
    have hmul := (div_lt_iff₀ (show 0 < ‖orbit c (n+1)‖-2 by linarith)).mp hk
    have hg := critical_escape_growth c n h k
    have hb := hB (n+k)
    have he : n+k+1 = n+1+k := by omega
    rw [he] at hb
    linarith

theorem filled_antitone (R : ℝ) (hR : 2 ≤ R) : Antitone (filled R) := by
  apply antitone_nat_of_succ_le
  intro n c hc
  change ‖orbit c (n+1+1)‖ ≤ R at hc
  change ‖orbit c (n+1)‖ ≤ R
  by_contra! h
  have htwo : 2 < ‖orbit c (n+1)‖ := hR.trans_lt h
  have hg := critical_escape_growth c n htwo 1
  norm_num at hg
  linarith

theorem M_subset_filled (R : ℝ) (hR : 2 ≤ R) (n : ℕ) :
    M ⊆ filled R n := by
  intro c hc
  exact (show ‖orbit c (n+1)‖ ≤ 2 from mem_iInter.mp hc n).trans hR

theorem filled_inter_eq_M (R : ℝ) (hR : 2 ≤ R) :
    (⋂ n, filled R n) = M := by
  ext c
  constructor
  · intro hc
    exact (mem_M_iff_bounded c).mpr ⟨R,fun n => mem_iInter.mp hc n⟩
  · intro hc
    exact mem_iInter.mpr (fun n => M_subset_filled R hR n hc)

theorem filled_closed (R : ℝ) (n : ℕ) : IsClosed (filled R n) := by
  have hc : Continuous (fun c : ℂ => orbit c (n+1)) :=
    continuous_iff_continuousAt.mpr (fun c => (orbit_hasDerivAt (n+1) c).continuousAt)
  exact isClosed_le hc.norm continuous_const

theorem M_closed : IsClosed M := isClosed_iInter (fun n => filled_closed 2 n)

def outerRemainder (R : ℝ) (n : ℕ) : Set ℂ := filled R n \ M

def collar (n : ℕ) : Set ℂ := filled 6 n \ filled 2 n

theorem outer_remainder_antitone (R : ℝ) (hR : 2 ≤ R) :
    Antitone (outerRemainder R) := by
  intro i j hij c hc
  exact ⟨filled_antitone R hR hij hc.1,hc.2⟩

theorem outer_remainder_empty_inter (R : ℝ) (hR : 2 ≤ R) :
    (⋂ n, outerRemainder R n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hM : c ∈ M := by
    rw [← filled_inter_eq_M R hR]
    exact mem_iInter.mpr (fun n => (mem_iInter.mp hc n).1)
  exact (mem_iInter.mp hc 0).2 hM

theorem outer_remainder_area_tendsto (R : ℝ) (hR : 2 ≤ R) :
    Tendsto (fun n => volume (outerRemainder R n)) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : MeasurableSet (outerRemainder R n) :=
    (filled_closed R n).measurableSet.diff M_closed.measurableSet
  have hsub : outerRemainder R 0 ⊆ Metric.closedBall (0:ℂ) R := by
    intro c hc
    have he : ‖orbit c (0+1)‖ ≤ R := hc.1
    simpa [Metric.mem_closedBall,dist_zero_right,orbit] using he
  have hfin : volume (outerRemainder R 0) ≠ ∞ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)
  have ht := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (hmeas n).nullMeasurableSet) (outer_remainder_antitone R hR) ⟨0,hfin⟩
  simpa [Function.comp_def,outer_remainder_empty_inter R hR] using ht

theorem collar_subset_remainder (n : ℕ) : collar n ⊆ outerRemainder 6 n := by
  intro c hc
  exact ⟨hc.1,fun hM => hc.2 (M_subset_filled 2 le_rfl n hM)⟩

/-- The real, actual semialgebraic collar area tends to zero. This is
unconditional, including in the event of failure of MLC. -/
theorem collar_volume_tendsto :
    Tendsto (fun n => volume (collar n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (outer_remainder_area_tendsto 6 (by norm_num))
  · intro n
    exact bot_le
  · intro n
    exact measure_mono (collar_subset_remainder n)

def collarArea (n : ℕ) : ℝ := (volume (collar n)).toReal

theorem collar_area_tendsto : Tendsto collarArea atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp collar_volume_tendsto
  change Tendsto (fun n => (volume (collar n)).toReal) atTop (𝓝 0)
  simpa only [Function.comp_def,ENNReal.toReal_zero] using ht

/-- For any function satisfying the physical polynomial readout on a
small disk about the unit circle, its image lies inside the real collar.
No assumed geometric area estimate enters this step. -/
theorem collar_disk_image (n : ℕ) (F : ℂ → ℂ) (w : ℂ) (hw : ‖w‖ = 1)
    (hread : ∀ z ∈ Metric.ball w (1/(4*((2^n:ℕ):ℝ))),
      orbit (F z) (n+1) = (4:ℂ)*z^(2^n)) :
    F '' Metric.ball w (1/(4*((2^n:ℕ):ℝ))) ⊆ collar n := by
  rintro c ⟨z,hz,rfl⟩
  let d : ℕ := 2^n
  have hd : 0 < d := by dsimp [d]; positivity
  let t : ℝ := 1/(4*(d:ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : 0 < 4*(d:ℝ))).mpr
    linarith
  have hdist : ‖z-w‖ < t := by
    simpa [Metric.mem_ball,dist_eq_norm,t,d] using hz
  have h1 := norm_sub_norm_le z w
  have h2 := norm_sub_norm_le w z
  rw [hw,norm_sub_rev w z] at h2
  rw [hw] at h1
  have hlo : 1-t ≤ ‖z‖ := by linarith
  have hhi : ‖z‖ ≤ 1+t := by linarith
  have hp1 := pow_le_pow_left₀ (sub_nonneg.mpr ht1) hlo d
  have hp2 := pow_le_pow_left₀ (norm_nonneg z) hhi d
  obtain ⟨hL,hU⟩ := collar_power_bounds d hd
  have he : ‖orbit (F z) (n+1)‖ = 4*‖z‖^d := by
    rw [hread z hz,norm_mul,norm_pow]
    have hfour : ‖(4:ℂ)‖ = (4:ℝ) := by norm_num
    rw [hfour]
  change ‖orbit (F z) (n+1)‖ ≤ 6 ∧ ¬ ‖orbit (F z) (n+1)‖ ≤ 2
  change (3:ℝ)/4 ≤ (1-t)^d at hL
  change (1+t)^d ≤ (4:ℝ)/3 at hU
  constructor <;> linarith only [he,hp1,hp2,hL,hU]


/-- Tighter actual collar containing all the conformal disk images.
A parameter can visit this annulus at most once in its critical orbit. -/
def tightCollar (n : ℕ) : Set ℂ :=
  {c | 3 ≤ ‖orbit c (n+1)‖ ∧ ‖orbit c (n+1)‖ ≤ (16:ℝ)/3}

theorem tight_collar_disk_image (n : ℕ) (F : ℂ → ℂ) (w : ℂ) (hw : ‖w‖ = 1)
    (hread : ∀ z ∈ Metric.ball w (1/(4*((2^n:ℕ):ℝ))),
      orbit (F z) (n+1) = (4:ℂ)*z^(2^n)) :
    F '' Metric.ball w (1/(4*((2^n:ℕ):ℝ))) ⊆ tightCollar n := by
  rintro c ⟨z,hz,rfl⟩
  let d : ℕ := 2^n
  have hd : 0 < d := by dsimp [d]; positivity
  let t : ℝ := 1/(4*(d:ℝ))
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : 0 < 4*(d:ℝ))).mpr
    linarith
  have hdist : ‖z-w‖ < t := by
    simpa [Metric.mem_ball,dist_eq_norm,t,d] using hz
  have h1 := norm_sub_norm_le z w
  have h2 := norm_sub_norm_le w z
  rw [hw,norm_sub_rev w z] at h2
  rw [hw] at h1
  have hlo : 1-t ≤ ‖z‖ := by linarith
  have hhi : ‖z‖ ≤ 1+t := by linarith
  have hp1 := pow_le_pow_left₀ (sub_nonneg.mpr ht1) hlo d
  have hp2 := pow_le_pow_left₀ (norm_nonneg z) hhi d
  obtain ⟨hL,hU⟩ := collar_power_bounds d hd
  have he : ‖orbit (F z) (n+1)‖ = 4*‖z‖^d := by
    rw [hread z hz,norm_mul,norm_pow]
    have hfour : ‖(4:ℂ)‖ = (4:ℝ) := by norm_num
    rw [hfour]
  change 3 ≤ ‖orbit (F z) (n+1)‖ ∧ ‖orbit (F z) (n+1)‖ ≤ (16:ℝ)/3
  change (3:ℝ)/4 ≤ (1-t)^d at hL
  change (1+t)^d ≤ (4:ℝ)/3 at hU
  constructor <;> linarith only [he,hp1,hp2,hL,hU]

theorem tight_collar_closed (n : ℕ) : IsClosed (tightCollar n) := by
  have hc : Continuous (fun c : ℂ => ‖orbit c (n+1)‖) :=
    (continuous_iff_continuousAt.mpr
      (fun c => (orbit_hasDerivAt (n+1) c).continuousAt)).norm
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem escape_three_six (c : ℂ) (n : ℕ)
    (h : 3 ≤ ‖orbit c (n+1)‖) : 6 ≤ ‖orbit c (n+1+1)‖ := by
  have hc := parameter_le_escaped c n (by linarith : 2 < ‖orbit c (n+1)‖)
  have hs := quadratic_lower c (orbit c (n+1))
  have hm := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ ‖orbit c (n+1)‖+2 by positivity)
  change 6 ≤ ‖orbit c (n+1)^2+c‖
  nlinarith only [hc,hs,hm]

theorem tight_collar_disjoint_of_lt (i j : ℕ) (hij : i < j) :
    Disjoint (tightCollar i) (tightCollar j) := by
  apply Set.disjoint_left.mpr
  intro c hi hj
  have hs := escape_three_six c i hi.1
  have hmem : c ∈ filled ((16:ℝ)/3) j := hj.2
  have hm := filled_antitone ((16:ℝ)/3) (by norm_num)
    (Nat.succ_le_of_lt hij) hmem
  change ‖orbit c (i+1+1)‖ ≤ (16:ℝ)/3 at hm
  linarith

theorem tight_collar_pairwise :
    Pairwise (fun i j => Disjoint (tightCollar i) (tightCollar j)) := by
  intro i j hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact tight_collar_disjoint_of_lt i j h
  · exact (tight_collar_disjoint_of_lt j i h).symm

theorem tight_collar_subset_ball (n : ℕ) :
    tightCollar n ⊆ Metric.closedBall (0:ℂ) ((16:ℝ)/3) := by
  intro c hc
  have hm : c ∈ filled ((16:ℝ)/3) n := hc.2
  have h0 := filled_antitone ((16:ℝ)/3) (by norm_num) (Nat.zero_le n) hm
  change ‖orbit c (0+1)‖ ≤ (16:ℝ)/3 at h0
  simpa [Metric.mem_closedBall,dist_zero_right,orbit] using h0

theorem tight_volume_sum_bound (s : Finset ℕ) :
    (∑ n ∈ s, volume (tightCollar n)) ≤
      volume (Metric.closedBall (0:ℂ) ((16:ℝ)/3)) := by
  have hp : (↑s : Set ℕ).PairwiseDisjoint tightCollar :=
    fun _ _ _ _ hij => tight_collar_pairwise hij
  rw [← measure_biUnion_finset (μ := volume) hp
    (fun n _ => (tight_collar_closed n).measurableSet)]
  exact measure_mono (iUnion₂_subset (fun n _ => tight_collar_subset_ball n))

def tightArea (n : ℕ) : ℝ := (volume (tightCollar n)).toReal

/-- One finite physical area bank, independent of the number of levels. -/
theorem tight_area_sum_bound (s : Finset ℕ) :
    (∑ n ∈ s, tightArea n) ≤
      (volume (Metric.closedBall (0:ℂ) ((16:ℝ)/3))).toReal := by
  have h := ENNReal.toReal_mono measure_closedBall_lt_top.ne (tight_volume_sum_bound s)
  rw [ENNReal.toReal_sum (fun n _ =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono (tight_collar_subset_ball n)))] at h
  exact h

/-- A generic finite reciprocal-width law. Each bad window of size k
must consume at least ε²/(C k) of the level's budget. -/
theorem reciprocal_width_budget (s : Finset ℕ) (k : ℕ → ℕ)
    (ε C B : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (hk : ∀ n ∈ s, 0 < k n)
    (hbad : ∀ n ∈ s, ε^2 ≤ C*(k n:ℝ)*tightArea n)
    (hB : (volume (Metric.closedBall (0:ℂ) ((16:ℝ)/3))).toReal ≤ B) :
    ε^2 * (∑ n ∈ s, 1/(k n:ℝ)) ≤ C*B := by
  have hterm (n : ℕ) (hn : n ∈ s) :
      ε^2*(1/(k n:ℝ)) ≤ C*tightArea n := by
    have hkn : 0 < (k n:ℝ) := by exact_mod_cast hk n hn
    rw [mul_one_div]
    apply (div_le_iff₀ hkn).mpr
    calc
      ε^2 ≤ C*(k n:ℝ)*tightArea n := hbad n hn
      _ = C*tightArea n*(k n:ℝ) := by ring
  calc
    ε^2*(∑ n ∈ s, 1/(k n:ℝ)) =
        ∑ n ∈ s, ε^2*(1/(k n:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ s, C*tightArea n := Finset.sum_le_sum hterm
    _ = C*(∑ n ∈ s, tightArea n) := by rw [Finset.mul_sum]
    _ ≤ C*B := mul_le_mul_of_nonneg_left
      ((tight_area_sum_bound s).trans hB) hC.le



/-- Multiplication by a complex number has real Jacobian equal to
the squared modulus, with the actual real two-dimensional determinant. -/
theorem complex_mul_det (z : ℂ) :
    (z • (1 : ℂ →L[ℝ] ℂ)).det = ‖z‖^2 := by
  change LinearMap.det ((z • (1 : ℂ →L[ℝ] ℂ)).toLinearMap) = _
  have h : (z • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = Algebra.lmul ℝ ℂ z := by
    ext w
    rfl
  rw [h,← Algebra.norm_apply,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]

/-- Exact area/Dirichlet energy identity for an injective holomorphic
coordinate, using actual Lebesgue measure and the real Jacobian. -/
theorem holomorphic_image_area (F F' : ℂ → ℂ) (S : Set ℂ)
    (hS : MeasurableSet S) (hd : ∀ z ∈ S, HasDerivWithinAt F (F' z) S z)
    (hi : InjOn F S) :
    (∫⁻ z in S, ENNReal.ofReal (‖F' z‖^2)) = volume (F '' S) := by
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) hS
    (fun z hz => (hd z hz).complexToReal_fderiv) hi
  have habs (z : ℂ) : |‖F' z‖^2| = ‖F' z‖^2 := abs_of_nonneg (sq_nonneg _)
  simpa only [complex_mul_det,habs] using h

def collarSource (n : ℕ) : Set ℂ :=
  ⋃ w : ℂ, ⋃ (_ : ‖w‖ = 1), Metric.ball w (1/(4*((2^n:ℕ):ℝ)))

theorem collar_source_open (n : ℕ) : IsOpen (collarSource n) :=
  isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))

theorem collar_source_image (n : ℕ) (F : ℂ → ℂ)
    (hread : ∀ z ∈ collarSource n, orbit (F z) (n+1) = (4:ℂ)*z^(2^n)) :
    F '' collarSource n ⊆ tightCollar n := by
  rintro c ⟨z,hz,rfl⟩
  obtain ⟨w,hwz⟩ := mem_iUnion.mp hz
  obtain ⟨hw,hball⟩ := mem_iUnion.mp hwz
  apply tight_collar_disk_image n F w hw _ ⟨z,hball,rfl⟩
  intro x hx
  exact hread x (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,hx⟩⟩)

/-- Actual conformal collar energy is charged to the pairwise-disjoint
critical-orbit area bank. Only the stated coordinate identity,
injectivity and differentiability are required. -/
theorem collar_source_energy (n : ℕ) (F F' : ℂ → ℂ)
    (hd : ∀ z ∈ collarSource n, HasDerivWithinAt F (F' z) (collarSource n) z)
    (hi : InjOn F (collarSource n))
    (hread : ∀ z ∈ collarSource n, orbit (F z) (n+1) = (4:ℂ)*z^(2^n)) :
    (∫⁻ z in collarSource n, ENNReal.ofReal (‖F' z‖^2)) ≤ volume (tightCollar n) := by
  rw [holomorphic_image_area F F' _ (collar_source_open n).measurableSet hd hi]
  exact measure_mono (collar_source_image n F hread)

/-- A finite all-level integral energy budget, independent of the number
of chosen levels, for actual injective holomorphic polynomial coordinates. -/
theorem collar_source_total_energy (s : Finset ℕ) (F F' : ℕ → ℂ → ℂ)
    (hd : ∀ n ∈ s, ∀ z ∈ collarSource n,
      HasDerivWithinAt (F n) (F' n z) (collarSource n) z)
    (hi : ∀ n ∈ s, InjOn (F n) (collarSource n))
    (hread : ∀ n ∈ s, ∀ z ∈ collarSource n,
      orbit (F n z) (n+1) = (4:ℂ)*z^(2^n)) :
    (∑ n ∈ s, ∫⁻ z in collarSource n, ENNReal.ofReal (‖F' n z‖^2)) ≤
      volume (Metric.closedBall (0:ℂ) ((16:ℝ)/3)) := by
  exact (Finset.sum_le_sum (fun n hn =>
    collar_source_energy n (F n) (F' n) (hd n hn) (hi n hn) (hread n hn))).trans
      (tight_volume_sum_bound s)

section Chain

variable {X : Type*} [MetricSpace X]

def edge (a : ℕ → X) (i : ℕ) : ℝ := dist (a i) (a (i+1))

def action (a : ℕ → X) (i k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (edge a (i+j))^2

theorem chain_length_le (a : ℕ → X) (i k : ℕ) :
    dist (a i) (a (i+k)) ≤ ∑ j ∈ Finset.range k, edge a (i+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (dist_triangle (a i) (a (i+k)) (a (i+k+1))).trans
      (add_le_add_left ih _)

theorem chain_energy_le (a : ℕ → X) (i k : ℕ) :
    dist (a i) (a (i+k))^2 ≤ (k:ℝ)*action a i k := by
  have h := chain_length_le a i k
  have hsq := pow_le_pow_left₀ (dist_nonneg (x := a i) (y := a (i+k))) h 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun _ : ℕ => (1:ℝ)) (fun j => edge a (i+j))
  have hcs' : (∑ j ∈ Finset.range k, edge a (i+j))^2 ≤
      (k:ℝ)*action a i k := by
    simpa [action] using hcs
  exact hsq.trans hcs'

/-- A vanishing total energy budget excludes all windows whose
size times that budget tends to zero. This conclusion is uniform
in the position of the window. -/
theorem mesoscopic_exclusion (a : ℕ → ℕ → X) (E : ℕ → ℝ)
    (K : ℕ → ℕ) (hE : ∀ n, 0 ≤ E n)
    (hlocal : ∀ n i k, k ≤ K n → action (a n) i k ≤ E n)
    (hsmall : Tendsto (fun n => (K n:ℝ)*E n) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ i k, k ≤ K n →
      dist (a n i) (a n (i+k)) < ε := by
  intro ε hε
  have he : 0 < ε^2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsmall.eventually (gt_mem_nhds he))
  refine ⟨N,?_⟩
  intro n hn i k hk
  have h1 := chain_energy_le (a n) i k
  have h2 := mul_le_mul_of_nonneg_left (hlocal n i k hk) (by positivity : 0 ≤ (k:ℝ))
  have hkR : (k:ℝ) ≤ K n := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_right hkR (hE n)
  have h4 := hN n hn
  change (K n:ℝ)*E n < ε^2 at h4
  by_contra! hbad
  have h5 := pow_le_pow_left₀ hε.le hbad 2
  linarith

end Chain
end
end NecklaceCollarAction
