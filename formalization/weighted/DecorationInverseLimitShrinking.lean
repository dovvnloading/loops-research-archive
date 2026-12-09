import DecorationCriticalCycle
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Inverse-branch limit rigidity at an exterior anchor

The actual escape potential replaces a global empty-interior premise:
every long inverse limit has image in the filled locus, but an
exterior anchor forces one image point outside its interior.
The open mapping theorem makes the limit constant.

Montel extraction for the native inverse family and its geometric
sheet construction are supplied in the written contribution. The
Lean limit theorem takes locally uniform convergence as an input.
-/

namespace DecorationInverseLimitShrinking

open Set Filter Topology Metric QuadraticEscape LoopsDecorationCriticalCycle

/-- Exact inverse escape scaling for the actual quadratic iterate. -/
theorem inverse_escape_scale (c w z : ℂ) (n : ℕ)
    (he : orbit c n w = z) :
    escape c w = weight n * escape c z := by
  have hw : weight n * (2:ℝ)^n = 1 := by
    rw [weight, ← mul_pow]
    norm_num
  calc
    escape c w = (weight n * (2:ℝ)^n) * escape c w := by rw [hw,one_mul]
    _ = weight n * escape c (orbit c n w) := by rw [escape_iterate]; ring
    _ = weight n * escape c z := by rw [he]

/-- Every inverse branch preserves the filled/exterior distinction. -/
theorem inverse_filled_iff (c w z : ℂ) (n : ℕ)
    (he : orbit c n w = z) :
    w ∈ filledLocus c ↔ z ∈ filledLocus c := by
  change escape c w = 0 ↔ escape c z = 0
  rw [inverse_escape_scale c w z n he]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (weight_pos n).ne'
  · intro h
    rw [h,mul_zero]

set_option maxHeartbeats 1000000 in
/-- A pointwise limit of longer and longer actual inverse branches
has zero escape rate. No holomorphy or boundary assumption is needed. -/
theorem inverse_limit_mem_filled (c z w : ℂ) (N : ℕ → ℕ)
    (v : ℕ → ℂ) (hN : Tendsto N atTop atTop)
    (hv : Tendsto v atTop (𝓝 w))
    (hinv : ∀ i, orbit c (N i) (v i) = z) :
    w ∈ filledLocus c := by
  have hpair : Continuous (fun x : ℂ => (c,x)) :=
    (continuous_const : Continuous (fun _ : ℂ => c)).prodMk continuous_id
  have hcont : Continuous (escape c) := by
    have hc := escape_continuous.comp hpair
    exact hc
  have hlim : Tendsto (fun i => escape c (v i)) atTop (𝓝 (escape c w)) :=
    hcont.continuousAt.tendsto.comp hv
  have hzero : Tendsto (fun i => escape c (v i)) atTop (𝓝 0) := by
    have heq : (fun i => escape c (v i)) = (fun i => weight (N i) * escape c z) :=
      funext (fun i => inverse_escape_scale c (v i) z (N i) (hinv i))
    rw [heq]
    simpa using (weight_tendsto.comp hN).mul (tendsto_const_nhds (x := escape c z))
  exact tendsto_nhds_unique hlim hzero

/-- The limit of preimages of a fixed exterior point cannot lie in the
interior of the filled locus, even if that interior is nonempty. -/
theorem inverse_exterior_limit_not_interior (c z w : ℂ) (N : ℕ → ℕ)
    (v : ℕ → ℂ) (hz : z ∉ filledLocus c)
    (hv : Tendsto v atTop (𝓝 w))
    (hinv : ∀ i, orbit c (N i) (v i) = z) :
    w ∉ interior (filledLocus c) := by
  have hclosed : IsClosed (interior (filledLocus c))ᶜ :=
    isOpen_interior.isClosed_compl
  have hmem : w ∈ (interior (filledLocus c))ᶜ :=
    hclosed.mem_of_tendsto hv (Eventually.of_forall (fun i h =>
      hz ((inverse_filled_iff c (v i) z (N i) (hinv i)).mp (interior_subset h))))
  exact hmem

/-- The analytic core: the zero escape locus need not have empty
interior. It is enough for the common inverse domain to contain one
exterior point. The locally uniform limit is automatically holomorphic. -/
theorem exterior_anchored_inverse_limit_constant (c : ℂ) (V : Set ℂ)
    (hV : IsOpen V) (hconn : IsPreconnected V)
    (a : ℂ) (ha : a ∈ V) (hext : a ∉ filledLocus c)
    (N : ℕ → ℕ) (F : ℕ → ℂ → ℂ) (h : ℂ → ℂ)
    (hN : Tendsto N atTop atTop)
    (hhol : ∀ i, DifferentiableOn ℂ (F i) V)
    (hinv : ∀ i z, z ∈ V → orbit c (N i) (F i z) = z)
    (hlim : TendstoLocallyUniformlyOn F h atTop V) :
    ∃ w, ∀ z ∈ V, h z = w := by
  have hfilled (z : ℂ) (hz : z ∈ V) : h z ∈ filledLocus c :=
    inverse_limit_mem_filled c z (h z) N (fun i => F i z) hN
      (hlim.tendsto_at hz) (fun i => hinv i z hz)
  have hboundary : h a ∉ interior (filledLocus c) :=
    inverse_exterior_limit_not_interior c a (h a) N (fun i => F i a)
      hext (hlim.tendsto_at ha) (fun i => hinv i a ha)
  have han : AnalyticOnNhd ℂ h V :=
    (hlim.differentiableOn (Eventually.of_forall hhol) hV).analyticOnNhd hV
  rcases han.is_constant_or_isOpen hconn with hconst | hopen
  · exact hconst
  · have hsub : h '' V ⊆ filledLocus c := by
      rintro _ ⟨z,hz,rfl⟩
      exact hfilled z hz
    have ho : IsOpen (h '' V) := hopen V Subset.rfl hV
    exact False.elim (hboundary (interior_maximal hsub ho ⟨a,ha,rfl⟩))

/-- Every such convergent inverse sequence has vanishing pairwise
diameter on each compact subcarrier of the common domain. -/
theorem exterior_anchored_inverse_limit_shrinks (c : ℂ) (V T : Set ℂ)
    (hV : IsOpen V) (hconn : IsPreconnected V)
    (a : ℂ) (ha : a ∈ V) (hext : a ∉ filledLocus c)
    (hT : IsCompact T) (hTV : T ⊆ V)
    (N : ℕ → ℕ) (F : ℕ → ℂ → ℂ) (h : ℂ → ℂ)
    (hN : Tendsto N atTop atTop)
    (hhol : ∀ i, DifferentiableOn ℂ (F i) V)
    (hinv : ∀ i z, z ∈ V → orbit c (N i) (F i z) = z)
    (hlim : TendstoLocallyUniformlyOn F h atTop V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M, ∀ i ≥ M, ∀ x ∈ T, ∀ y ∈ T, dist (F i x) (F i y) < ε := by
  obtain ⟨w,hw⟩ := exterior_anchored_inverse_limit_constant c V hV hconn
    a ha hext N F h hN hhol hinv hlim
  have huni : TendstoUniformlyOn F h atTop T :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hlim T hTV hT
  have hevent := (Metric.tendstoUniformlyOn_iff.mp huni) (ε/2) (by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hevent
  refine ⟨M,?_⟩
  intro i hi x hx y hy
  have hx' := hM i hi x hx
  have hy' := hM i hi y hy
  rw [hw x (hTV hx)] at hx'
  rw [hw y (hTV hy)] at hy'
  have ht := dist_triangle (F i x) w (F i y)
  rw [dist_comm (F i x) w] at ht
  linarith

/-- A sequence with a uniform positive diameter witness cannot have
a locally uniform limit. Together with classical Montel on a bounded
inverse family this is the uniform-shrinking contradiction. -/
theorem exterior_anchor_rules_out_large_limit (c : ℂ) (V T : Set ℂ)
    (hV : IsOpen V) (hconn : IsPreconnected V)
    (a : ℂ) (ha : a ∈ V) (hext : a ∉ filledLocus c)
    (hT : IsCompact T) (hTV : T ⊆ V)
    (N : ℕ → ℕ) (F : ℕ → ℂ → ℂ) (h : ℂ → ℂ)
    (hN : Tendsto N atTop atTop)
    (hhol : ∀ i, DifferentiableOn ℂ (F i) V)
    (hinv : ∀ i z, z ∈ V → orbit c (N i) (F i z) = z)
    (ε : ℝ) (hε : 0 < ε)
    (hbad : ∀ i, ∃ x ∈ T, ∃ y ∈ T, ε ≤ dist (F i x) (F i y)) :
    ¬ TendstoLocallyUniformlyOn F h atTop V := by
  intro hlim
  obtain ⟨M,hM⟩ := exterior_anchored_inverse_limit_shrinks c V T hV hconn
    a ha hext hT hTV N F h hN hhol hinv hlim ε hε
  obtain ⟨x,hx,y,hy,hxy⟩ := hbad M
  exact (not_lt_of_ge hxy) (hM M le_rfl x hx y hy)

/-- If whole physical cylinders shrink to a point, their nested exterior
trace closures have exactly the same singleton intersection even when
some stages contain open Fatou regions. No stagewise exterior density
or empty-interior premise is needed. -/
theorem singleton_end_exterior_limit (c : ℂ) (Q : ℕ → Set ℂ) (z : ℂ)
    (hc : ∀ n, IsCompact (Q n)) (ha : Antitone Q)
    (hne : ∀ n, (Q n \ filledLocus c).Nonempty)
    (hend : (⋂ n, Q n) = {z}) :
    (⋂ n, closure (Q n \ filledLocus c)) = {z} := by
  let K : ℕ → Set ℂ := fun n => closure (Q n \ filledLocus c)
  have hsub (n : ℕ) : K n ⊆ Q n := closure_minimal diff_subset (hc n).isClosed
  have hKc (n : ℕ) : IsCompact (K n) :=
    (hc n).of_isClosed_subset isClosed_closure (hsub n)
  have hKn (n : ℕ) : (K n).Nonempty := (hne n).mono subset_closure
  have hKm : Antitone K := by
    intro i j hij
    apply closure_mono
    intro x hx
    exact ⟨ha hij hx.1,hx.2⟩
  have hd : Directed (· ⊇ ·) K := by
    intro i j
    exact ⟨max i j,hKm (le_max_left i j),hKm (le_max_right i j)⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hKn hKc (fun n => (hKc n).isClosed)
  have hI : (⋂ n, K n) ⊆ {z} := by
    rw [← hend]
    intro x hx
    exact mem_iInter.mpr (fun n => hsub n (mem_iInter.mp hx n))
  have hwz : w = z := mem_singleton_iff.mp (hI hw)
  change (⋂ n, K n) = {z}
  apply Subset.antisymm hI
  intro x hx
  rw [mem_singleton_iff.mp hx,← hwz]
  exact hw

/-- The exact exterior-coordinate identity turns the previous theorem
into the singleton trace hypothesis consumed by signed transport. -/
theorem singleton_physical_end_to_chart (c : ℂ)
    {X : Type*} [MetricSpace X] (ψ : X × ℝ → ℂ)
    (Q : ℕ → Set ℂ) (A : ℕ → Set X) (H : ℕ → ℝ) (z : ℂ)
    (hc : ∀ n, IsCompact (Q n)) (ha : Antitone Q)
    (hne : ∀ n, (Q n \ filledLocus c).Nonempty)
    (htrace : ∀ n, ψ '' PrimeEndSectorFilters.trace (A n) (H n) =
      Q n \ filledLocus c)
    (hend : (⋂ n, Q n) = {z}) :
    (⋂ n, closure (ψ '' PrimeEndSectorFilters.trace (A n) (H n))) = {z} := by
  simp only [htrace]
  exact singleton_end_exterior_limit c Q z hc ha hne hend

end DecorationInverseLimitShrinking
