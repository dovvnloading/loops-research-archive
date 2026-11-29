import QuadraticUniformInverseDisks
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Actual normalized selected-return charts

The source and target affine scales are supplied data, not new
normalizations chosen to make a sequence compact. The local power
coordinate describes the entire prescribed restriction over a disk.
The unified source's psi-ql/sectorial atlas, cover and Value
realization is a separate issue, not an inference from this module.
-/

namespace H3NormalizedReturnAtlas

open Set Function Filter
open scoped Topology
open LoopsQuadraticTransversality LoopsQuadraticCylinderCensus
open LoopsQuadraticInverseGraphMatching LoopsQuadraticInverseHistoryCompactness

noncomputable section

abbrev ClosedDisk := Metric.closedBall (0 : ℂ) 1
abbrev DiskFunction := BoundedContinuousFunction (↥ClosedDisk) ℂ

def diskZero : ClosedDisk := ⟨0, by simp⟩

def diskExtend (f : DiskFunction) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then f ⟨z,hz⟩ else 0

theorem diskExtend_coe (f : DiskFunction) (z : ClosedDisk) :
    diskExtend f z = f z := by
  simp [diskExtend,z.property]

theorem diskExtend_zero (f : DiskFunction) :
    diskExtend f 0 = f diskZero := diskExtend_coe f diskZero

/-- The actual return on a prescribed, normalized physical restriction. -/
structure SelectedReturn where
  c : ℂ
  depth : ℕ
  origin : ℂ
  sourceScale : ℂ
  targetScale : ℂ
  source : Set ℂ
  degree : ℕ

def SelectedReturn.map (R : SelectedReturn) (z : ℂ) : ℂ :=
  (returnOrbit R.c (R.origin+R.sourceScale*z) R.depth -
    returnOrbit R.c R.origin R.depth)/R.targetScale

/-- No change of the source domain, scales, or degree is allowed. -/
def SelectedReturn.realizes (R : SelectedReturn) (f : DiskFunction) : Prop :=
  0 < R.depth ∧ R.sourceScale ≠ 0 ∧ R.targetScale ≠ 0 ∧
  (R.degree = 1 ∨ R.degree = 2) ∧
  IsOpen R.source ∧ (0 : ℂ) ∈ R.source ∧
  MapsTo R.map R.source (Metric.ball 0 1) ∧
  AnalyticOnNhd ℂ (diskExtend f) (Metric.ball 0 1) ∧
  f diskZero = 0 ∧
  ∀ w ∈ Metric.ball (0:ℂ) 1, ∀ z : ℂ,
    (z ∈ R.source ∧ R.map z = w) ↔ z^R.degree = diskExtend f w

/-- The quantitative bounds are in the declared normalized coordinates. -/
def diskBounds (M m : ℝ) : Set DiskFunction :=
  {f | f diskZero = 0 ∧ ∀ u v : ClosedDisk,
    dist (f u) (f v) ≤ M*dist u v ∧ m*dist u v ≤ dist (f u) (f v)}

theorem diskBounds_closed (M m : ℝ) : IsClosed (diskBounds M m) := by
  let A : Set DiskFunction := {f | f diskZero = 0}
  let B (u v : ClosedDisk) : Set DiskFunction :=
    {f | dist (f u) (f v) ≤ M*dist u v ∧ m*dist u v ≤ dist (f u) (f v)}
  have hA : IsClosed A :=
    isClosed_eq (BoundedContinuousFunction.lipschitz_eval_const diskZero).continuous continuous_const
  have hB (u v : ClosedDisk) : IsClosed (B u v) := by
    have hd : Continuous (fun f : DiskFunction => dist (f u) (f v)) :=
      (BoundedContinuousFunction.lipschitz_eval_const u).continuous.dist
        (BoundedContinuousFunction.lipschitz_eval_const v).continuous
    exact (isClosed_le hd continuous_const).inter (isClosed_le continuous_const hd)
  have he : diskBounds M m = A ∩ ⋂ u : ClosedDisk, ⋂ v : ClosedDisk, B u v := by
    ext f
    simp [diskBounds,A,B]
  rw [he]
  exact hA.inter (isClosed_iInter fun u => isClosed_iInter fun v => hB u v)

theorem diskBounds_compact (M m : ℝ) (hM : 0 ≤ M) :
    IsCompact (diskBounds M m) := by
  letI : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : ℂ) M)
    (isCompact_closedBall _ _) (diskBounds M m) (diskBounds_closed M m)
  · intro f u hf
    have hu : dist u diskZero ≤ 1 := by
      change dist (u : ℂ) 0 ≤ 1
      exact u.property
    rw [Metric.mem_closedBall,← hf.1]
    exact ((hf.2 u diskZero).1).trans (by simpa using mul_le_mul_of_nonneg_left hu hM)
  · intro x
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    let δ := ε/(M+1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hE : (M+1)*δ = ε := by
      dsimp [δ]
      field_simp
    refine ⟨Metric.ball x (δ/2), Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (half_pos hδ)), ?_⟩
    intro u hu v hv f
    have huv : dist u v < δ := by
      have ht := dist_triangle u x v
      rw [dist_comm x v] at ht
      exact lt_of_le_of_lt ht (by
        have hu' := Metric.mem_ball.mp hu
        have hv' := Metric.mem_ball.mp hv
        linarith)
    have hle := (f.property.2 u v).1.trans (mul_le_mul_of_nonneg_left huv.le hM)
    have hstrict : M*δ < ε := by linarith [hE]
    exact hle.trans_lt hstrict

theorem diskBounds_injOn (M m : ℝ) (hm : 0 < m) (f : DiskFunction)
    (hf : f ∈ diskBounds M m) :
    InjOn (diskExtend f) (Metric.ball (0:ℂ) 1) := by
  intro x hx y hy he
  let u : ClosedDisk := ⟨x,Metric.ball_subset_closedBall hx⟩
  let v : ClosedDisk := ⟨y,Metric.ball_subset_closedBall hy⟩
  have he' : f u = f v := by
    simpa only [← diskExtend_coe] using he
  have hl := (hf.2 u v).2
  rw [he',dist_self] at hl
  have hd : dist u v = 0 := by
    by_contra h
    have hp := mul_pos hm (lt_of_le_of_ne dist_nonneg (Ne.symm h))
    linarith
  exact congrArg Subtype.val (dist_eq_zero.mp hd)

theorem disk_uniform_analytic_limit (f : ℕ → DiskFunction) (g : DiskFunction)
    (hl : Tendsto f atTop (𝓝 g))
    (ha : ∀ j, AnalyticOnNhd ℂ (diskExtend (f j)) (Metric.ball (0:ℂ) 1)) :
    AnalyticOnNhd ℂ (diskExtend g) (Metric.ball (0:ℂ) 1) := by
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hl
  have hU : TendstoUniformlyOn (fun j => diskExtend (f j)) (diskExtend g) atTop
      (Metric.ball (0:ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with j hj z hz
    let w : ClosedDisk := ⟨z,Metric.ball_subset_closedBall hz⟩
    have hw := hj w
    simpa only [← diskExtend_coe] using hw
  exact (hU.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun j => (ha j).differentiableOn) Metric.isOpen_ball).analyticOnNhd
      Metric.isOpen_ball

/-- This is the named *quantitative* part for prescribed disk returns.
No limit or subsequence is in its statement. Each fixed label has its
own positive constants, uniform in all checkpoints. -/
def H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY
    (R : ℕ → ℕ → SelectedReturn) : Prop :=
  ∃ (M m : ℕ → ℝ), (∀ k, 0 < m k ∧ 0 ≤ M k) ∧
    ∀ j k, ∃ f : DiskFunction, (R j k).realizes f ∧ f ∈ diskBounds (M k) (m k)

/-- The actual normalized chart compactness clause, including exact
realization at every finite checkpoint. The limit is an analytic
noncollapsed power-coordinate graph at each label. -/
def NormalizedGraphCompactness (R : ℕ → ℕ → SelectedReturn) : Prop :=
  ∃ (f : ℕ → ℕ → DiskFunction) (g : ℕ → DiskFunction) (φ : ℕ → ℕ),
    StrictMono φ ∧ (∀ j k, (R j k).realizes (f j k)) ∧
    Tendsto (fun j => f (φ j)) atTop (𝓝 g) ∧
    ∀ k, AnalyticOnNhd ℂ (diskExtend (g k)) (Metric.ball (0:ℂ) 1) ∧
      InjOn (diskExtend (g k)) (Metric.ball (0:ℂ) 1) ∧ g k diskZero = 0 ∧
      ∃ M m : ℝ, 0 < m ∧ 0 ≤ M ∧ g k ∈ diskBounds M m

theorem normalized_graph_compactness_of_uniform
    (R : ℕ → ℕ → SelectedReturn)
    (h : H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY R) :
    NormalizedGraphCompactness R := by
  obtain ⟨M,m,hpos,h⟩ := h
  choose f hf using h
  let A : Set (ℕ → DiskFunction) := Set.pi Set.univ (fun k => diskBounds (M k) (m k))
  have hA : IsCompact A :=
    isCompact_univ_pi fun k => diskBounds_compact (M k) (m k) (hpos k).2
  have hm (j : ℕ) : f j ∈ A := Set.mem_univ_pi.mpr fun k => (hf j k).2
  obtain ⟨g,hg,φ,hφ,hlim⟩ := hA.tendsto_subseq hm
  refine ⟨f,g,φ,hφ,fun j k => (hf j k).1,hlim,?_⟩
  intro k
  have hl : Tendsto (fun j => f (φ j) k) atTop (𝓝 (g k)) :=
    (continuous_apply k).continuousAt.tendsto.comp hlim
  have hb := Set.mem_univ_pi.mp hg k
  exact ⟨disk_uniform_analytic_limit _ _ hl (fun j => (hf (φ j) k).1.2.2.2.2.2.2.2.1),
    diskBounds_injOn _ _ (hpos k).1 _ hb,hb.1,M k,m k,(hpos k).1,(hpos k).2,hb⟩

/-- Use the previous actual quadratic-history extraction, on a product
with the compact chart family and the already compact exact side-state.
Every countably labeled analytic graph and the ambient history converge
on ONE subsequence. -/
theorem joint_normalized_atlas_limit {S : Type*} [TopologicalSpace S]
    [FirstCountableTopology S] (K : Set S) (hK : IsCompact K)
    (s : ℕ → S) (hs : ∀ j, s j ∈ K)
    (c x : ℕ → ℂ) (n : ℕ → ℕ) (C R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (hRC : R₀+C ≤ R₀^2) (hc : ∀ j, ‖c j‖ ≤ C)
    (hx : ∀ j, ‖returnOrbit (c j) (x j) (n j)‖ ≤ R₀)
    (R : ℕ → ℕ → SelectedReturn)
    (h : H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY R) :
    ∃ (f : ℕ → ℕ → DiskFunction) (g : ℕ → DiskFunction)
      (p : ℂ × (ℕ → ℂ)) (t : S) (φ : ℕ → ℕ),
      StrictMono φ ∧ p ∈ boundedHistories C R₀ ∧ t ∈ K ∧
      (∀ j k, (R j k).realizes (f j k)) ∧
      Tendsto (fun j => ((c (φ j),extendHistory (c (φ j)) (x (φ j)) (n (φ j))),
        (f (φ j),s (φ j)))) atTop (𝓝 (p,(g,t))) ∧
      (∀ k, AnalyticOnNhd ℂ (diskExtend (g k)) (Metric.ball (0:ℂ) 1) ∧
        InjOn (diskExtend (g k)) (Metric.ball (0:ℂ) 1) ∧ g k diskZero = 0 ∧
        ∃ M m : ℝ, 0 < m ∧ 0 ≤ M ∧ g k ∈ diskBounds M m) ∧
      (∀ k ε, 0 < ε → ∀ᶠ j in atTop,
        ∀ q ∈ pairedLeaves (c (φ j)) p.1 k
          (returnOrbit (c (φ j)) (x (φ j)) (n (φ j))) (p.2 0), ‖q.1-q.2‖ < ε) := by
  obtain ⟨M,m,hpos,h⟩ := h
  choose f hf using h
  let A : Set (ℕ → DiskFunction) := Set.pi Set.univ (fun k => diskBounds (M k) (m k))
  have hA : IsCompact A :=
    isCompact_univ_pi fun k => diskBounds_compact (M k) (m k) (hpos k).2
  have hm (j : ℕ) : (f j,s j) ∈ A ×ˢ K :=
    ⟨Set.mem_univ_pi.mpr fun k => (hf j k).2,hs j⟩
  obtain ⟨q,hq,φ,hφ,hlim⟩ := joint_history_limit (A ×ˢ K) (hA.prod hK)
    (fun j => (f j,s j)) hm c x n C R₀ hR₀ hRC hc hx
  rcases q with ⟨p,g,t⟩
  refine ⟨f,g,p,t,φ,hφ,hq.1,hq.2.2,fun j k => (hf j k).1,hlim,?_,?_⟩
  · intro k
    have hl : Tendsto (fun j => f (φ j) k) atTop (𝓝 (g k)) :=
      ((continuous_apply k).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hlim
    have hb := Set.mem_univ_pi.mp hq.2.1 k
    exact ⟨disk_uniform_analytic_limit _ _ hl (fun j => (hf (φ j) k).1.2.2.2.2.2.2.2.1),
      diskBounds_injOn _ _ (hpos k).1 _ hb,hb.1,M k,m k,(hpos k).1,(hpos k).2,hb⟩
  · have hcl : Tendsto (fun j => c (φ j)) atTop (𝓝 p.1) :=
      (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hlim
    have htl : Tendsto (fun j => extendHistory (c (φ j)) (x (φ j)) (n (φ j)) 0)
        atTop (𝓝 (p.2 0)) :=
      ((continuous_apply 0).comp (continuous_snd.comp continuous_fst)).continuousAt.tendsto.comp hlim
    have hz (j : ℕ) : extendHistory (c (φ j)) (x (φ j)) (n (φ j)) 0 =
        returnOrbit (c (φ j)) (x (φ j)) (n (φ j)) := by
      rw [extendHistory_prefix _ _ _ _ (Nat.zero_le _),Nat.sub_zero]
    have ht : Tendsto (fun j => returnOrbit (c (φ j)) (x (φ j)) (n (φ j)))
        atTop (𝓝 (p.2 0)) := by simpa only [hz] using htl
    intro k ε hε
    exact pairedLeaves_eventually_close _ _ _ _ hcl ht k ε hε

/-- Marked graph incidences survive convergence even when the marked
point moves. This preserves actual interior coordinate labels and does
not identify distinct prime ends by their planar landing points. -/
theorem marked_graph_incidence_limit (d : ℕ)
    (f : ℕ → DiskFunction) (g : DiskFunction) (z : ℕ → ℂ)
    (w : ℕ → ClosedDisk) (z₀ : ℂ) (w₀ : ClosedDisk)
    (hf : Tendsto f atTop (𝓝 g)) (hz : Tendsto z atTop (𝓝 z₀))
    (hw : Tendsto w atTop (𝓝 w₀)) (he : ∀ j, z j^d = f j (w j)) :
    z₀^d = g w₀ := by
  have hleft : Tendsto (fun j => z j^d) atTop (𝓝 (z₀^d)) := hz.pow d
  have heval : Continuous (fun p : DiskFunction × ClosedDisk => p.1 p.2) :=
    ContinuousEval.continuous_eval
  have hright : Tendsto (fun j => f j (w j)) atTop (𝓝 (g w₀)) :=
    heval.continuousAt.tendsto.comp (hf.prodMk_nhds hw)
  have hfun : (fun j => z j^d) = (fun j => f j (w j)) := funext he
  rw [hfun] at hleft
  exact tendsto_nhds_unique hleft hright

end
end H3NormalizedReturnAtlas
