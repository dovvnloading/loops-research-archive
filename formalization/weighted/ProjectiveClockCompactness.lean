import ProjectiveClockHolonomy
import QuadraticMixedSusceptibilityMLC

/-!
# Compact projective defects and the actual Mandelbrot fiber endpoint

The observation space contains four independent projective matrices and
three independent five-point probe sets. Positive determinant and probe
separation bounds exclude two different degenerations. A small-defect
sequence with fixed bounds gives the exact three-edge conclusion by an
ordinary compact minimum argument. The protected-tower realization of
this observation hypothesis is not assumed to hold.
-/

namespace ProjectiveClockHolonomy

open Set Filter Topology
open scoped BigOperators

noncomputable section

abbrev ClockData := (Fin 4 → Fin 4 → ℂ) × (Fin 3 → Fin 5 → ℂ)

def frame (w : ClockData) (j : Fin 4) : Frame :=
  ⟨w.1 j 0, w.1 j 1, w.1 j 2, w.1 j 3⟩

def clockResidual (c d : ℂ) (w : ClockData) (j : Fin 3) (i : Fin 5) : ℂ :=
  residual c d (frame w j.castSucc) (frame w j.succ) (w.2 j i) 1

def defect (c d : ℂ) (w : ClockData) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 5, ‖clockResidual c d w j i‖

theorem frame_entry_continuous (j k : Fin 4) :
    Continuous (fun w : ClockData => w.1 j k) :=
  (continuous_apply k).comp ((continuous_apply j).comp continuous_fst)

theorem probe_entry_continuous (j : Fin 3) (i : Fin 5) :
    Continuous (fun w : ClockData => w.2 j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp continuous_snd)

theorem frame_det_continuous (j : Fin 4) :
    Continuous (fun w : ClockData => det (frame w j)) := by
  simp only [det, frame]
  exact ((frame_entry_continuous j 0).mul (frame_entry_continuous j 3)).sub
    ((frame_entry_continuous j 1).mul (frame_entry_continuous j 2))

theorem clockResidual_continuous (c d : ℂ) (j : Fin 3) (i : Fin 5) :
    Continuous (fun w => clockResidual c d w j i) := by
  simp only [clockResidual, residual, wedge, act, quadratic, frame, Prod.fst, Prod.snd]
  have h0 := frame_entry_continuous j.castSucc 0
  have h1 := frame_entry_continuous j.castSucc 1
  have h2 := frame_entry_continuous j.castSucc 2
  have h3 := frame_entry_continuous j.castSucc 3
  have h4 := frame_entry_continuous j.succ 0
  have h5 := frame_entry_continuous j.succ 1
  have h6 := frame_entry_continuous j.succ 2
  have h7 := frame_entry_continuous j.succ 3
  have h8 := probe_entry_continuous j i
  fun_prop

theorem defect_continuous (c d : ℂ) : Continuous (defect c d) := by
  unfold defect
  exact continuous_finset_sum _ (fun j _ =>
    continuous_finset_sum _ (fun i _ => (clockResidual_continuous c d j i).norm))

theorem defect_nonneg (c d : ℂ) (w : ClockData) : 0 ≤ defect c d w := by
  unfold defect
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => norm_nonneg _))

theorem residual_le_defect (c d : ℂ) (w : ClockData) (j : Fin 3) (i : Fin 5) :
    ‖clockResidual c d w j i‖ ≤ defect c d w := by
  calc
    _ ≤ ∑ k : Fin 5, ‖clockResidual c d w j k‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ defect c d w :=
      Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg _)) (Finset.mem_univ j)

theorem defect_zero_rigid (c d : ℂ) (w : ClockData)
    (hd : ∀ j, det (frame w j) ≠ 0)
    (hi : ∀ j, Function.Injective (w.2 j))
    (he : defect c d w = 0) : c = d := by
  have hz (j : Fin 3) (i : Fin 5) : clockResidual c d w j i = 0 := by
    have h := residual_le_defect c d w j i
    rw [he] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  exact three_probe_edges_rigid c d (frame w 0) (frame w 1) (frame w 2) (frame w 3)
    (hd 0) (hd 1) (hd 2) (hd 3) (w.2 0) (w.2 1) (w.2 2)
    (hi 0) (hi 1) (hi 2) (fun i => hz 0 i) (fun i => hz 1 i) (fun i => hz 2 i)

/-- No unequal parameters have arbitrarily small defects on a compact set
of nonsingular frames with five distinct probes on each edge. -/
theorem compact_defect_gap (c d : ℂ) (hcd : c ≠ d)
    (K : Set ClockData) (hK : IsCompact K)
    (hd : ∀ w ∈ K, ∀ j, det (frame w j) ≠ 0)
    (hi : ∀ w ∈ K, ∀ j, Function.Injective (w.2 j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ K, ε ≤ defect c d w := by
  apply hK.exists_forall_le' (defect_continuous c d).continuousOn
  intro w hw
  apply lt_of_le_of_ne (defect_nonneg c d w)
  intro he
  exact hcd (defect_zero_rigid c d w (hd w hw) (hi w hw) he.symm)

/-- All coordinates are bounded, all frame determinants stay away from
zero, and every edge retains five separated probes. -/
def Good (R δ η : ℝ) : Set ClockData :=
  (Metric.closedBall 0 R ∩
    (⋂ j : Fin 4, {w : ClockData | δ ≤ ‖det (frame w j)‖})) ∩
    (⋂ j : Fin 3, ⋂ i : Fin 5, ⋂ k : Fin 5,
      {w : ClockData | i ≠ k → η ≤ ‖w.2 j i-w.2 j k‖})

theorem good_compact (R δ η : ℝ) : IsCompact (Good R δ η) := by
  apply (isCompact_closedBall (0 : ClockData) R).of_isClosed_subset
  · unfold Good
    apply IsClosed.inter
    · apply IsClosed.inter
      · exact Metric.isClosed_closedBall
      · exact isClosed_iInter (fun j => isClosed_le continuous_const
          (frame_det_continuous j).norm)
    · refine isClosed_iInter (fun j => isClosed_iInter (fun i =>
        isClosed_iInter (fun k => ?_)))
      by_cases h : i = k
      · simp [h]
      · simp only [h, not_false_eq_true, true_implies]
        exact isClosed_le continuous_const
          ((probe_entry_continuous j i).sub (probe_entry_continuous j k)).norm
  · intro w hw
    exact hw.1.1

theorem good_det (R δ η : ℝ) (hδ : 0 < δ) (w : ClockData) (hw : w ∈ Good R δ η) :
    ∀ j, det (frame w j) ≠ 0 := by
  intro j hz
  have h := Set.mem_iInter.mp hw.1.2 j
  change δ ≤ ‖det (frame w j)‖ at h
  rw [hz,norm_zero] at h
  exact (not_le_of_gt hδ) h

theorem good_probes (R δ η : ℝ) (hη : 0 < η) (w : ClockData) (hw : w ∈ Good R δ η) :
    ∀ j, Function.Injective (w.2 j) := by
  intro j i k he
  by_contra hn
  have h := Set.mem_iInter.mp
    (Set.mem_iInter.mp (Set.mem_iInter.mp hw.2 j) i) k
  change i ≠ k → η ≤ ‖w.2 j i-w.2 j k‖ at h
  have hh := h hn
  rw [he,sub_self,norm_zero] at hh
  exact (not_le_of_gt hη) hh

/-- The finite projective comparison with errors tending to zero.
The same positive separation bounds are used for every tolerance. -/
def ApproxClock (c d : ℂ) : Prop :=
  ∃ R δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∃ w ∈ Good R δ η, defect c d w < ε

theorem parameter_eq_of_approxClock (c d : ℂ) (h : ApproxClock c d) : c = d := by
  obtain ⟨R,δ,η,hδ,hη,ha⟩ := h
  by_contra hn
  obtain ⟨ε,hε,hgap⟩ := compact_defect_gap c d hn (Good R δ η)
    (good_compact R δ η) (good_det R δ η hδ) (good_probes R δ η hη)
  obtain ⟨w,hw,he⟩ := ha ε hε
  exact (not_lt_of_ge (hgap w hw)) he

/-- Rank collapse is a genuine obstruction, even with distinct bounded probes. -/
theorem collapsed_frame_residual (c e z : ℂ) :
    residual c 0 (affine e 0) (affine e 0) z 1 = e*(z^2+c)-e^2*z^2 := by
  simp [residual, act, quadratic, wedge, affine] <;> ring

/-- Probe collapse is independent of determinant collapse. For c=0,d=-1,
use the frames z,z-1,z,z-1 and probes near zero. The first and third
edges are exact; the middle residual is 2z. -/
theorem clustered_middle_residual (z : ℂ) :
    residual 0 (-1) (affine 1 (-1)) (affine 1 0) z 1 = 2*z := by
  simp [residual, act, quadratic, wedge, affine] <;> ring

theorem reset_alias (c d : ℂ) :
    Compatible c d (affine 1 0) (affine 1 (d-c)) :=
  affine_step c d 1 1 (d-c) (by ring) (by ring)

abbrev Mandelbrot := QuadraticMixedSusceptibility.mandelbrot

def ProjectiveFiber {Y : Type*} (q : Mandelbrot → Y) (c : Mandelbrot) : Prop :=
  ∀ d : Mandelbrot, q d = q c → ApproxClock (c : ℂ) (d : ℂ)

theorem singleton_fiber_of_projective {Y : Type*}
    (q : Mandelbrot → Y) (c : Mandelbrot) (h : ProjectiveFiber q c) :
    q ⁻¹' ({q c} : Set Y) = {c} := by
  ext d
  constructor
  · intro hd
    have hd' : q d = q c := hd
    exact Set.mem_singleton_iff.mpr
      (Subtype.ext (parameter_eq_of_approxClock (c : ℂ) (d : ℂ) (h d hd')).symm)
  · intro hd
    have he : d = c := hd
    subst d
    rfl

/-- Actual connected relative neighborhoods, conditional on the supplied
monotone quotient and its projective comparison property at the fiber. -/
theorem connected_basis_of_projective {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : Mandelbrot → Y) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hf : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    (c : Mandelbrot) (h : ProjectiveFiber q c) :
    ∀ U ∈ 𝓝 c, ∃ V : Set Mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V :=
  LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber
    q hq hsurj hf c (singleton_fiber_of_projective q c h)

end
end ProjectiveClockHolonomy
