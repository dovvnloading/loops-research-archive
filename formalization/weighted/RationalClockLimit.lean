import RationalClockCancellation
import QuadraticMixedSusceptibilityMLC

/-!
# One-anchor compactness for degenerate rational clocks

Finite coefficient arrays can converge to pairs with common factors,
zero leading coefficients and base points. We intentionally impose no
resultant lower bound. The raw pair must remain live at each clock.
A single nonzero initial evaluation wedge suffices; all common factors
are cancelled after taking the exact limit.
-/

namespace PolynomialClockDelay

open Polynomial Set Filter Topology
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def coeffPoly {B : ℕ} (a : Fin (B+1) → ℂ) : P :=
  ∑ i : Fin (B+1), monomial i.val (a i)

theorem coeffPoly_degree {B : ℕ} (a : Fin (B+1) → ℂ) :
    (coeffPoly a).natDegree ≤ B := by
  unfold coeffPoly
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_monomial,if_neg]
  omega

theorem coeffPoly_eval {B : ℕ} (a : Fin (B+1) → ℂ) (z : ℂ) :
    (coeffPoly a).eval z = ∑ i : Fin (B+1), a i*z^i.val := by
  simp [coeffPoly,eval_finsetSum,eval_monomial]

theorem coeffPoly_eval_continuous {B : ℕ} {X : Type*} [TopologicalSpace X]
    (a : X → Fin (B+1) → ℂ) (ha : Continuous a) (z : X → ℂ)
    (hz : Continuous z) : Continuous (fun w => (coeffPoly (a w)).eval (z w)) := by
  simp only [coeffPoly_eval]
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp ha).mul (hz.pow i.val))

abbrev Obs (L B : ℕ) :=
  (Fin (L+1) → Fin 2 → Fin (B+1) → ℂ) × (Fin L → Fin (4*B+1) → ℂ)

def obsFrame {L B : ℕ} (w : Obs L B) (j : Fin (L+1)) : RawFrame :=
  (coeffPoly (w.1 j 0),coeffPoly (w.1 j 1))

theorem obsFrame_degree {L B : ℕ} (w : Obs L B) (j : Fin (L+1)) :
    rawDegree (obsFrame w j) ≤ B :=
  max_le (coeffPoly_degree _) (coeffPoly_degree _)

theorem coeff_entry_continuous {L B : ℕ} (j : Fin (L+1)) (s : Fin 2) :
    Continuous (fun w : Obs L B => w.1 j s) :=
  (continuous_apply s).comp ((continuous_apply j).comp continuous_fst)

theorem probe_continuous {L B : ℕ} (j : Fin L) (i : Fin (4*B+1)) :
    Continuous (fun w : Obs L B => w.2 j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp continuous_snd)

def obsResidual {L B : ℕ} (c d : ℂ) (w : Obs L B) (j : Fin L)
    (i : Fin (4*B+1)) : ℂ :=
  rawResidual c d (obsFrame w j.castSucc) (obsFrame w j.succ) (w.2 j i)

theorem obsResidual_continuous {L B : ℕ} (c d : ℂ) (j : Fin L)
    (i : Fin (4*B+1)) : Continuous (fun w : Obs L B => obsResidual c d w j i) := by
  have hz := probe_continuous j i
  have hf : Continuous (fun w : Obs L B => (w.2 j i)^2+c) :=
    (hz.pow 2).add continuous_const
  have ha := coeffPoly_eval_continuous _ (coeff_entry_continuous j.castSucc 0) _ hz
  have hb := coeffPoly_eval_continuous _ (coeff_entry_continuous j.castSucc 1) _ hz
  have hA := coeffPoly_eval_continuous _ (coeff_entry_continuous j.succ 0) _ hf
  have hB := coeffPoly_eval_continuous _ (coeff_entry_continuous j.succ 1) _ hf
  simp only [obsResidual,rawResidual,obsFrame,Prod.fst,Prod.snd]
  exact (hA.mul (hb.pow 2)).sub
    (((ha.pow 2).add (continuous_const.mul (hb.pow 2))).mul hB)

def obsDefect {L B : ℕ} (c d : ℂ) (w : Obs L B) : ℝ :=
  ∑ j : Fin L, ∑ i : Fin (4*B+1), ‖obsResidual c d w j i‖

theorem obsDefect_continuous {L B : ℕ} (c d : ℂ) :
    Continuous (obsDefect (L:=L) (B:=B) c d) := by
  unfold obsDefect
  exact continuous_finsetSum _ (fun j _ =>
    continuous_finsetSum _ (fun i _ => (obsResidual_continuous c d j i).norm))

theorem obsDefect_nonneg {L B : ℕ} (c d : ℂ) (w : Obs L B) :
    0 ≤ obsDefect c d w := by
  unfold obsDefect
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => norm_nonneg _))

theorem obsResidual_le_defect {L B : ℕ} (c d : ℂ) (w : Obs L B)
    (j : Fin L) (i : Fin (4*B+1)) :
    ‖obsResidual c d w j i‖ ≤ obsDefect c d w := by
  calc
    _ ≤ ∑ a : Fin (4*B+1), ‖obsResidual c d w j a‖ :=
      Finset.single_le_sum (fun a _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ obsDefect c d w :=
      Finset.single_le_sum (fun a _ =>
        Finset.sum_nonneg (fun b _ => norm_nonneg _)) (Finset.mem_univ j)

theorem obsWedge_continuous {L B : ℕ} (j : Fin (L+1)) (x y : ℂ) :
    Continuous (fun w : Obs L B => rawWedge (obsFrame w j) x y) := by
  have hax := coeffPoly_eval_continuous _ (coeff_entry_continuous j 0) _ (continuous_const (y:=x))
  have hay := coeffPoly_eval_continuous _ (coeff_entry_continuous j 0) _ (continuous_const (y:=y))
  have hbx := coeffPoly_eval_continuous _ (coeff_entry_continuous j 1) _ (continuous_const (y:=x))
  have hby := coeffPoly_eval_continuous _ (coeff_entry_continuous j 1) _ (continuous_const (y:=y))
  simp only [rawWedge,obsFrame,Prod.fst,Prod.snd]
  exact (hax.mul hby).sub (hay.mul hbx)

/-- A continuous normalization statistic which stays positive precisely
when at least one polynomial has a nonzero evaluation on the grid.
For the theorem only its positive lower bound is needed. -/
def frameMass {L B : ℕ} (w : Obs L B) (j : Fin (L+1)) : ℝ :=
  ∑ i : Fin (B+1),
    (‖(obsFrame w j).1.eval (i.val:ℂ)‖+‖(obsFrame w j).2.eval (i.val:ℂ)‖)

theorem frameMass_continuous {L B : ℕ} (j : Fin (L+1)) :
    Continuous (fun w : Obs L B => frameMass w j) := by
  unfold frameMass
  refine continuous_finsetSum _ (fun i _ => ?_)
  have ha := coeffPoly_eval_continuous _ (coeff_entry_continuous j 0) _
    (continuous_const (y:=(i.val:ℂ)))
  have hb := coeffPoly_eval_continuous _ (coeff_entry_continuous j 1) _
    (continuous_const (y:=(i.val:ℂ)))
  exact ha.norm.add hb.norm

theorem frameMass_live {L B : ℕ} (w : Obs L B) (j : Fin (L+1))
    (h : 0 < frameMass w j) : RawLive (obsFrame w j) := by
  by_contra hn
  have ha : (obsFrame w j).1=0 := by
    by_contra he
    exact hn (Or.inl he)
  have hb : (obsFrame w j).2=0 := by
    by_contra he
    exact hn (Or.inr he)
  simp [frameMass,ha,hb] at h

/-- Finite coefficient-space limit, without a resultant hypothesis. -/
theorem obs_zero_rigid (c d : ℂ) (hc : c ≠ 0) (k B : ℕ)
    (w : Obs (k+2) B) (hcap : B < 2^k)
    (hl : ∀ j, RawLive (obsFrame w j))
    (hi : ∀ j, Function.Injective (w.2 j))
    (x y : ℂ) (ha : rawWedge (obsFrame w 0) x y ≠ 0)
    (he : obsDefect c d w=0) : c=d := by
  have hz (j : Fin (k+2)) (i : Fin (4*B+1)) : obsResidual c d w j i=0 := by
    have hh := obsResidual_le_defect c d w j i
    rw [he] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  let p : ℕ → RawFrame := fun i =>
    if h : i < k+3 then obsFrame w ⟨i,h⟩ else (0,1)
  have hp (i : ℕ) (h : i < k+3) : p i=obsFrame w ⟨i,h⟩ := by
    simp [p,h]
  have hchain : RawChain c d (k+2) p := by
    intro i h
    rw [hp i (by omega),hp (i+1) (by omega)]
    let j : Fin (k+2) := ⟨i,h⟩
    change RawEdge c d (obsFrame w j.castSucc) (obsFrame w j.succ)
    exact raw_edge_of_probes c d _ _ B (obsFrame_degree w j.castSucc)
      (obsFrame_degree w j.succ) (w.2 j) (hi j) (hz j)
  have hl' (i : ℕ) (h : i ≤ k+2) : RawLive (p i) := by
    rw [hp i (by omega)]
    exact hl _
  have ha' : rawWedge (p 0) x y ≠ 0 := by
    rw [hp 0 (by omega)]
    exact ha
  have hdeg : rawDegree (p 0) ≤ B := by
    rw [hp 0 (by omega)]
    exact obsFrame_degree w _
  exact raw_budget_rigid c d hc k B p hchain hl' hdeg hcap x y ha'

/-- Uniform positive defect on every compact, live, probe-separated
family with a surviving initial wedge. Arbitrarily severe base-factor
degeneration is allowed. -/
theorem compact_anchored_gap (c d : ℂ) (hc : c ≠ 0) (hcd : c ≠ d)
    (k B : ℕ) (hcap : B < 2^k)
    (K : Set (Obs (k+2) B)) (hK : IsCompact K)
    (hl : ∀ w ∈ K, ∀ j, RawLive (obsFrame w j))
    (hi : ∀ w ∈ K, ∀ j, Function.Injective (w.2 j))
    (x y : ℂ) (ha : ∀ w ∈ K, rawWedge (obsFrame w 0) x y ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ K, ε ≤ obsDefect c d w := by
  apply hK.exists_forall_le' (obsDefect_continuous c d).continuousOn
  intro w hw
  apply lt_of_le_of_ne (obsDefect_nonneg c d w)
  intro he
  exact hcd (obs_zero_rigid c d hc k B w hcap (hl w hw) (hi w hw)
    x y (ha w hw) he.symm)

/-- More useful than a fixed anchor assumption: at unequal parameters,
every fixed initial wedge necessarily collapses as the defect tends
to zero on a compact live/probe-separated family. -/
theorem compact_collapse_dichotomy (c d : ℂ) (hc : c ≠ 0) (hcd : c ≠ d)
    (k B : ℕ) (hcap : B < 2^k) (K : Set (Obs (k+2) B))
    (hK : IsCompact K)
    (hl : ∀ w ∈ K, ∀ j, RawLive (obsFrame w j))
    (hi : ∀ w ∈ K, ∀ j, Function.Injective (w.2 j))
    (x y : ℂ) (α : ℝ) (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ K, obsDefect c d w < ε →
      ‖rawWedge (obsFrame w 0) x y‖ < α := by
  let S : Set (Obs (k+2) B) := K ∩ {w | α ≤ ‖rawWedge (obsFrame w 0) x y‖}
  have hS : IsCompact S := hK.inter_right
    (isClosed_le continuous_const (obsWedge_continuous 0 x y).norm)
  have hA (w : Obs (k+2) B) (hw : w ∈ S) :
      rawWedge (obsFrame w 0) x y ≠ 0 := by
    intro hz
    have hh := hw.2
    change α ≤ ‖rawWedge (obsFrame w 0) x y‖ at hh
    rw [hz,norm_zero] at hh
    exact (not_le_of_gt hα) hh
  obtain ⟨ε,hε,hgap⟩ := compact_anchored_gap c d hc hcd k B hcap S hS
    (fun w hw => hl w hw.1) (fun w hw => hi w hw.1) x y hA
  refine ⟨ε,hε,?_⟩
  intro w hw he
  by_contra hn
  have hmem : w ∈ S := ⟨hw,le_of_not_gt hn⟩
  exact (not_lt_of_ge (hgap w hmem)) he

/-- Concrete compact data: bounded raw coefficients/probes, positive
frame normalization, distinct probe separation. No resultant bound. -/
def LiveGood (L B : ℕ) (R δ η : ℝ) : Set (Obs L B) :=
  (Metric.closedBall 0 R ∩
    (⋂ j : Fin (L+1), {w | δ ≤ frameMass w j})) ∩
    (⋂ j : Fin L, ⋂ i : Fin (4*B+1), ⋂ t : Fin (4*B+1),
      {w | i ≠ t → η ≤ ‖w.2 j i-w.2 j t‖})

theorem liveGood_compact (L B : ℕ) (R δ η : ℝ) :
    IsCompact (LiveGood L B R δ η) := by
  apply (isCompact_closedBall (0:Obs L B) R).of_isClosed_subset
  · unfold LiveGood
    apply IsClosed.inter
    · exact Metric.isClosed_closedBall.inter
        (isClosed_iInter (fun j => isClosed_le continuous_const (frameMass_continuous j)))
    · refine isClosed_iInter (fun j => isClosed_iInter (fun i =>
        isClosed_iInter (fun t => ?_)))
      by_cases h : i=t
      · simp [h]
      · simpa [h] using (isClosed_le continuous_const
          ((probe_continuous j i).sub (probe_continuous j t)).norm)
  · intro w hw
    exact hw.1.1

theorem liveGood_live (L B : ℕ) (R δ η : ℝ) (hδ : 0 < δ)
    (w : Obs L B) (hw : w ∈ LiveGood L B R δ η) : ∀ j, RawLive (obsFrame w j) := by
  intro j
  have h := Set.mem_iInter.mp hw.1.2 j
  change δ ≤ frameMass w j at h
  exact frameMass_live w j (hδ.trans_le h)

theorem liveGood_probes (L B : ℕ) (R δ η : ℝ) (hη : 0 < η)
    (w : Obs L B) (hw : w ∈ LiveGood L B R δ η) :
    ∀ j, Function.Injective (w.2 j) := by
  intro j i t he
  by_contra hn
  have h := Set.mem_iInter.mp
    (Set.mem_iInter.mp (Set.mem_iInter.mp hw.2 j) i) t
  change i ≠ t → η ≤ ‖w.2 j i-w.2 j t‖ at h
  have hh := h hn
  rw [he,sub_self,norm_zero] at hh
  exact (not_le_of_gt hη) hh

def ApproxRationalClock (c d : ℂ) : Prop :=
  ∃ k B : ℕ, B < 2^k ∧ ∃ R δ η α : ℝ, 0 < δ ∧ 0 < η ∧ 0 < α ∧
    ∃ x y : ℂ, ∀ ε : ℝ, 0 < ε → ∃ w ∈ LiveGood (k+2) B R δ η,
      α ≤ ‖rawWedge (obsFrame w 0) x y‖ ∧ obsDefect c d w < ε

theorem parameter_eq_of_approxRationalClock (c d : ℂ) (hc : c ≠ 0)
    (h : ApproxRationalClock c d) : c=d := by
  obtain ⟨k,B,hcap,R,δ,η,α,hδ,hη,hα,x,y,ha⟩ := h
  by_contra hcd
  obtain ⟨ε,hε,hgap⟩ := compact_collapse_dichotomy c d hc hcd k B hcap
    (LiveGood (k+2) B R δ η) (liveGood_compact _ _ _ _ _)
    (liveGood_live _ _ _ _ _ hδ) (liveGood_probes _ _ _ _ _ hη) x y α hα
  obtain ⟨w,hw,hwedge,he⟩ := ha ε hε
  exact (not_lt_of_ge hwedge) (hgap w hw he)

abbrev ActualM := QuadraticMixedSusceptibility.mandelbrot

def RationalFiber {Y : Type*} (q : ActualM → Y) (c : ActualM) : Prop :=
  ∀ d : ActualM, q d=q c → ApproxRationalClock (c:ℂ) (d:ℂ)

theorem singleton_fiber_of_rational {Y : Type*} (q : ActualM → Y)
    (c : ActualM) (hc : (c:ℂ) ≠ 0) (h : RationalFiber q c) :
    q ⁻¹' ({q c}:Set Y) = {c} := by
  ext d
  constructor
  · intro hd
    have hd' : q d=q c := hd
    exact Set.mem_singleton_iff.mpr
      (Subtype.ext (parameter_eq_of_approxRationalClock (c:ℂ) (d:ℂ) hc (h d hd')).symm)
  · intro hd
    have he : d=c := hd
    subst d
    rfl

theorem connected_basis_of_rational {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : ActualM → Y) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hf : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    (c : ActualM) (hc : (c:ℂ) ≠ 0) (h : RationalFiber q c) :
    ∀ U ∈ 𝓝 c, ∃ V : Set ActualM,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V :=
  LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber
    q hq hsurj hf c (singleton_fiber_of_rational q c hc h)

end
end PolynomialClockDelay
