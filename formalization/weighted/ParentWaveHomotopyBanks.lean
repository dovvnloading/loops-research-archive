import MarkedSlitTransport
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform preservation of the actual ideal banks by relative homotopies

A homotopy with fixed endpoints inside the marked slit cannot switch
banks near either endpoint. Compactness makes the entire homotopy stay
near that endpoint for a uniform parameter interval, and avoidance of
the slit then forces the imaginary part to retain its sign. Thus the
existing Euclidean endpoint-fixed homotopies preserve the two distinct
accesses, with the uniform control needed to lift to a slit completion.
-/

namespace ParentWaveHomotopyBanks

open Set Function Metric MarkedSlitTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Fixed boundary values of a compact homotopy have a uniform collar. -/
theorem uniform_near_endpoint (F : C(Parameter × Parameter,ℂ)) (e : Parameter) (z : ℂ)
    (hfixed : ∀ s,F (s,e) = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,∀ s t,dist t e < δ → dist (F (s,t)) z < ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) ε hε
  refine ⟨δ,hδ,?_⟩
  intro s t ht
  have hdist : dist (s,t) (s,e) < δ := by simpa [Prod.dist_eq] using ht
  simpa only [hfixed] using hu hdist

/-- A point close to an interior marked ending and outside the slit
cannot lie on the real axis. -/
theorem im_ne_zero_near_end {M : Marking} {z w : ℂ} (_hz : M.ends z)
    (hw : w ∉ M.slit)
    (hclose : dist w z < min (z.re-M.left) (M.right-z.re)) : w.im ≠ 0 := by
  intro hzero
  apply hw
  have hrele : |w.re-z.re| ≤ dist w z := by
    simpa [Complex.sub_re,dist_eq_norm] using Complex.abs_re_le_norm (w-z)
  have hre : |w.re-z.re| < min (z.re-M.left) (M.right-z.re) := hrele.trans_lt hclose
  have hlo := (abs_lt.mp hre).1
  have hhi := (abs_lt.mp hre).2
  exact ⟨hzero,by linarith [min_le_left (z.re-M.left) (M.right-z.re)],
    by linarith [min_le_right (z.re-M.left) (M.right-z.re)]⟩

/-- The lower initial bank persists uniformly through the full homotopy.
No separate boundary-preservation assumption is added. -/
theorem uniform_lower_bank (M : Marking) (γ : Curve) (F : C(Parameter × Parameter,ℂ))
    (hend : M.ends (γ initial)) (hbank : LowerBank γ)
    (hstart : ∀ t,F (initial,t) = γ t) (hfixed : ∀ s,F (s,initial) = γ initial)
    (havoid : ∀ s t,t ∈ parameterInterior → F (s,t) ∉ M.slit) :
    ∃ ε > 0,∀ s t : Parameter,0 < (t:ℝ) → (t:ℝ) < ε → (F (s,t)).im < 0 := by
  have hgap : 0 < min ((γ initial).re-M.left) (M.right-(γ initial).re) := by
    apply lt_min
    · linarith [M.left_lt_first,hend.2.1]
    · linarith [M.second_lt_right,hend.2.2]
  obtain ⟨δ,hδ,hnear⟩ := uniform_near_endpoint F initial (γ initial) hfixed hgap
  obtain ⟨η,hη,hbank⟩ := hbank
  refine ⟨min δ (min η 1),lt_min hδ (lt_min hη zero_lt_one),?_⟩
  intro s t ht0 htε
  have htδ : (t:ℝ) < δ := lt_of_lt_of_le htε (min_le_left _ _)
  have htη : (t:ℝ) < η := lt_of_lt_of_le htε ((min_le_right _ _).trans (min_le_left _ _))
  have ht1 : (t:ℝ) < 1 := lt_of_lt_of_le htε ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : dist t initial < δ := by
    simpa [Subtype.dist_eq,initial,Real.dist_eq,abs_of_nonneg t.2.1] using htδ
  have hn (u : Parameter) : (F (u,t)).im ≠ 0 :=
    im_ne_zero_near_end hend (havoid u t ⟨ht0,ht1⟩) (hnear u t hdist)
  have hneg : (F (initial,t)).im < 0 := by rw [hstart]; exact hbank t ht0 htη
  by_contra hs
  have hpos : 0 < (F (s,t)).im := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm (hn s))
  have hcont : Continuous (fun u : Parameter => (F (u,t)).im) := by fun_prop
  obtain ⟨u,_,hu⟩ := isPreconnected_univ.intermediate_value
    (mem_univ initial) (mem_univ s) hcont.continuousOn ⟨hneg.le,hpos.le⟩
  exact hn u hu

/-- The upper terminal bank likewise persists uniformly through the
full physical relative-endpoint homotopy. -/
theorem uniform_upper_bank (M : Marking) (γ : Curve) (F : C(Parameter × Parameter,ℂ))
    (hend : M.ends (γ terminal)) (hbank : UpperBank γ)
    (hstart : ∀ t,F (initial,t) = γ t) (hfixed : ∀ s,F (s,terminal) = γ terminal)
    (havoid : ∀ s t,t ∈ parameterInterior → F (s,t) ∉ M.slit) :
    ∃ ε > 0,∀ s t : Parameter,1-ε < (t:ℝ) → (t:ℝ) < 1 → 0 < (F (s,t)).im := by
  have hgap : 0 < min ((γ terminal).re-M.left) (M.right-(γ terminal).re) := by
    apply lt_min
    · linarith [M.left_lt_first,hend.2.1]
    · linarith [M.second_lt_right,hend.2.2]
  obtain ⟨δ,hδ,hnear⟩ := uniform_near_endpoint F terminal (γ terminal) hfixed hgap
  obtain ⟨η,hη,hbank⟩ := hbank
  refine ⟨min δ (min η 1),lt_min hδ (lt_min hη zero_lt_one),?_⟩
  intro s t htε ht1
  have htδ : 1-(t:ℝ) < δ := by linarith [min_le_left δ (min η 1)]
  have htη : 1-η < (t:ℝ) := by
    have hle := (min_le_right δ (min η 1)).trans (min_le_left η 1)
    linarith
  have ht0 : 0 < (t:ℝ) := by
    have hle := (min_le_right δ (min η 1)).trans (min_le_right η 1)
    linarith
  have hdist : dist t terminal < δ := by
    simpa [Subtype.dist_eq,terminal,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr t.2.2)] using htδ
  have hn (u : Parameter) : (F (u,t)).im ≠ 0 :=
    im_ne_zero_near_end hend (havoid u t ⟨ht0,ht1⟩) (hnear u t hdist)
  have hpos : 0 < (F (initial,t)).im := by rw [hstart]; exact hbank t htη ht1
  by_contra hs
  have hneg : (F (s,t)).im < 0 := lt_of_le_of_ne (le_of_not_gt hs) (hn s)
  have hcont : Continuous (fun u : Parameter => (F (u,t)).im) := by fun_prop
  obtain ⟨u,_,hu⟩ := isPreconnected_univ.intermediate_value
    (mem_univ s) (mem_univ initial) hcont.continuousOn ⟨hneg.le,hpos.le⟩
  exact hn u hu

end
end ParentWaveHomotopyBanks
