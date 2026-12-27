import CutpointSeparation
import MandelbrotConnected

/-!
# Connected neighborhoods at the parameter `-2`

`CutpointSeparation` proves that every other parameter of the archive's Mandelbrot set is cut
from `-2` by a single real parameter, and deduces small connected neighborhoods at `-2` if the
set is connected.  `MandelbrotConnected` proves that it is.  So the conclusion holds with no
hypothesis at this parameter, and the cut-point theorem needs only the cuts at every other one.
-/

open Set Filter Topology

namespace MandelbrotTip

/-- A parameter that single points cut from every other parameter has a decreasing basis of
connected neighborhoods whose diameters tend to zero.  Connectedness is no longer a
hypothesis. -/
theorem shrinking_connected_nhds_of_separated (c : QuadraticTwinMLC.mandelbrot)
    (h : CutpointSeparation.Separated c) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) :=
  CutpointSeparation.mandelbrot_shrinking_connected_nhds
    MandelbrotConnected.mandelbrot_isConnected.isPreconnected c h

/-- **The parameter `-2` has arbitrarily small connected neighborhoods in the Mandelbrot
set.** -/
theorem neg_two_shrinking_connected_nhds :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 (⟨-2, CutpointSeparation.neg_two_mem⟩ : QuadraticTwinMLC.mandelbrot) ∧
        IsConnected (N n)) ∧
      (𝓝 (⟨-2, CutpointSeparation.neg_two_mem⟩ : QuadraticTwinMLC.mandelbrot)).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) :=
  shrinking_connected_nhds_of_separated _ CutpointSeparation.separated_neg_two

end MandelbrotTip
