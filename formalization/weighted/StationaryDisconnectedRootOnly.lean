import StationaryRelativeCutpoint
import StationaryMonotoneGeometry
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Native disconnected-root-only residual

Apply the archived physical intersection theorem to the actual
native carrier and the actual punctured critical limb. The auxiliary
Kiwi quotient is not identified with the specified KKL model lift.
-/

namespace LoopsStationaryDisconnectedRootOnly

open Set Function
open LoopsStationaryMonotoneGeometry
open LoopsStationaryProperParentSelection
open LoopsStationaryRelativeCutpoint

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace V] [T2Space V] [LocallyPathConnectedSpace V]

/-- The native root is connected: the existing physical intersection
lemma applies to the whole punctured model component, and the
actual central mark certifies nonemptiness. -/
theorem native_root_connected (p : X → V)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a d : X) (hd : d ≠ a)
    (ha : p ⁻¹' ({p a} : Set V) = {a})
    (D T Q0 : Set X)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hTc : IsClosed T) (hT : IsConnected T)
    (hu : ∀ U B : Set X, IsClosed U → IsClosed B →
      IsConnected U → IsConnected B → IsPreconnected (U ∩ B))
    (hQ0 : Q0.Nonempty) (hQsub : Q0 ⊆ T ∩ D) :
    IsConnected (T ∩ D) := by
  let W : Set V := connectedComponentIn ({p a} : Set V)ᶜ (p d)
  have hDlift : D = p ⁻¹' W :=
    hD.trans (punctured_component_full_lift p hp hsurj hf a d ha hd)
  have hpd : p d ≠ p a := by
    intro he
    have hm : d ∈ p ⁻¹' ({p a} : Set V) := he
    rw [ha] at hm
    exact hd hm
  have hWo : IsOpen W := isClosed_singleton.isOpen_compl.connectedComponentIn
  have hWc : IsConnected W := isConnected_connectedComponentIn_iff.mpr hpd
  have hWp : IsPathConnected W := hWo.isConnected_iff_isPathConnected.mp hWc
  have hpre : IsPreconnected (T ∩ D) := by
    rw [hDlift]
    exact preconnected_inter_preimage_path_connected p hp hsurj hf hu T W hTc hT hWp
  exact ⟨hQ0.mono hQsub, hpre⟩

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- The exact residual introduced by the strict-prefix decomposition
has no instances, not just no marked instances in a quotient model. -/
theorem native_disconnected_root_only_empty (p : X → V)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a d : X) (hd : d ≠ a)
    (ha : p ⁻¹' ({p a} : Set V) = {a})
    (D T Q0 : Set X)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hTc : IsClosed T) (hT : IsConnected T)
    (hu : ∀ U B : Set X, IsClosed U → IsClosed B →
      IsConnected U → IsConnected B → IsPreconnected (U ∩ B))
    (hQ0 : Q0.Nonempty) (hQsub : Q0 ⊆ T ∩ D)
    (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (L : ℕ → Set X) (hL0 : L 0 = T ∩ D) (n : ℕ) :
    ¬ DisconnectedRootOnly i M S D Q0 (L 0) a n := by
  intro hbad
  have hroot := native_root_connected p hp hsurj hf a d hd ha D T Q0
    hD hTc hT hu hQ0 hQsub
  have hpre : IsPreconnected (L 0) := by
    rw [hL0]
    exact hroot.isPreconnected
  exact hbad.2.2.1 hpre

/-- Exact strict-prefix ledger conclusion with the unchanged actual
endpoint-footprint and whole-component-address predicate of #316. -/
theorem native_disconnected_root_only_selection (p : X → V)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a d : X) (hd : d ≠ a)
    (ha : p ⁻¹' ({p a} : Set V) = {a})
    (D T Q0 : Set X)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hTc : IsClosed T) (hT : IsConnected T)
    (hu : ∀ U B : Set X, IsClosed U → IsClosed B →
      IsConnected U → IsConnected B → IsPreconnected (U ∩ B))
    (hQ0 : Q0.Nonempty) (hQsub : Q0 ⊆ T ∩ D)
    (F : X → X) (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (L : ℕ → Set X) (hL0 : L 0 = T ∩ D) (b n : ℕ)
    (_hn : 0 < n) (_hH : n < b+2) :
    DisconnectedRootOnly i M S D Q0 (L 0) a n →
      ProperParentSelection F i M S L n := by
  intro hbad
  exact (native_disconnected_root_only_empty p hp hsurj hf a d hd ha
    D T Q0 hD hTc hT hu hQ0 hQsub i M S L hL0 n hbad).elim

end LoopsStationaryDisconnectedRootOnly
