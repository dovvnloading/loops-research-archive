import StationaryDepthHSelection
import StationaryDisconnectedRootOnly

/-! Terminal-clock specialization of the merged native relative-end and
root-intersection theorems. The missed-contact predicate is unchanged. -/

namespace LoopsStationaryDepthHComplement

open Set Function
open LoopsStationaryProperParentSelection
open LoopsStationaryDepthHSelection
open LoopsStationaryRelativeCutpoint
open LoopsStationaryDisconnectedRootOnly

section Partition

variable {X Y U : Type*} [TopologicalSpace X] [MetricSpace Y] [MetricSpace U]

def DepthHCutpointOnly (i : X → U) (M : ℕ → Y → U) (S : ℕ → Set Y)
    (D : Set X) (a : X) (b : ℕ) : Prop :=
  ¬ MissedContact i M S D (b+2) ∧ i a ∈ endpointFootprint (M (b+2)) S

/-- The entire original missed-contact class, at the literal terminal clock. -/
def DepthHMissedSelection (F : X → X) (i : X → U)
    (M : ℕ → Y → U) (S : ℕ → Set Y) (D : Set X)
    (L : ℕ → Set X) (b : ℕ) : Prop :=
  MissedContact i M S D (b+2) → ProperParentSelection F i M S L (b+2)

/-- The three disjoint terminal classes exhaust the exact existing complement. -/
theorem depth_H_complement_from_three
    (F : X → X) (i : X → U) (M : ℕ → Y → U) (S : ℕ → Set Y)
    (D Q0 : Set X) (L : ℕ → Set X) (a : X) (b : ℕ)
    (hcut : DepthHCutpointOnly i M S D a b →
      ProperParentSelection F i M S L (b+2))
    (hroot : DisconnectedRootOnly i M S D Q0 (L 0) a (b+2) →
      ProperParentSelection F i M S L (b+2))
    (hmiss : DepthHMissedSelection F i M S D L b) :
    DepthHComplement F i M S D Q0 L a b := by
  classical
  intro hneg
  by_cases hm : MissedContact i M S D (b+2)
  · exact hmiss hm
  by_cases ha : i a ∈ endpointFootprint (M (b+2)) S
  · exact hcut ⟨hm, ha⟩
  have hall : ∀ k ≤ b+2, (endpointFootprint (M k) S ∩ i '' D).Nonempty := by
    intro k hk
    by_contra h
    exact hm ⟨k, hk, h⟩
  have hrootbad : ¬ IsPreconnected (L 0) ∧
      ¬ (endpointFootprint (M (b+2)) S ∩ i '' Q0).Nonempty := by
    constructor
    · intro h
      exact hneg ⟨ha, hall, Or.inl h⟩
    · intro h
      exact hneg ⟨ha, hall, Or.inr h⟩
  exact hroot ⟨hm, ha, hrootbad.1, hrootbad.2⟩

end Partition

section NativeCutpoint

variable {Z A U Y V : Type*} [MetricSpace Z] [CompactSpace Z]
    [MetricSpace A] [CompactSpace A] [MetricSpace U] [MetricSpace Y]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [LocallyConnectedSpace V]

/-- The merged relative-end theorem has no strict-horizon hypothesis.
At the last clock, a terminal cutpoint contact still forces a miss at that
very clock. The cofinality is for the actual terminal covering tail. -/
theorem depth_H_cutpoint_only_selection
    (X : Set Z) (T : Set X) (a : X) (far : Z)
    (g : NativeCarrierEndInputs X T a far A V)
    (F : X → X) (i : X → U) (hi : Injective i)
    (D : Set X) (haD : a ∉ D) (L : ℕ → Set X)
    (M : ℕ → Y → U) (S : ℕ → Set Y) (b : ℕ)
    (j : U → Z) (hj : Continuous j) (hji : Injective j)
    (haX : j (i a) = (a : Z))
    (hcofinal : ∀ m, ∃ l, j '' (M (b+2) '' S l) ⊆ g.chain.shadow m) :
    DepthHCutpointOnly i M S D a b →
      ProperParentSelection F i M S L (b+2) := by
  rintro ⟨hno, hac⟩
  have hs := native_terminal_hsingle_from_kiwi X T a far g
    j hj hji (i a) haX (M (b+2)) S hcofinal hac
  exfalso
  apply hno
  refine ⟨b+2, le_rfl, ?_⟩
  rw [hs]
  rintro ⟨z, hz, w, hw, he⟩
  have hz' : z = i a := hz
  exact haD ((hi (he.trans hz')) ▸ hw)

end NativeCutpoint

section NativeRoot

variable {X V Y U : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace V] [T2Space V] [LocallyPathConnectedSpace V]
    [MetricSpace Y] [MetricSpace U]

/-- The archived whole-root intersection theorem is independent of
restriction depth; apply the unrestricted emptiness theorem at H. -/
theorem depth_H_disconnected_root_only_selection
    (p : X → V) (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a d : X) (hd : d ≠ a) (ha : p ⁻¹' ({p a} : Set V) = {a})
    (D T Q0 : Set X)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hTc : IsClosed T) (hT : IsConnected T)
    (hu : ∀ B C : Set X, IsClosed B → IsClosed C →
      IsConnected B → IsConnected C → IsPreconnected (B ∩ C))
    (hQ0 : Q0.Nonempty) (hQsub : Q0 ⊆ T ∩ D)
    (F : X → X) (i : X → U) (M : ℕ → Y → U) (S : ℕ → Set Y)
    (L : ℕ → Set X) (hL0 : L 0 = T ∩ D) (b : ℕ) :
    DisconnectedRootOnly i M S D Q0 (L 0) a (b+2) →
      ProperParentSelection F i M S L (b+2) := by
  intro hbad
  exact (native_disconnected_root_only_empty p hp hsurj hf a d hd ha
    D T Q0 hD hTc hT hu hQ0 hQsub i M S L hL0 (b+2) hbad).elim

end NativeRoot

section NativeAssembly

variable {Z A U Y V : Type*} [MetricSpace Z] [CompactSpace Z]
    [MetricSpace A] [CompactSpace A] [MetricSpace U] [MetricSpace Y]
    [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [LocallyConnectedSpace V] [LocallyPathConnectedSpace V]

/-- The exact DepthHComplement implication, with the two empty
subclasses discharged from the merged native interfaces and the
single remaining missed-contact statement at H as a hypothesis. -/
theorem depth_H_complement_from_missed
    (X : Set Z) (T : Set X) (a d : X) (far : Z)
    (g : NativeCarrierEndInputs X T a far A V)
    (D Q0 : Set X) (hd : d ≠ a)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hQ0 : Q0.Nonempty) (hQsub : Q0 ⊆ T ∩ D)
    (F : X → X) (i : X → U) (hi : Injective i)
    (M : ℕ → Y → U) (S : ℕ → Set Y)
    (L : ℕ → Set X) (hL0 : L 0 = T ∩ D) (b : ℕ)
    (j : U → Z) (hj : Continuous j) (hji : Injective j)
    (haX : j (i a) = (a : Z))
    (hcofinal : ∀ m, ∃ l, j '' (M (b+2) '' S l) ⊆ g.chain.shadow m)
    (hmiss : DepthHMissedSelection F i M S D L b) :
    DepthHComplement F i M S D Q0 L a b := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp g.filledCompact
  have haD : a ∉ D := by
    intro ha
    rw [hD] at ha
    have hmem : a ∈ ({a} : Set X)ᶜ := connectedComponentIn_subset _ _ ha
    exact hmem (mem_singleton a)
  apply depth_H_complement_from_three F i M S D Q0 L a b
  · exact depth_H_cutpoint_only_selection X T a far g F i hi D haD L
      M S b j hj hji haX hcofinal
  · exact depth_H_disconnected_root_only_selection g.quotient
      g.quotientContinuous g.quotientOnto g.quotientFibers
      a d hd g.fixedFiber D T Q0 hD g.carrierClosed g.carrierConnected
      g.continuumIntersection hQ0 hQsub F i M S L hL0 b
  · exact hmiss

end NativeAssembly

end LoopsStationaryDepthHComplement
