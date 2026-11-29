import StationaryProperParentSelection

/-! The terminal-depth row is a disjoint split at the literal H=b+2.
The earlier unrestricted theorem is invoked, not reproved. -/

namespace LoopsStationaryDepthHSelection
open Set Function LoopsStationaryProperParentSelection

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- Only the previously uncredited complementary class at the final clock. -/
def DepthHComplement {X : Type*} [TopologicalSpace X]
    (F : X → X) (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D Q0 : Set X) (L : ℕ → Set X) (a : X) (b : ℕ) : Prop :=
  ¬ PhysicalRootCase i M S D Q0 (L 0) a (b+2) →
    ProperParentSelection F i M S L (b+2)

/-- The positive terminal-depth class, with the literal inclusive
predecessor certificates and the common actual endpoint footprint. -/
theorem depth_H_physical_root_selection
    {X : Type*} [TopologicalSpace X]
    (F : X → X) (D T : Set X) (Q L : ℕ → Set X) (q : ℕ → X)
    (a d : X) (b : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hDcomp : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hopen : IsOpenMap F) (hD : IsOpen D)
    (hcover : D ⊆ F '' D) (hinj : InjOn F (D ∩ F ⁻¹' D))
    (hL0 : L 0 = T ∩ D) (hLD : ∀ j ≤ (b+2), L j ⊆ D)
    (hQ0 : IsPreconnected (Q 0))
    (hQsub : ∀ j ≤ (b+2), Q j ⊆ L j)
    (hq : ∀ j ≤ (b+2), q j ∈ Q j)
    (hQparent : ∀ j < (b+2), F '' Q (j+1) = Q j)
    (hLparent : ∀ j < (b+2), L (j+1) =
      connectedComponentIn (F ⁻¹' L j) (q (j+1)))
    (i : X → Z) (hi : Injective i) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ (b+2), Continuous (M k))
    (hproper : IsProperMap (M (b+2)))
    (hK : (M (b+2)) ⁻¹' range i = K)
    (hgraph : ∀ (z : K) k, k ≤ (b+2) → M k z = i ((F^[k]) (e z)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M (b+2) '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M (b+2)) S ⊆ i '' T)
    (hcase : PhysicalRootCase i M S D (Q 0) (L 0) a (b+2)) :
    ProperParentSelection F i M S L (b+2) := by
  exact physical_root_case_selection F D T Q L q a d (b+2)
    hF hfix hDcomp hopen hD hcover hinj hL0 hLD hQ0 hQsub hq
    hQparent hLparent i hi K e M hM hproper hK hgraph S hcompact
    hnest hne hconn hinner hcase

/-- In particular the full ordered word at the final depth is read
from one common limiting physical point. -/
theorem depth_H_actual_word {X : Type*} [TopologicalSpace X]
    (F : X → X) (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (L : ℕ → Set X) (b : ℕ)
    (hsel : ProperParentSelection F i M S L (b+2)) :
    ∃ x : X, (∀ j ≤ b+2,
      i ((F^[b+2-j]) x) ∈ endpointFootprint (M (b+2-j)) S) ∧
      (fun k : Fin (b+2) => connectedComponentIn ((F^[k.val+1]) ⁻¹' L 0)
        ((F^[b+2-(k.val+1)]) x)) = (fun k : Fin (b+2) => L (k.val+1)) :=
  actual_parent_word F i M S L (b+2) hsel

/-- The proved physical-root class is discharged internally. The
only extra hypothesis is compatibility on the complementary class
at exactly the same terminal depth. -/
theorem depth_H_from_complement
    {X : Type*} [TopologicalSpace X]
    (F : X → X) (D T : Set X) (Q L : ℕ → Set X) (q : ℕ → X)
    (a d : X) (b : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hDcomp : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hopen : IsOpenMap F) (hD : IsOpen D)
    (hcover : D ⊆ F '' D) (hinj : InjOn F (D ∩ F ⁻¹' D))
    (hL0 : L 0 = T ∩ D) (hLD : ∀ j ≤ (b+2), L j ⊆ D)
    (hQ0 : IsPreconnected (Q 0))
    (hQsub : ∀ j ≤ (b+2), Q j ⊆ L j)
    (hq : ∀ j ≤ (b+2), q j ∈ Q j)
    (hQparent : ∀ j < (b+2), F '' Q (j+1) = Q j)
    (hLparent : ∀ j < (b+2), L (j+1) =
      connectedComponentIn (F ⁻¹' L j) (q (j+1)))
    (i : X → Z) (hi : Injective i) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ (b+2), Continuous (M k))
    (hproper : IsProperMap (M (b+2)))
    (hK : (M (b+2)) ⁻¹' range i = K)
    (hgraph : ∀ (z : K) k, k ≤ (b+2) → M k z = i ((F^[k]) (e z)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M (b+2) '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M (b+2)) S ⊆ i '' T)
    (hremaining : DepthHComplement F i M S D (Q 0) L a b) :
    ProperParentSelection F i M S L (b+2) := by
  classical
  by_cases h : PhysicalRootCase i M S D (Q 0) (L 0) a (b+2)
  · exact depth_H_physical_root_selection F D T Q L q a d b
      hF hfix hDcomp hopen hD hcover hinj hL0 hLD hQ0 hQsub hq
      hQparent hLparent i hi K e M hM hproper hK hgraph S hcompact
      hnest hne hconn hinner h
  · exact hremaining h

end LoopsStationaryDepthHSelection
