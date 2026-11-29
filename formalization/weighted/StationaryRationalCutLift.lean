import QuadraticEscapeFullness
import StationaryGeometricFibers
import StationaryLightModel

/-!
# Stationary lift for the orbit-portrait tuning construction

The geometric model cut is defined from its own angular interval,
not as the image of an independently supplied physical mark.
The physical cut has singleton finite-orbit frontier (the rational
ray cuts in the definition of the imported DOUADY_HUBBARD_TUNING_EMBEDDING,
Milnor §8). KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY supplies the
singleton fibers and the quotient of impressions in the natural model.
The source identification and non-LC tuning example are in NOTE.md.

The construction first transports each cut, then the entire survivor
set of the critical-value return, then the central inverse and all
forward phases. Only afterwards does it construct the lifted tree and
the selected components (KKL_NATIVE_TERMINAL_HUBBARD_TREE,
KKL_STATIONARY_MODEL_TERMINAL_SHEET_INCIDENCE and
KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN).
-/

namespace LoopsStationaryRationalCutLift

open Set Function Topology
open LoopsStationaryGeometricFibers LoopsStationaryMonotoneGeometry
open LoopsStationaryFiberDynamics LoopsStationaryLightModel

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A rational cut of the physical filled set. The angle-side is a
specified closed circular arc (or its other closed arc), and the
impression incidences are consequences of the two actual rays.
The finite-orbit witness, not saturation, is the frontier datum. -/
structure RayCut (F : X → X) (p : X → Y) (w : A → Y) (I : A → Set X) where
  side : Set A
  C : Set X
  other : Set X
  root : X
  closedC : IsClosed C
  closedOther : IsClosed other
  cover : C ∪ other = univ
  crossing : C ∩ other ⊆ {root}
  rootIn : root ∈ C
  orbitFinite : ∃ m n : ℕ, m < n ∧ (F^[m]) root = (F^[n]) root
  inSide : ∀ t ∈ side, I t ⊆ C
  outsideSide : ∀ t ∉ side, I t ⊆ other
  rootAngle : ∃ t ∈ side, w t = p root

/-- The frontier of a physical closed ray side lies in its actual
landing vertex: the opposite side is closed and the two cover X. -/
theorem rayCut_frontier (F : X → X) (p : X → Y) (w : A → Y) (I : A → Set X)
    (D : RayCut F p w I) : frontier D.C ⊆ {D.root} := by
  intro x hx
  have hxC : x ∈ D.C := by
    have h : x ∈ closure D.C := frontier_subset_closure hx
    simpa only [D.closedC.closure_eq] using h
  have hxO : x ∈ D.other := by
    by_contra hn
    have hsub : D.otherᶜ ⊆ D.C := by
      intro y hy
      have h : y ∈ D.C ∪ D.other := by rw [D.cover]; exact mem_univ y
      exact h.resolve_right hy
    have hm : x ∈ interior D.C := interior_maximal hsub D.closedOther.isOpen_compl hn
    exact hx.2 hm
  exact D.crossing ⟨hxC,hxO⟩

/-- The independently specified model ray side is exactly the quotient
of the physical cut. This proves membership for nonaccessible points
through full impressions and connected fibers. -/
theorem rayCut_full_preimage (F : X → X) (p : X → Y) (w : A → Y) (I : A → Set X)
    (hf : ∀ y, IsPreconnected (p ⁻¹' {y}))
    (hfinite : ∀ x : X, (∃ m n : ℕ, m < n ∧ (F^[m]) x = (F^[n]) x) →
      p ⁻¹' ({p x} : Set Y) = {x})
    (hIne : ∀ t, (I t).Nonempty)
    (hcover : ∀ x : X, ∃ t, x ∈ I t)
    (hmark : ∀ t x, x ∈ I t → p x = w t)
    (D : RayCut F p w I) :
    p ⁻¹' (w '' D.side) = D.C := by
  have hsat : p ⁻¹' (p '' D.C) = D.C := by
    apply closed_carrier_saturated_of_frontier_singletons p hf D.C D.closedC
    intro x hx
    have he : x = D.root := rayCut_frontier F p w I D hx
    rw [he]
    exact hfinite D.root D.orbitFinite
  have hside : p '' D.C = w '' D.side := by
    apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      obtain ⟨t,ht⟩ := hcover x
      by_cases hs : t ∈ D.side
      · exact ⟨t,hs,(hmark t x ht).symm⟩
      · have he : x = D.root := D.crossing ⟨hx,D.outsideSide t hs ht⟩
        obtain ⟨u,hu,he'⟩ := D.rootAngle
        exact ⟨u,hu,he'.trans (congrArg p he).symm⟩
    · rintro y ⟨t,ht,rfl⟩
      obtain ⟨x,hx⟩ := hIne t
      exact ⟨x,D.inSide t ht hx,hmark t x hx⟩
  rw [← hside]
  exact hsat

/-- Nonescaping points in a specified (closed) return sector. -/
def survivor (F : X → X) (P : ℕ) (U : Set X) : Set X :=
  {x | ∀ k : ℕ, (F^[P*k]) x ∈ U}

/-- Transport the complete infinite survivor construction, not just
the first cut or the orbit of a single marked point. -/
theorem survivor_full_preimage (p : X → Y) (F : X → X) (G : Y → Y)
    (hs : Semiconj p F G) (P : ℕ) (U : Set Y) :
    p ⁻¹' survivor G P U = survivor F P (p ⁻¹' U) := by
  ext x
  change (∀ k, (G^[P*k]) (p x) ∈ U) ↔
    (∀ k, p ((F^[P*k]) x) ∈ U)
  constructor <;> intro h k
  · rw [hs.iterate_right (P*k) x]
    exact h k
  · rw [← hs.iterate_right (P*k) x]
    exact h k

/-- Construct the geometric period-labelled marks from the critical
value survivor and its complete central inverse. No model mark is
introduced as an image of a physical mark. -/
def centralMark (F : X → X) (P : ℕ) (U : Set X) : Set X :=
  F ⁻¹' survivor F P U

def phaseMark (F : X → X) (P : ℕ) (U : Set X) (i : ℕ) : Set X :=
  (F^[i]) '' centralMark F P U

theorem centralMark_full_preimage (p : X → Y) (F : X → X) (G : Y → Y)
    (hs : Semiconj p F G) (P : ℕ) (U : Set Y) :
    p ⁻¹' centralMark G P U = centralMark F P (p ⁻¹' U) := by
  ext x
  change G (p x) ∈ survivor G P U ↔ F x ∈ survivor F P (p ⁻¹' U)
  rw [← hs x]
  change F x ∈ p ⁻¹' survivor G P U ↔ _
  rw [survivor_full_preimage p F G hs]

/-- The return survivor also gives the complete inverse identity for
each geometric phase, using the already proved whole-fiber transport
for the actual finite-degree model. -/
theorem phaseMark_full_preimage (p : X → Y) (F : X → X) (G : Y → Y)
    (hs : Semiconj p F G)
    (himage : ∀ y, F '' (p ⁻¹' {y}) = p ⁻¹' {G y})
    (P : ℕ) (U : Set Y) (i : ℕ) :
    p ⁻¹' phaseMark G P U i = phaseMark F P (p ⁻¹' U) i := by
  unfold phaseMark
  rw [← image_preimage_eq_of_fiber_transport p (F^[i]) (G^[i])
    (hs.iterate_right i) (fun y => iterate_fiber_image_eq p F G himage i y)]
  rw [centralMark_full_preimage p F G hs]

/-- This is the complete geometric carrier, not its finite-tree vertex
quotient. E denotes all unmarked branch vertices and open geometric
edges. The source lift takes their full inverse; the small vertices
are the separately constructed physical small continua. -/
def assembledCarrier (F : X → X) (P : ℕ) (U : Set X) (E : Set X) : Set X :=
  (⋃ i : Fin P, phaseMark F P U i.val) ∪ E

theorem assembledCarrier_full_preimage (p : X → Y) (F : X → X) (G : Y → Y)
    (hs : Semiconj p F G)
    (himage : ∀ y, F '' (p ⁻¹' {y}) = p ⁻¹' {G y})
    (P : ℕ) (U E : Set Y) :
    p ⁻¹' assembledCarrier G P U E =
      assembledCarrier F P (p ⁻¹' U) (p ⁻¹' E) := by
  unfold assembledCarrier
  rw [preimage_union,preimage_iUnion]
  simp only [phaseMark_full_preimage p F G hs himage]

/-- The selected component is constructed recursively from the native
base limb, not assumed to satisfy an all-depth preimage formula. -/
def selected (F : X → X) (T D : Set X) (a : ℕ → X) : ℕ → Set X
  | 0 => T ∩ D
  | n+1 => connectedComponentIn (F ⁻¹' selected F T D a n) (a (n+1))

theorem selected_anchor (F : X → X) (T D : Set X) (a : ℕ → X)
    (h0 : a 0 ∈ T ∩ D) (ha : ∀ n, F (a (n+1)) = a n) :
    ∀ n, a n ∈ selected F T D a n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply mem_connectedComponentIn
    change F (a (n+1)) ∈ selected F T D a n
    rw [ha n]
    exact ih


/-- Seed predecessors of the critical small continuum, with the
same point selection as the limb predecessor chain. -/
def selectedSeed (F : X → X) (K : Set X) (a : ℕ → X) : ℕ → Set X
  | 0 => K
  | n+1 => connectedComponentIn (F ⁻¹' selectedSeed F K a n) (a (n+1))

/-- The geometric model seed chain is not an arbitrary selected chain.
Starting with the constructed central mark and choosing the actual
critical-limb inverse points, the whole selected seed lifts exactly,
including at depth zero. This identifies the anchors for the L chain. -/
theorem selectedSeed_full_preimage [CompactSpace X] [T2Space Y]
    (p : X → Y) (F : X → X) (G : Y → Y)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y, IsPreconnected (p ⁻¹' {y}))
    (hs : Semiconj p F G) (P : ℕ) (U : Set Y) (a : ℕ → X)
    (h0 : a 0 ∈ centralMark F P (p ⁻¹' U))
    (ha : ∀ n, F (a (n+1)) = a n) :
    ∀ n, p ⁻¹' selectedSeed G (centralMark G P U) (p ∘ a) n =
      selectedSeed F (centralMark F P (p ⁻¹' U)) a n := by
  have hmem : ∀ n, a n ∈ selectedSeed F (centralMark F P (p ⁻¹' U)) a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      apply mem_connectedComponentIn
      change F (a (n+1)) ∈ selectedSeed F (centralMark F P (p ⁻¹' U)) a n
      rw [ha n]
      exact ih
  have hbase : selectedSeed F (centralMark F P (p ⁻¹' U)) a 0 =
      p ⁻¹' selectedSeed G (centralMark G P U) (p ∘ a) 0 :=
    (centralMark_full_preimage p F G hs P U).symm
  have hchain := selected_pullback_chain_full_lift p F G hp hsurj hf hs
    (selectedSeed F (centralMark F P (p ⁻¹' U)) a)
    (selectedSeed G (centralMark G P U) (p ∘ a)) (fun n => a (n+1))
    hbase (fun _ => rfl) (fun _ => rfl)
    (fun n => by rw [ha n]; exact hmem n)
  exact fun n => (hchain n).symm

/-- The physical and model selected chains with the source critical
predecessor anchors. Their base sets and phase marks are calculated
from the common rational cuts; there is no base full-lift or mark
correspondence hypothesis. -/
theorem constructed_selected_all_depths [CompactSpace X] [T2Space Y]
    (p : X → Y) (F : X → X) (G : Y → Y)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y, IsPreconnected (p ⁻¹' {y}))
    (hs : Semiconj p F G)
    (himage : ∀ y, F '' (p ⁻¹' {y}) = p ⁻¹' {G y})
    (P : ℕ) (U E : Set Y) (alpha : X) (a : ℕ → X)
    (hα : p ⁻¹' ({p alpha} : Set Y) = {alpha})
    (hne : a 0 ≠ alpha)
    (h0 : a 0 ∈ assembledCarrier F P (p ⁻¹' U) (p ⁻¹' E))
    (ha : ∀ n, F (a (n+1)) = a n) :
    let T := assembledCarrier F P (p ⁻¹' U) (p ⁻¹' E)
    let B := assembledCarrier G P U E
    let D := connectedComponentIn ({alpha} : Set X)ᶜ (a 0)
    let V := connectedComponentIn ({p alpha} : Set Y)ᶜ (p (a 0))
    (∀ n, p ⁻¹' selected G B V (p ∘ a) n = selected F T D a n) ∧
    (∀ i, p ⁻¹' phaseMark G P U i = phaseMark F P (p ⁻¹' U) i) ∧
    (∀ i, p '' phaseMark F P (p ⁻¹' U) i = phaseMark G P U i) := by
  dsimp only
  let T := assembledCarrier F P (p ⁻¹' U) (p ⁻¹' E)
  let B := assembledCarrier G P U E
  let D := connectedComponentIn ({alpha} : Set X)ᶜ (a 0)
  let V := connectedComponentIn ({p alpha} : Set Y)ᶜ (p (a 0))
  have hT : T = p ⁻¹' B := (assembledCarrier_full_preimage p F G hs himage P U E).symm
  have hD : D = p ⁻¹' V :=
    punctured_component_full_lift p hp hsurj hf alpha (a 0) hα hne
  have hbase : selected F T D a 0 = p ⁻¹' selected G B V (p ∘ a) 0 := by
    change T ∩ D = p ⁻¹' (B ∩ V)
    rw [hT,hD,preimage_inter]
  have hmem : a 0 ∈ T ∩ D := ⟨h0,mem_connectedComponentIn hne⟩
  have hchain := selected_pullback_chain_full_lift p F G hp hsurj hf hs
    (selected F T D a) (selected G B V (p ∘ a)) (fun n => a (n+1))
    hbase (fun _ => rfl) (fun _ => rfl)
    (fun n => by rw [ha n]; exact selected_anchor F T D a hmem ha n)
  refine ⟨fun n => (hchain n).symm, ?_,?_⟩
  · exact phaseMark_full_preimage p F G hs himage P U
  · intro i
    rw [← phaseMark_full_preimage p F G hs himage P U i]
    exact image_preimage_eq _ hsurj

/-- Actual quadratic specialization. Two independent rational sides
give the period-P return sector in Milnor's tuning construction.
Both the model marks and the physical marks are formed by their own
survivor, inverse and image operations. The physical map is the
quadratic iterate on its actual bounded-orbit locus. -/
theorem quadratic_two_cut_selected_lift [T2Space Y]
    (c : ℂ) (p : quadraticFilled c → Y) (G : Y → Y)
    (w : A → Y) (I : A → Set (quadraticFilled c))
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y, IsPreconnected (p ⁻¹' {y}))
    (hs : Semiconj p (quadraticFilledMap c) G)
    (hfiniteG : ∀ y : Y, (G ⁻¹' {y}).Finite)
    (hfiniteOrbit : ∀ x : quadraticFilled c,
      (∃ m n : ℕ, m < n ∧ ((quadraticFilledMap c)^[m]) x =
        ((quadraticFilledMap c)^[n]) x) → p ⁻¹' ({p x} : Set Y) = {x})
    (hIne : ∀ t, (I t).Nonempty)
    (hcover : ∀ x, ∃ t, x ∈ I t)
    (hmark : ∀ t x, x ∈ I t → p x = w t)
    (D₀ D₁ : RayCut (quadraticFilledMap c) p w I)
    (P : ℕ) (E : Set Y) (alpha : quadraticFilled c) (a : ℕ → quadraticFilled c)
    (hα : quadraticFilledMap c alpha = alpha) (hne : a 0 ≠ alpha)
    (h0 : a 0 ∈ assembledCarrier (quadraticFilledMap c) P
      (D₀.C ∩ D₁.C) (p ⁻¹' E))
    (ha : ∀ n, quadraticFilledMap c (a (n+1)) = a n) :
    let F := quadraticFilledMap c
    let U := (w '' D₀.side) ∩ (w '' D₁.side)
    let T := assembledCarrier F P (D₀.C ∩ D₁.C) (p ⁻¹' E)
    let B := assembledCarrier G P U E
    let D := connectedComponentIn ({alpha} : Set (quadraticFilled c))ᶜ (a 0)
    let V := connectedComponentIn ({p alpha} : Set Y)ᶜ (p (a 0))
    (∀ n, p ⁻¹' selected G B V (p ∘ a) n = selected F T D a n) ∧
    (∀ i, p ⁻¹' phaseMark G P U i = phaseMark F P (D₀.C ∩ D₁.C) i) ∧
    (∀ i, p '' phaseMark F P (D₀.C ∩ D₁.C) i = phaseMark G P U i) := by
  letI : CompactSpace (quadraticFilled c) :=
    isCompact_iff_compactSpace.mp (quadratic_filled_compact c)
  have hcut₀ := rayCut_full_preimage (quadraticFilledMap c) p w I hf hfiniteOrbit
    hIne hcover hmark D₀
  have hcut₁ := rayCut_full_preimage (quadraticFilledMap c) p w I hf hfiniteOrbit
    hIne hcover hmark D₁
  let U := (w '' D₀.side) ∩ (w '' D₁.side)
  have hU : p ⁻¹' U = D₀.C ∩ D₁.C := by
    change p ⁻¹' ((w '' D₀.side) ∩ (w '' D₁.side)) = _
    rw [preimage_inter,hcut₀,hcut₁]
  have hαsingle : p ⁻¹' ({p alpha} : Set Y) = {alpha} :=
    hfiniteOrbit alpha ⟨0,1,by omega,by simpa using hα.symm⟩
  have himage := quadratic_filled_fiber_image c p G hp hsurj hs hf hfiniteG
  have ht := constructed_selected_all_depths p (quadraticFilledMap c) G
    hp hsurj hf hs himage P U E alpha a hαsingle hne
    (by rw [hU]; exact h0) ha
  dsimp only at ht ⊢
  rw [hU] at ht
  exact ht

end LoopsStationaryRationalCutLift
