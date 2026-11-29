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


/-! ## Identification by primitive return cycles and regulated hulls -/

/-- The degree-two central step and the three noncritical phases of a
primitive period-four cycle. The data refer to geometric sets, not to
the vertices of a finite tree. -/
structure PrimitiveCycle4 (G : Y → Y) (crit : Y) where
  zero : Set Y
  one : Set Y
  two : Set Y
  three : Set Y
  critical : crit ∈ zero
  closedZero : IsClosed zero
  connOne : IsConnected one
  connTwo : IsConnected two
  connThree : IsConnected three
  avoidOne : crit ∉ one
  avoidTwo : crit ∉ two
  avoidThree : crit ∉ three
  central : G ⁻¹' one = zero
  map01 : G '' zero = one
  map12 : G '' one = two
  map23 : G '' two = three
  map30 : G '' three = zero

def return4 (G : Y → Y) : Y → Y := fun x => G (G (G (G x)))

private theorem phase_image_mem (G : Y → Y) {S T : Set Y}
    (h : G '' S = T) {x : Y} (hx : x ∈ S) : G x ∈ T := by
  rw [← h]
  exact mem_image_of_mem G hx

theorem return4_maps_cycle (G : Y → Y) (crit : Y) (A : PrimitiveCycle4 G crit) :
    MapsTo (return4 G) A.zero A.zero := by
  intro x hx
  exact phase_image_mem G A.map30
    (phase_image_mem G A.map23 (phase_image_mem G A.map12
      (phase_image_mem G A.map01 hx)))

private theorem common_phase_injective (G : Y → Y) (crit : Y)
    (hlocal : ∀ S : Set Y, IsConnected S → crit ∉ S → InjOn G S)
    {S T : Set Y} (hS : IsConnected S) (hT : IsConnected T)
    (hs : crit ∉ S) (ht : crit ∉ T) (hmeet : (S ∩ T).Nonempty) :
    InjOn G (S ∪ T) := by
  apply hlocal _ (IsConnected.union hmeet hS hT)
  intro hc
  exact hc.elim hs ht

private theorem backwards_common_phase (G : Y → Y)
    {S T V : Set Y} (hi : InjOn G (S ∪ T)) (hmap : G '' T = V)
    {x : Y} (hx : x ∈ S) (hy : G x ∈ V) : x ∈ T := by
  rw [← hmap] at hy
  obtain ⟨y, hy, he⟩ := hy
  have hxy : x = y := hi (Or.inl hx) (Or.inr hy) he.symm
  rw [hxy]
  exact hy

/-- Two independently marked cycles cannot make different choices
of a noncritical inverse branch on their common phase intersection.
The central inverse is complete for each degree-two cycle. -/
theorem cycle4_backward_cross (G : Y → Y) (crit : Y)
    (A B : PrimitiveCycle4 G crit)
    (hlocal : ∀ S : Set Y, IsConnected S → crit ∉ S → InjOn G S)
    {x : Y} (hx : x ∈ A.zero) (hy : return4 G x ∈ B.zero) :
    x ∈ B.zero := by
  have ha1 := phase_image_mem G A.map01 A.critical
  have hb1 := phase_image_mem G B.map01 B.critical
  have ha2 := phase_image_mem G A.map12 ha1
  have hb2 := phase_image_mem G B.map12 hb1
  have ha3 := phase_image_mem G A.map23 ha2
  have hb3 := phase_image_mem G B.map23 hb2
  have h1 := common_phase_injective G crit hlocal A.connOne B.connOne
    A.avoidOne B.avoidOne ⟨G crit, ha1, hb1⟩
  have h2 := common_phase_injective G crit hlocal A.connTwo B.connTwo
    A.avoidTwo B.avoidTwo ⟨G (G crit), ha2, hb2⟩
  have h3 := common_phase_injective G crit hlocal A.connThree B.connThree
    A.avoidThree B.avoidThree ⟨G (G (G crit)), ha3, hb3⟩
  have hx1 := phase_image_mem G A.map01 hx
  have hx2 := phase_image_mem G A.map12 hx1
  have hx3 := phase_image_mem G A.map23 hx2
  have hy3 : G (G (G x)) ∈ B.three :=
    backwards_common_phase G h3 B.map30 hx3 hy
  have hy2 : G (G x) ∈ B.two :=
    backwards_common_phase G h2 B.map23 hx2 hy3
  have hy1 : G x ∈ B.one :=
    backwards_common_phase G h1 B.map12 hx1 hy2
  rw [← B.central]
  exact hy1

/-- Density of the actual return's backward critical orbit forces
inclusion in every independently given primitive degree-two cycle.
No equality of the two marks is used. -/
theorem cycle4_contains_backward_dense (G : Y → Y) (crit : Y)
    (A B : PrimitiveCycle4 G crit)
    (hlocal : ∀ S : Set Y, IsConnected S → crit ∉ S → InjOn G S)
    (hdense : A.zero ⊆ closure
      {x | x ∈ A.zero ∧ ∃ n : ℕ, ((return4 G)^[n]) x = crit}) :
    A.zero ⊆ B.zero := by
  apply hdense.trans
  apply closure_minimal _ B.closedZero
  rintro x ⟨hx, n, hn⟩
  induction n generalizing x with
  | zero =>
    have he : x = crit := by simpa using hn
    rw [he]
    exact B.critical
  | succ n ih =>
    apply cycle4_backward_cross G crit A B hlocal hx
    apply ih (return4 G x) (return4_maps_cycle G crit A hx)
    simpa only [Function.iterate_succ_apply] using hn

/-- Data of the unique arcs of a dendrite. The separation theorem
implies that a preconnected subset contains the arc between each
pair of its points. -/
structure ArcSystem (Y : Type*) [TopologicalSpace Y] where
  arc : Y → Y → Set Y
  left : ∀ a b, a ∈ arc a b
  right : ∀ a b, b ∈ arc a b
  preconnected : ∀ a b, IsPreconnected (arc a b)
  contained : ∀ S : Set Y, IsPreconnected S →
    ∀ a ∈ S, ∀ b ∈ S, arc a b ⊆ S

def arcStar (D : ArcSystem Y) (a : Y) (M : Set Y) : Set Y :=
  {x | ∃ b ∈ M, x ∈ D.arc a b}

/-- The union of the arcs from one marked point to all marks is
preconnected. This does not use the choice of a finite subdivision. -/
theorem arcStar_preconnected (D : ArcSystem Y) (a : Y) (M : Set Y)
    (ha : a ∈ M) : IsPreconnected (arcStar D a M) := by
  intro U V hU hV hcov hmeetU hmeetV
  have hroot : a ∈ arcStar D a M := ⟨a, ha, D.left a a⟩
  rcases hcov hroot with haU | haV
  · obtain ⟨x, hxH, hxV⟩ := hmeetV
    obtain ⟨b, hb, hx⟩ := hxH
    have hs : D.arc a b ⊆ arcStar D a M := fun _ hz => ⟨b, hb, hz⟩
    obtain ⟨z, hz, hzU, hzV⟩ := D.preconnected a b U V hU hV
      (fun _ hz => hcov (hs hz)) ⟨a, D.left a b, haU⟩ ⟨x, hx, hxV⟩
    exact ⟨z, hs hz, hzU, hzV⟩
  · obtain ⟨x, hxH, hxU⟩ := hmeetU
    obtain ⟨b, hb, hx⟩ := hxH
    have hs : D.arc a b ⊆ arcStar D a M := fun _ hz => ⟨b, hb, hz⟩
    obtain ⟨z, hz, hzU, hzV⟩ := D.preconnected a b U V hU hV
      (fun _ hz => hcov (hs hz)) ⟨x, hx, hxU⟩ ⟨a, D.left a b, haV⟩
    exact ⟨z, hs hz, hzU, hzV⟩

/-- An independently specified least connected model hull equals the
arc hull of its marks. -/
theorem model_hull_eq_arcStar (D : ArcSystem Y) (a : Y) (M B : Set Y)
    (ha : a ∈ M) (hB : IsPreconnected B) (hMB : M ⊆ B)
    (hleast : ∀ W : Set Y, IsPreconnected W → M ⊆ W → B ⊆ W) :
    B = arcStar D a M := by
  apply Subset.antisymm
  · exact hleast _ (arcStar_preconnected D a M ha)
      (fun b hb => ⟨b, hb, D.right a b⟩)
  · rintro x ⟨b, hb, hx⟩
    exact D.contained B hB a (hMB ha) b (hMB hb) hx

/-- Convexity for the source geodesic continua, including the entire
fiber if two endpoints have the same projection. -/
def Regulated (p : X → Y) (D : ArcSystem Y) (T : Set X) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, p ⁻¹' (D.arc (p a) (p b)) ⊆ T

/-- The unique least regulated physical hull of the marked sets is
the full lift of the independently specified least model hull. The
physical set W is arbitrary and not defined to be that preimage. -/
theorem regulated_hull_unique (p : X → Y) (D : ArcSystem Y)
    (a : X) (M W : Set X) (B : Set Y)
    (ha : a ∈ M) (hB : IsPreconnected B) (hMB : p '' M ⊆ B)
    (hBleast : ∀ S : Set Y, IsPreconnected S → p '' M ⊆ S → B ⊆ S)
    (hMW : M ⊆ W) (hW : Regulated p D W)
    (hWleast : ∀ T : Set X, Regulated p D T → M ⊆ T → W ⊆ T) :
    W = p ⁻¹' B := by
  have hstar := model_hull_eq_arcStar D (p a) (p '' M) B
    (mem_image_of_mem p ha) hB hMB hBleast
  apply Subset.antisymm
  · apply hWleast
    · intro x hx y hy z hz
      exact D.contained B hB (p x) hx (p y) hy hz
    · intro x hx
      exact hMB (mem_image_of_mem p hx)
  · intro x hx
    have hx' : p x ∈ B := hx
    rw [hstar] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    obtain ⟨b, hb, rfl⟩ := hy
    exact hW a (hMW ha) b (hMW hb) hxy

/-- The assembled union is consequently independent of a partition
of the model hull into marked continua and its remaining geometric
pieces. -/
theorem regulated_hull_assembly (p : X → Y) (D : ArcSystem Y)
    (a : X) (M W : Set X) (B E : Set Y)
    (ha : a ∈ M) (hB : IsPreconnected B) (hMB : p '' M ⊆ B)
    (hBleast : ∀ S : Set Y, IsPreconnected S → p '' M ⊆ S → B ⊆ S)
    (hMW : M ⊆ W) (hW : Regulated p D W)
    (hWleast : ∀ T : Set X, Regulated p D T → M ⊆ T → W ⊆ T)
    (hmarks : p ⁻¹' (p '' M) = M) (hpartition : B = p '' M ∪ E) :
    W = M ∪ p ⁻¹' E := by
  rw [regulated_hull_unique p D a M W B ha hB hMB hBleast hMW hW hWleast,
    hpartition, preimage_union, hmarks]


end LoopsStationaryRationalCutLift
