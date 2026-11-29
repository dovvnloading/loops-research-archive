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



/-- The complete central inverse is forced by the return degree,
rather than by how the little Julia continuum was constructed.
The three noncentral maps are injective; over a noncritical return
target the degree-two filled return supplies both distinct roots.
The unique ambient critical fiber handles the exceptional target. -/
theorem cycle4_central_of_return_degree (G : Y → Y) (crit : Y)
    (Z O T H : Set Y) (hc : crit ∈ Z)
    (h01 : G '' Z = O) (h12 : G '' O = T)
    (h23 : G '' T = H) (h30 : G '' H = Z)
    (hi1 : InjOn G O) (hi2 : InjOn G T) (hi3 : InjOn G H)
    (hcrit : G ⁻¹' {G crit} = {crit})
    (hdegree : ∀ x u v : Y, G x = G u → G x = G v →
      x = u ∨ x = v ∨ u = v)
    (htwo : ∀ y ∈ Z, y ≠ return4 G crit →
      ∃ x ∈ Z, ∃ z ∈ Z, x ≠ z ∧ return4 G x = y ∧ return4 G z = y) :
    G ⁻¹' O = Z := by
  have hi : InjOn (fun y => G (G (G y))) O := by
    intro x hx y hy he
    exact hi1 hx hy (hi2 (phase_image_mem G h12 hx)
      (phase_image_mem G h12 hy)
      (hi3 (phase_image_mem G h23 (phase_image_mem G h12 hx))
        (phase_image_mem G h23 (phase_image_mem G h12 hy)) he))
  apply Subset.antisymm
  · intro x hx
    have hy : G x ∈ O := hx
    by_cases he : G x = G crit
    · have hm : x ∈ G ⁻¹' {G crit} := he
      rw [hcrit] at hm
      have hxcrit : x = crit := mem_singleton_iff.mp hm
      rwa [hxcrit]
    · have hnc : G (G (G (G x))) ≠ return4 G crit := by
        intro h
        exact he (hi hy (phase_image_mem G h01 hc) h)
      have ht := phase_image_mem G h30
        (phase_image_mem G h23 (phase_image_mem G h12 hy))
      obtain ⟨u,hu,v,hv,huv,huR,hvR⟩ := htwo _ ht hnc
      have huG : G u = G x := hi (phase_image_mem G h01 hu) hy huR
      have hvG : G v = G x := hi (phase_image_mem G h01 hv) hy hvR
      rcases hdegree x u v huG.symm hvG.symm with h | h | h
      · exact h.symm ▸ hu
      · exact h.symm ▸ hv
      · exact False.elim (huv h)
  · intro x hx
    exact phase_image_mem G h01 hx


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
    apply ih (return4_maps_cycle G crit A hx)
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




/-! ## Exclusion of extra invariant branches

The order on a periodic component is the rooted dendrite order.
A strictly monotone orbit converges in the compact dendrite. On the
natural periodically repelling model a convergent return orbit is
eventually stationary, by lifting it to its singleton periodic fiber.
-/

def forwardSeq {W : Type*} (F : W → W) (x : W) : ℕ → W
  | 0 => x
  | n+1 => F (forwardSeq F x n)

private theorem forwardSeq_add {W : Type*} (F : W → W) (x : W) (m n : ℕ) :
    forwardSeq F (forwardSeq F x m) n = forwardSeq F x (m+n) := by
  induction n with
  | zero => simp [forwardSeq]
  | succ n ih =>
    rw [Nat.add_succ]
    change F (forwardSeq F (forwardSeq F x m) n) = F (forwardSeq F x (m+n))
    exact congrArg F ih

private theorem forwardSeq_mem {W : Type*} (F : W → W) (C : Set W)
    (h : MapsTo F C C) {x : W} (hx : x ∈ C) :
    ∀ n, forwardSeq F x n ∈ C := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => exact h ih

/-- A periodic branch disjoint from the central mark has a rooted
order, and its injective return preserves that order. The witness is
chosen near the fixed root, not assumed to have a convergent orbit. -/
structure PeriodicBranchOrder (H : Y → Y) (C : Set Y) where
  rel : Y → Y → Prop
  injectiveOn : InjOn H C
  preserve : ∀ {x y : Y}, x ∈ C → y ∈ C →
    rel x y → rel (H x) (H y)
  witness : ∃ x ∈ C, x ≠ H x ∧ (rel x (H x) ∨ rel (H x) x)
  limits : ∀ u : ℕ → Y,
    ((∀ n, rel (u n) (u (n+1))) ∨ (∀ n, rel (u (n+1)) (u n))) →
    ∃ w, Filter.Tendsto u Filter.atTop (𝓝 w)

/-- On a map with no nonstationary convergent forward orbit, there
cannot be a periodic branch with these rooted-order properties. -/
theorem no_ordered_periodic_branch (H : Y → Y) (C : Set Y)
    (D : PeriodicBranchOrder H C) (hmap : MapsTo H C C)
    (hnoasym : ∀ x w, Filter.Tendsto (forwardSeq H x) Filter.atTop (𝓝 w) →
      ∃ n, forwardSeq H x n = forwardSeq H x (n+1)) : False := by
  obtain ⟨x, hx, hne, hrel⟩ := D.witness
  have hm := forwardSeq_mem H C hmap hx
  have hstrict : ∀ n, forwardSeq H x n ≠ forwardSeq H x (n+1) := by
    intro n
    induction n with
    | zero => exact hne
    | succ n ih =>
      intro he
      exact ih (D.injectiveOn (hm n) (hm (n+1)) he)
  have hmono :
      (∀ n, D.rel (forwardSeq H x n) (forwardSeq H x (n+1))) ∨
      (∀ n, D.rel (forwardSeq H x (n+1)) (forwardSeq H x n)) := by
    rcases hrel with hu | hd
    · left
      intro n
      induction n with
      | zero => exact hu
      | succ n ih => exact D.preserve (hm n) (hm (n+1)) ih
    · right
      intro n
      induction n with
      | zero => exact hd
      | succ n ih => exact D.preserve (hm (n+1)) (hm n) ih
  obtain ⟨w, hw⟩ := D.limits (forwardSeq H x) hmono
  obtain ⟨n, hn⟩ := hnoasym x w hw
  exact hstrict n hn

def NoAsymptoticOrbit (R : Y → Y) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x w,
    Filter.Tendsto (forwardSeq (fun y => forwardSeq R y m) x)
      Filter.atTop (𝓝 w) →
    ∃ n, forwardSeq (fun y => forwardSeq R y m) x n =
      forwardSeq (fun y => forwardSeq R y m) x (n+1)

/-- Components of the difference of two nested subdendrites. The
null-family property is expressed along injective itineraries; no
condition asserts that the difference is empty. The periodic order
data are obtained at the unique attachment root of a periodic branch. -/
structure TrappingBranchData (R : Y → Y) (A B U : Set Y) (ι : Type*) where
  branch : ι → Set Y
  step : ι → ι
  cover : ∀ x ∈ B \ A, ∃ i, x ∈ branch i
  sub : ∀ i, branch i ⊆ B \ A
  maps : ∀ i, MapsTo R (branch i) (branch (step i))
  nullFamily : ∀ i, Injective (forwardSeq step i) →
    ∃ N, ∀ n, N ≤ n → branch (forwardSeq step i n) ⊆ U
  order : ∀ i m, 0 < m → forwardSeq step i m = i →
    PeriodicBranchOrder (fun x => forwardSeq R x m) (branch i)

private theorem branch_orbit_mem {ι : Type*} (R : Y → Y) (A B U : Set Y)
    (D : TrappingBranchData R A B U ι) (i : ι) {x : Y}
    (hx : x ∈ D.branch i) :
    ∀ n, forwardSeq R x n ∈ D.branch (forwardSeq D.step i n) := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => exact D.maps (forwardSeq D.step i n) ih

/-- A nested invariant continuum cannot have an extra component:
either its orbit of components never repeats, and nullness traps
its tail inside the isolating neighbourhood, or it is eventually
periodic and the rooted-order argument gives a contradiction. -/
theorem trapping_branch_unique {ι : Type*} (R : Y → Y) (A B U : Set Y)
    (hAB : A ⊆ B) (D : TrappingBranchData R A B U ι)
    (htrap : ∀ x, (∀ n, forwardSeq R x n ∈ U) → x ∈ A)
    (hnoasym : NoAsymptoticOrbit R) : A = B := by
  apply Subset.antisymm hAB
  intro x hx
  by_contra hnot
  obtain ⟨i, hi⟩ := D.cover x ⟨hx, hnot⟩
  have hm := branch_orbit_mem R A B U D i hi
  by_cases hinj : Injective (forwardSeq D.step i)
  · obtain ⟨N, hN⟩ := D.nullFamily i hinj
    have htail : ∀ n, forwardSeq R (forwardSeq R x N) n ∈ U := by
      intro n
      rw [forwardSeq_add]
      exact hN (N+n) (by omega) (hm (N+n))
    exact (D.sub (forwardSeq D.step i N) (hm N)).2
      (htrap (forwardSeq R x N) htail)
  · have hrep : ∃ m n : ℕ, m < n ∧
        forwardSeq D.step i m = forwardSeq D.step i n := by
      by_contra hnr
      apply hinj
      intro m n he
      rcases lt_trichotomy m n with hlt | heq | hgt
      · exact False.elim (hnr ⟨m,n,hlt,he⟩)
      · exact heq
      · exact False.elim (hnr ⟨n,m,hgt,he.symm⟩)
    obtain ⟨m,n,hmn,he⟩ := hrep
    let j := forwardSeq D.step i m
    let k := n-m
    have hk : 0 < k := by dsimp [k]; omega
    have hp : forwardSeq D.step j k = j := by
      change forwardSeq D.step (forwardSeq D.step i m) (n-m) =
        forwardSeq D.step i m
      rw [forwardSeq_add, show m+(n-m)=n by omega]
      exact he.symm
    have hmaps : MapsTo (fun y => forwardSeq R y k) (D.branch j) (D.branch j) := by
      intro y hy
      have hh := branch_orbit_mem R A B U D j hy k
      rw [hp] at hh
      exact hh
    exact no_ordered_periodic_branch _ _ (D.order j k hk hp) hmaps
      (hnoasym k hk)

/-- Two marked degree-two primitive cycles have identical phases
when one is the isolating survivor with a dense backward critical
orbit. The arbitrary second cycle is never defined by the survivor. -/
theorem cycle4_unique {ι : Type*} (G : Y → Y) (crit : Y)
    (A B : PrimitiveCycle4 G crit) (U : Set Y)
    (hlocal : ∀ S : Set Y, IsConnected S → crit ∉ S → InjOn G S)
    (hdense : A.zero ⊆ closure
      {x | x ∈ A.zero ∧ ∃ n : ℕ, ((return4 G)^[n]) x = crit})
    (htrap : ∀ x, (∀ n, forwardSeq (return4 G) x n ∈ U) → x ∈ A.zero)
    (hnoasym : NoAsymptoticOrbit (return4 G))
    (hbranches : A.zero ⊆ B.zero →
      MapsTo (return4 G) (B.zero \ A.zero) (B.zero \ A.zero) →
      TrappingBranchData (return4 G) A.zero B.zero U ι) :
    A.zero = B.zero ∧ A.one = B.one ∧ A.two = B.two ∧ A.three = B.three := by
  have hAB := cycle4_contains_backward_dense G crit A B hlocal hdense
  have houtside : MapsTo (return4 G) (B.zero \ A.zero) (B.zero \ A.zero) := by
    intro x hx
    exact ⟨return4_maps_cycle G crit B hx.1,
      fun hy => hx.2 (cycle4_backward_cross G crit B A hlocal hx.1 hy)⟩
  have h0 := trapping_branch_unique (return4 G) A.zero B.zero U hAB
    (hbranches hAB houtside) htrap hnoasym
  have h1 : A.one = B.one := by rw [← A.map01, ← B.map01, h0]
  have h2 : A.two = B.two := by rw [← A.map12, ← B.map12, h1]
  have h3 : A.three = B.three := by rw [← A.map23, ← B.map23, h2]
  exact ⟨h0,h1,h2,h3⟩

def cycle4Mark {G : Y → Y} {crit : Y} (A : PrimitiveCycle4 G crit)
    (i : Fin 4) : Set Y :=
  if i.val = 0 then A.zero else if i.val = 1 then A.one
  else if i.val = 2 then A.two else A.three

/-- A named geometric carrier can be checked by its two source
properties, containment of each marked geodesic and absence of
extraneous projections. These imply both regulated-hull properties;
in particular they do not assume that it is saturated. -/
theorem named_carrier_from_geodesics (p : X → Y) (D : ArcSystem Y)
    (a : X) (M T : Set X) (B : Set Y)
    (ha : a ∈ M) (hB : IsPreconnected B) (hMB : p '' M ⊆ B)
    (hBleast : ∀ S : Set Y, IsPreconnected S → p '' M ⊆ S → B ⊆ S)
    (hpaths : ∀ x ∈ M, ∀ y ∈ M, p ⁻¹' (D.arc (p x) (p y)) ⊆ T)
    (hproj : p '' T ⊆ B) :
    Regulated p D T ∧ (∀ W : Set X, Regulated p D W → M ⊆ W → T ⊆ W) := by
  have hstar := model_hull_eq_arcStar D (p a) (p '' M) B
    (mem_image_of_mem p ha) hB hMB hBleast
  have hlift : p ⁻¹' B ⊆ T := by
    intro x hx
    have hx' : p x ∈ B := hx
    rw [hstar] at hx'
    obtain ⟨y, ⟨z,hz,rfl⟩, hxy⟩ := hx'
    exact hpaths a ha z hz hxy
  constructor
  · intro x hx y hy
    exact fun z hz => hlift (D.contained B hB (p x)
      (hproj (mem_image_of_mem p hx)) (p y) (hproj (mem_image_of_mem p hy)) hz)
  · intro W hW hMW x hx
    have hx' := hproj (mem_image_of_mem p hx)
    rw [hstar] at hx'
    obtain ⟨y, ⟨z,hz,rfl⟩, hxy⟩ := hx'
    exact hW a (hMW ha) z (hMW hz) hxy

/-- The named-object conclusion on the actual filled quadratic
locus. The constructed cycle A and the independently supplied
source cycle B are not equated in the inputs. The source carrier T
is not defined as a preimage. Its two path conditions refer to the
unique geodesic continua and marked hull, not to any selected lift.
-/
theorem named_period4_geometric_lift {ι : Type*} [T2Space Y]
    (c : ℂ) (p : quadraticFilled c → Y) (G : Y → Y)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y, IsPreconnected (p ⁻¹' {y}))
    (hs : Semiconj p (quadraticFilledMap c) G)
    (crit alpha : quadraticFilled c) (a : ℕ → quadraticFilled c)
    (A B : PrimitiveCycle4 G (p crit)) (U : Set Y)
    (hlocal : ∀ S : Set Y, IsConnected S → p crit ∉ S → InjOn G S)
    (hdense : A.zero ⊆ closure
      {x | x ∈ A.zero ∧ ∃ n : ℕ, ((return4 G)^[n]) x = p crit})
    (htrap : ∀ x, (∀ n, forwardSeq (return4 G) x n ∈ U) → x ∈ A.zero)
    (hnoasym : NoAsymptoticOrbit (return4 G))
    (hbranches : A.zero ⊆ B.zero →
      MapsTo (return4 G) (B.zero \ A.zero) (B.zero \ A.zero) →
      TrappingBranchData (return4 G) A.zero B.zero U ι)
    (K : Fin 4 → Set (quadraticFilled c))
    (hcut : ∀ i, p ⁻¹' cycle4Mark A i = K i)
    (D : ArcSystem Y) (T : Set (quadraticFilled c)) (Tcom : Set Y)
    (hTcom : IsPreconnected Tcom)
    (hmarks : (⋃ i, cycle4Mark B i) ⊆ Tcom)
    (hTcomleast : ∀ W : Set Y, IsPreconnected W →
      (⋃ i, cycle4Mark B i) ⊆ W → Tcom ⊆ W)
    (hpaths : ∀ x ∈ (⋃ i, K i), ∀ y ∈ (⋃ i, K i),
      p ⁻¹' (D.arc (p x) (p y)) ⊆ T)
    (hproj : p '' T ⊆ Tcom)
    (h0 : a 0 ∈ K 0)
    (hα : p ⁻¹' ({p alpha} : Set Y) = {alpha})
    (hne : a 0 ≠ alpha)
    (ha : ∀ n, quadraticFilledMap c (a (n+1)) = a n) :
    let F := quadraticFilledMap c
    let L := connectedComponentIn ({alpha} : Set (quadraticFilled c))ᶜ (a 0)
    let Lcom := connectedComponentIn ({p alpha} : Set Y)ᶜ (p (a 0))
    (∀ n, p ⁻¹' selected G Tcom Lcom (p ∘ a) n = selected F T L a n) ∧
    (∀ i, p ⁻¹' cycle4Mark B i = K i) ∧
    (∀ i, p '' K i = cycle4Mark B i) ∧ T = p ⁻¹' Tcom := by
  letI : CompactSpace (quadraticFilled c) :=
    isCompact_iff_compactSpace.mp (quadratic_filled_compact c)
  obtain ⟨e0,e1,e2,e3⟩ := cycle4_unique G (p crit) A B U hlocal hdense
    htrap hnoasym hbranches
  have he : ∀ i, cycle4Mark A i = cycle4Mark B i := by
    intro i
    simp only [cycle4Mark,e0,e1,e2,e3]
  have hnamed : ∀ i, p ⁻¹' cycle4Mark B i = K i := by
    intro i
    rw [← he i]
    exact hcut i
  have himages : ∀ i, p '' K i = cycle4Mark B i := by
    intro i
    rw [← hnamed i]
    exact image_preimage_eq _ hsurj
  let M : Set (quadraticFilled c) := ⋃ i, K i
  have hMimage : p '' M = ⋃ i, cycle4Mark B i := by
    rw [show p '' M = ⋃ i, p '' K i from image_iUnion]
    simp only [himages]
  have ham : a 0 ∈ M := mem_iUnion.mpr ⟨0,h0⟩
  have hMB : p '' M ⊆ Tcom := by rw [hMimage]; exact hmarks
  have hleast : ∀ W : Set Y, IsPreconnected W → p '' M ⊆ W → Tcom ⊆ W := by
    intro W hw hm
    apply hTcomleast W hw
    rwa [← hMimage]
  have ⟨hreg,hregleast⟩ := named_carrier_from_geodesics p D (a 0) M T Tcom
    ham hTcom hMB hleast hpaths hproj
  have hMT : M ⊆ T := fun x hx => hpaths x hx x hx (D.left _ _)
  have hT := regulated_hull_unique p D (a 0) M T Tcom ham hTcom hMB hleast
    hMT hreg hregleast
  dsimp only
  let F := quadraticFilledMap c
  let L := connectedComponentIn ({alpha} : Set (quadraticFilled c))ᶜ (a 0)
  let Lcom := connectedComponentIn ({p alpha} : Set Y)ᶜ (p (a 0))
  have hL : L = p ⁻¹' Lcom :=
    punctured_component_full_lift p hp hsurj hf alpha (a 0) hα hne
  have hbase : selected F T L a 0 = p ⁻¹' selected G Tcom Lcom (p ∘ a) 0 := by
    change T ∩ L = p ⁻¹' (Tcom ∩ Lcom)
    rw [hT,hL,preimage_inter]
  have hmem : a 0 ∈ T ∩ L := ⟨hMT ham,mem_connectedComponentIn hne⟩
  have haF : ∀ n, F (a (n+1)) = a n := ha
  have hchain := selected_pullback_chain_full_lift p F G hp hsurj hf hs
    (selected F T L a) (selected G Tcom Lcom (p ∘ a)) (fun n => a (n+1))
    hbase (fun _ => rfl) (fun _ => rfl)
    (fun n => by rw [haF n]; exact selected_anchor F T L a hmem haF n)
  exact ⟨fun n => (hchain n).symm,hnamed,himages,hT⟩


/-! ## Decomposition of the actual geometric-lift predicate -/

/-- The target sets are independent named subsets of the actual
quadratic filled locus and its geometric model. They are not
defined as phaseMark or assembledCarrier. The period and portrait
are part of the native input, not tests of the target conclusion. -/
structure NativeGeometricLiftInstance (Y : Type*) where
  parameter : ℂ
  projection : quadraticFilled parameter → Y
  period : ℕ
  horizon : ℕ
  leftAngle : ℚ
  rightAngle : ℚ
  physicalMark : ℕ → Set (quadraticFilled parameter)
  modelMark : ℕ → Set Y
  physicalSelected : ℕ → Set (quadraticFilled parameter)
  modelSelected : ℕ → Set Y

def NativeGeometricLiftConclusion (N : NativeGeometricLiftInstance Y) : Prop :=
  (∀ n, n ≤ N.horizon →
    N.projection ⁻¹' N.modelSelected n = N.physicalSelected n) ∧
  (∀ i, i < N.period → N.projection '' N.physicalMark i ⊆ N.modelMark i)

theorem native_lift_incidence (N : NativeGeometricLiftInstance Y)
    (h : NativeGeometricLiftConclusion N)
    (n i : ℕ) (hn : n ≤ N.horizon) (hi : i < N.period)
    (hinc : N.modelMark i ⊆ N.modelSelected n) :
    N.physicalMark i ⊆ N.physicalSelected n := by
  intro x hx
  rw [← h.1 n hn]
  exact hinc (h.2 i hi (mem_image_of_mem N.projection hx))

/-- The period-four source interface. The analytic construction of
the cut data, the independent return cycle, the branch geometry,
and the named paths is verified in NOTE.md §§1–4. In particular
there is no input identifying the independent model marks with the
constructed cycle, or asserting a full-preimage equality for T or
for either named selected chain. -/
structure NativePeriodFourData (N : NativeGeometricLiftInstance Y) (ι : Type*) where
  G : Y → Y
  continuous : Continuous N.projection
  onto : Surjective N.projection
  fibers : ∀ y, IsPreconnected (N.projection ⁻¹' {y})
  conjugacy : Semiconj N.projection (quadraticFilledMap N.parameter) G
  fiberImage : ∀ y, quadraticFilledMap N.parameter '' (N.projection ⁻¹' {y}) =
    N.projection ⁻¹' {G y}
  critical : quadraticFilled N.parameter
  alpha : quadraticFilled N.parameter
  anchors : ℕ → quadraticFilled N.parameter
  constructed : PrimitiveCycle4 G (N.projection critical)
  sourceCycle : PrimitiveCycle4 G (N.projection critical)
  cutRegion : Set Y
  constructedPhase : ∀ i : Fin 4,
    cycle4Mark constructed i = phaseMark G 4 cutRegion i.val
  physicalPhase : ∀ i : Fin 4, N.physicalMark i.val =
    phaseMark (quadraticFilledMap N.parameter) 4
      (N.projection ⁻¹' cutRegion) i.val
  modelPhase : ∀ i : Fin 4, N.modelMark i.val = cycle4Mark sourceCycle i
  neighbourhood : Set Y
  connectedInjectivity : ∀ S : Set Y, IsConnected S →
    N.projection critical ∉ S → InjOn G S
  backwardDensity : constructed.zero ⊆ closure
    {x | x ∈ constructed.zero ∧ ∃ n : ℕ,
      ((return4 G)^[n]) x = N.projection critical}
  trapping : ∀ x, (∀ n, forwardSeq (return4 G) x n ∈ neighbourhood) →
    x ∈ constructed.zero
  noAsymptotic : NoAsymptoticOrbit (return4 G)
  branches : constructed.zero ⊆ sourceCycle.zero →
    MapsTo (return4 G) (sourceCycle.zero \ constructed.zero)
      (sourceCycle.zero \ constructed.zero) →
    TrappingBranchData (return4 G) constructed.zero sourceCycle.zero neighbourhood ι
  arcs : ArcSystem Y
  physicalCarrier : Set (quadraticFilled N.parameter)
  modelCarrier : Set Y
  modelConnected : IsPreconnected modelCarrier
  modelContainsMarks : (⋃ i, cycle4Mark sourceCycle i) ⊆ modelCarrier
  modelLeast : ∀ W : Set Y, IsPreconnected W →
    (⋃ i, cycle4Mark sourceCycle i) ⊆ W → modelCarrier ⊆ W
  physicalPaths : ∀ x ∈ (⋃ i : Fin 4, N.physicalMark i.val),
    ∀ y ∈ (⋃ i : Fin 4, N.physicalMark i.val),
      N.projection ⁻¹' (arcs.arc (N.projection x) (N.projection y)) ⊆ physicalCarrier
  physicalProjection : N.projection '' physicalCarrier ⊆ modelCarrier
  criticalAnchor : anchors 0 ∈ N.physicalMark 0
  alphaFiber : N.projection ⁻¹' ({N.projection alpha} : Set Y) = {alpha}
  anchorNe : anchors 0 ≠ alpha
  anchorStep : ∀ n, quadraticFilledMap N.parameter (anchors (n+1)) = anchors n
  physicalChain : ∀ n, N.physicalSelected n =
    selected (quadraticFilledMap N.parameter) physicalCarrier
      (connectedComponentIn ({alpha} : Set (quadraticFilled N.parameter))ᶜ
        (anchors 0)) anchors n
  modelChain : ∀ n, N.modelSelected n =
    selected G modelCarrier
      (connectedComponentIn ({N.projection alpha} : Set Y)ᶜ
        (N.projection (anchors 0))) (N.projection ∘ anchors) n

/-- A particular portrait defines a class before any lift equality
is tested. Its complement consists precisely of the other portraits. -/
def PeriodFourPortrait (P : ℕ) (left right : ℚ) : Prop :=
  P = 4 ∧ left = 1/5 ∧ right = 4/15

/-- The fixed-portrait actual-instance case, including the previously
proved rational-cut transport. The two independent source objects
are identified by the two uniqueness theorems in the proof above. -/
theorem native_period4_case {ι : Type*} [T2Space Y]
    (N : NativeGeometricLiftInstance Y)
    (hportrait : PeriodFourPortrait N.period N.leftAngle N.rightAngle)
    (S : NativePeriodFourData N ι) :
    NativeGeometricLiftConclusion N := by
  have hcut : ∀ i : Fin 4, N.projection ⁻¹' cycle4Mark S.constructed i =
      N.physicalMark i.val := by
    intro i
    rw [S.constructedPhase i, S.physicalPhase i]
    exact phaseMark_full_preimage N.projection (quadraticFilledMap N.parameter)
      S.G S.conjugacy S.fiberImage 4 S.cutRegion i.val
  have ht := named_period4_geometric_lift N.parameter N.projection S.G
    S.continuous S.onto S.fibers S.conjugacy S.critical S.alpha S.anchors
    S.constructed S.sourceCycle S.neighbourhood S.connectedInjectivity
    S.backwardDensity S.trapping S.noAsymptotic S.branches
    (fun i : Fin 4 => N.physicalMark i.val) hcut S.arcs
    S.physicalCarrier S.modelCarrier S.modelConnected S.modelContainsMarks
    S.modelLeast S.physicalPaths S.physicalProjection S.criticalAnchor
    S.alphaFiber S.anchorNe S.anchorStep
  dsimp only at ht
  obtain ⟨hchain, _, himages, _⟩ := ht
  constructor
  · intro n hn
    rw [S.modelChain n, S.physicalChain n]
    exact hchain n
  · intro i hi
    have hi4 : i < 4 := by rw [← hportrait.1]; exact hi
    let j : Fin 4 := ⟨i,hi4⟩
    have hm := S.modelPhase j
    change N.modelMark i = cycle4Mark S.sourceCycle j at hm
    rw [hm]
    intro x hx
    rw [← himages j]
    exact hx

def KKL_STATIONARY_NONLC_PERIOD4_PORTRAIT_GEOMETRIC_LIFT
    {I : Type*} (N : I → NativeGeometricLiftInstance Y) : Prop :=
  ∀ i, PeriodFourPortrait (N i).period (N i).leftAngle (N i).rightAngle →
    NativeGeometricLiftConclusion (N i)

def KKL_STATIONARY_NONLC_OTHER_PORTRAITS_GEOMETRIC_LIFT
    {I : Type*} (N : I → NativeGeometricLiftInstance Y) : Prop :=
  ∀ i, ¬ PeriodFourPortrait (N i).period (N i).leftAngle (N i).rightAngle →
    NativeGeometricLiftConclusion (N i)

/-- The fixed-portrait substatement is proved, with the source
realization interface constructed in the accompanying mathematics. -/
theorem period4_portrait_case_proved {I ι : Type*} [T2Space Y]
    (N : I → NativeGeometricLiftInstance Y)
    (source : ∀ i, PeriodFourPortrait (N i).period (N i).leftAngle
      (N i).rightAngle → NativePeriodFourData (N i) ι) :
    KKL_STATIONARY_NONLC_PERIOD4_PORTRAIT_GEOMETRIC_LIFT N := by
  intro i hi
  exact native_period4_case (N i) hi (source i hi)

/-- Exact decomposition of the two named geometric-lift conclusions.
Only the complementary portrait class is left after the preceding
case theorem; neither class is defined by success of a lift test. -/
theorem period4_portrait_decomposition {I : Type*}
    (N : I → NativeGeometricLiftInstance Y)
    (hfour : KKL_STATIONARY_NONLC_PERIOD4_PORTRAIT_GEOMETRIC_LIFT N)
    (hother : KKL_STATIONARY_NONLC_OTHER_PORTRAITS_GEOMETRIC_LIFT N) :
    ∀ i, NativeGeometricLiftConclusion (N i) := by
  intro i
  by_cases h : PeriodFourPortrait (N i).period (N i).leftAngle (N i).rightAngle
  · exact hfour i h
  · exact hother i h

theorem period4_portrait_remaining {I ι : Type*} [T2Space Y]
    (N : I → NativeGeometricLiftInstance Y)
    (source : ∀ i, PeriodFourPortrait (N i).period (N i).leftAngle
      (N i).rightAngle → NativePeriodFourData (N i) ι)
    (hother : KKL_STATIONARY_NONLC_OTHER_PORTRAITS_GEOMETRIC_LIFT N) :
    ∀ i, NativeGeometricLiftConclusion (N i) :=
  period4_portrait_decomposition N (period4_portrait_case_proved N source) hother

end LoopsStationaryRationalCutLift
