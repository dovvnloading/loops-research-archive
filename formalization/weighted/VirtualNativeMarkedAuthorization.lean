import VirtualReachedCylinderAssembly
import Mathlib.Topology.Homotopy.Lifting

/-!
# Source-indexed marked equal-clock exhaustion

The source supplies the typed stages, the independently declared cylinders,
the complete proof-use catalog, and the authorized enlargement requests.
The access records retain the actual collar coordinates and lifted surface
points; they are not predicates on word labels. The catalog is an input,
not an assertion that a virtual Wave catalog has been constructed.
-/

namespace LoopsNativeVirtualAuthorization

open Set Function Filter
open scoped Topology BigOperators
open LoopsVirtualReachedCylinderAssembly
open LoopsQuadraticCylinderRamification LoopsQuadraticCylinderCensus
open LoopsQuadraticLocalRamification

abbrev Circle := {z : ℂ // ‖z‖ = 1}

def outerAnnulus (r : ℝ) : Set ℂ :=
  {z | r < ‖z‖ ∧ ‖z‖ < 1}

/-- A selected ideal boundary in an actual surface. X can retain distinct
lifted points even when their physical projections agree. The outer
collar is conformally charted and approaches the ideal end, not a point
in the interior of the surface. -/
structure PrimeEndCircle (X : Type*) [TopologicalSpace X] where
  surface : Set X
  collar : Set X
  radius : ℝ
  chart : ℂ → X
  physical : X → ℂ
  phase : Circle → ℝ

/-- The analytic collar certificate is an obligation on the supplied
record, not a proof field assumed of the source demand. -/
def PrimeEndCircle.Valid {X : Type*} [TopologicalSpace X]
    (B : PrimeEndCircle X) : Prop :=
  IsOpen B.surface ∧ IsOpen B.collar ∧ B.collar ⊆ B.surface ∧
  0 ≤ B.radius ∧ B.radius < 1 ∧
  (∃ h : outerAnnulus B.radius ≃ₜ B.collar,
    ∀ z : outerAnnulus B.radius, (h z : X) = B.chart z) ∧
  ContinuousOn B.physical B.surface ∧
  (∀ x ∈ B.surface, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ B.surface ∧
    ∃ V : Set ℂ, IsOpen V ∧ ∃ h : U ≃ₜ V,
      ∀ z : U, (h z : ℂ) = B.physical z) ∧
  DifferentiableOn ℂ (B.physical ∘ B.chart) (outerAnnulus B.radius) ∧
  (∀ (K : Set X), IsCompact K → K ⊆ B.surface →
    ∀ θ : Circle, ∃ ε > 0, ∀ z ∈ outerAnnulus B.radius,
      dist z (θ : ℂ) < ε → B.chart z ∉ K) ∧
  (∀ θ, B.phase θ ∈ Ico (0 : ℝ) 1) ∧
  (∀ θ, Complex.exp (2 * (Real.pi : ℂ) *
    (B.phase θ : ℂ) * Complex.I) = (θ : ℂ))

noncomputable def approach {X : Type*} [TopologicalSpace X]
    (B : PrimeEndCircle X) (θ : Circle) : Filter X :=
  Filter.map B.chart (nhdsWithin (θ : ℂ) (outerAnnulus B.radius))

def cyclic {X : Type*} [TopologicalSpace X] (B : PrimeEndCircle X)
    (a b d : Circle) : Prop :=
  (B.phase a < B.phase b ∧ B.phase b < B.phase d) ∨
  (B.phase b < B.phase d ∧ B.phase d < B.phase a) ∨
  (B.phase d < B.phase a ∧ B.phase a < B.phase b)

structure CircleMark (X : Type*) [TopologicalSpace X] where
  boundary : PrimeEndCircle X
  endpoints : Set Circle
  baseAccess : Option Circle

def CircleMark.Valid {X : Type*} [TopologicalSpace X] (M : CircleMark X) : Prop :=
  M.boundary.Valid ∧ IsClosed M.endpoints ∧ interior M.endpoints = ∅ ∧
  (∀ θ, M.baseAccess = some θ → θ ∈ M.endpoints)

inductive AccessKind where
  | iterate
  | covering
  | immersion

/-- A source-issued access request: the actual boundary circles, the
defined protected boundary domain, physical core incidences, and the
based lift are part of the request, not invented after word selection. -/
structure AccessRequest (X : Type*) [TopologicalSpace X] where
  sourceSurface : Set X
  targetSurface : Set X
  sourcePhysical : X → ℂ
  targetPhysical : X → ℂ
  sourceEndpoints : Set Circle
  targetEndpoints : Set Circle
  sourceBaseAccess : Option Circle
  targetBaseAccess : Option Circle
  kind : AccessKind
  clock : ℕ
  definedEnds : Set Circle
  sourceCore : Set X
  targetCore : Set X
  liftBasepoint : X
  basepoint : X

/-- The selected arrow constructs the actual source and target charted
markings, rather than requiring their analytic certificates in the
demand catalog. -/
structure AccessRecord (X : Type*) [TopologicalSpace X] where
  request : AccessRequest X
  source : CircleMark X
  target : CircleMark X
  map : X → X
  endMap : Circle → Circle
  pulledEndpoints : Set Circle

def AccessRecord.Valid {X : Type*} [TopologicalSpace X]
    (c : ℂ) (a : AccessRecord X) : Prop :=
  let R := a.request
  let S := a.source.boundary
  let T := a.target.boundary
  a.source.Valid ∧ a.target.Valid ∧
  S.surface = R.sourceSurface ∧ T.surface = R.targetSurface ∧
  S.physical = R.sourcePhysical ∧ T.physical = R.targetPhysical ∧
  a.source.endpoints = R.sourceEndpoints ∧ a.target.endpoints = R.targetEndpoints ∧
  a.source.baseAccess = R.sourceBaseAccess ∧ a.target.baseAccess = R.targetBaseAccess ∧
  MapsTo a.map S.surface T.surface ∧
  ContinuousOn a.map S.surface ∧
  (∀ x ∈ S.surface, T.physical (a.map x) = (quad c)^[R.clock] (S.physical x)) ∧
  R.sourceCore ⊆ S.surface ∧ R.targetCore ⊆ T.surface ∧
  MapsTo a.map R.sourceCore R.targetCore ∧
  R.liftBasepoint ∈ S.surface ∧ R.basepoint ∈ T.surface ∧
  a.map R.liftBasepoint = R.basepoint ∧
  a.source.endpoints ⊆ R.definedEnds ∧
  (∀ θ ∈ R.definedEnds, Tendsto a.map (approach S θ) (approach T (a.endMap θ))) ∧
  a.pulledEndpoints = R.definedEnds ∩ a.endMap ⁻¹' a.target.endpoints ∧
  IsClosed a.pulledEndpoints ∧ interior a.pulledEndpoints = ∅ ∧
  (R.kind = .immersion → R.clock = 0) ∧
  (R.kind = .covering → R.definedEnds = univ ∧
    (∃ hm : MapsTo a.map S.surface T.surface,
      IsCoveringMap (MapsTo.restrict a.map S.surface T.surface hm)) ∧
    IsCoveringMap a.endMap)

/-- The actual based loop representatives with closed lifts. This
keeps the subgroup information before taking homotopy classes. -/
def BasedLoop {X : Type*} [TopologicalSpace X] (S : Set X) (x : X)
    (γ : ℝ → X) : Prop :=
  ContinuousOn γ (Icc (0 : ℝ) 1) ∧ MapsTo γ (Icc (0 : ℝ) 1) S ∧
  γ 0 = x ∧ γ 1 = x

def ClosedLift {X : Type*} [TopologicalSpace X] (a : AccessRecord X)
    (γ : ℝ → X) : Prop :=
  ∃ δ : ℝ → X, BasedLoop a.source.boundary.surface a.request.liftBasepoint δ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, a.map (δ t) = γ t

/-- Actual terminal-cycle metadata, separately typed from the pre-root shift. -/
structure TerminalRecord where
  root : Set ℂ
  period : ℕ
  phase : ℕ
  clock : ℕ
  source : Set ℂ
  target : Set ℂ

def TerminalRecord.Valid (c : ℂ) (T : TerminalRecord) : Prop :=
  0 < T.period ∧ T.phase < T.period ∧
  (quad c)^[T.period] '' T.root = T.root ∧
  T.source = (quad c)^[T.phase] '' T.root ∧
  T.target = (quad c)^[(T.phase + T.clock) % T.period] '' T.root ∧
  (quad c)^[T.clock] '' T.source = T.target

/-- No finiteness restriction on the proof-use catalog: universal
binder families are retained as sets of actual requests. -/
structure NativeDemand (X : Type*) [TopologicalSpace X] where
  degreeSteps : Set ℕ
  sheetSteps : Set ℕ
  obstacles : Set (ℕ × Set ℂ)
  parent : Option (Set ℂ)
  terminalReturns : Set TerminalRecord
  accesses : Set (AccessRequest X)
  markedActions : Set (AccessRequest X × AccessRequest X)

/-- Actual metadata witness for a particular candidate arrow. -/
structure NativeMarkPacket (X : Type*) [TopologicalSpace X] where
  itinerary : ℕ → Set ℂ
  critical : ℕ → Set ℂ
  degreeWord : ℕ → Option ℕ
  sheet : ℕ → Set ℂ
  obstacleHit : ℕ → Set ℂ → Set ℂ
  parent : Option (Set ℂ)
  localization : Set ℂ
  terminalReturns : Set TerminalRecord
  accesses : Set (AccessRecord X)

/-- The geometric input is tied to the closed source and target
Jordan-piece homeomorphisms and to actual equal-depth words. -/
structure NativeStage (c : ℂ) (W : Type*) (X : Type*) [TopologicalSpace X] where
  geom : Stage c W
  sourceBase : Set ℂ
  sourceCylinder : Set ℂ
  sourceBase_compact : IsCompact sourceBase
  sourceCylinder_compact : IsCompact sourceCylinder
  sourceBase_regular : closure (interior sourceBase) = sourceBase
  sourceCylinder_regular : closure (interior sourceCylinder) = sourceCylinder
  sourceProjection : sourceCylinder ≃ₜ sourceBase
  sourceProjection_eq : ∀ z : sourceCylinder,
    (sourceProjection z : ℂ) = (quad c)^[geom.clock] z
  root_inside : geom.root ⊆ interior sourceBase
  section_inside : geom.sectionMap '' geom.root ⊆ interior sourceCylinder
  targetBase : Set ℂ
  targetInterior_eq : geom.target = interior targetBase
  targetBase_compact : IsCompact targetBase
  targetBase_regular : closure (interior targetBase) = targetBase
  declared_compact : ∀ w, IsCompact (geom.declared w)
  declared_regular : ∀ w, closure (interior (geom.declared w)) = geom.declared w
  closedProjection : (w : W) → geom.declared w ≃ₜ targetBase
  closedProjection_eq : ∀ (w : W) (z : geom.declared w),
    (closedProjection w z : ℂ) = (quad c)^[geom.clock] z
  sourceWord : List ℕ
  targetWord : W → List ℕ
  targetBaseName : List ℕ
  stepClock : ℕ
  clock_eq : geom.clock = stepClock * sourceWord.length
  equal_depth : ∀ w, (targetWord w).length = sourceWord.length
  demand : NativeDemand X

namespace NativeStage
variable {c : ℂ} {W X : Type*} [TopologicalSpace X]

def sourceImage (s : NativeStage c W X) : Set ℂ :=
  s.geom.sectionMap '' s.geom.root

def phaseDomain (s : NativeStage c W X) (k : ℕ) : Set ℂ :=
  (quad c)^[k] '' s.sourceImage

def phaseAnchor (s : NativeStage c W X) (k : ℕ) : ℂ :=
  (quad c)^[k] (s.geom.sectionMap s.geom.rootAnchor)

/-- The actual forward branch degree, not the global degree of the
polynomial. It is only requested for a proof-used proper step. -/
def StepDegree (s : NativeStage c W X) (k d : ℕ) : Prop :=
  (∃ hm : MapsTo (quad c) (s.phaseDomain k) (s.phaseDomain (k+1)),
    IsProperMap (MapsTo.restrict (quad c) (s.phaseDomain k) (s.phaseDomain (k+1)) hm)) ∧
  ∀ y ∈ s.phaseDomain (k+1),
    (∑ z ∈ localFiber c 1 (s.phaseDomain k) y, localMultiplicity c z 1) = d

/-- Exact source metadata, attached to the very same independently
declared word. Neither forced-component equality nor containment of
the whole reached image is a condition here. -/
def CompleteMarks (s : NativeStage c W X) (w : W) (M : NativeMarkPacket X) : Prop :=
  let D := s.demand
  (∀ k ≤ s.geom.time, M.itinerary k = (quad c)^[k] '' closure s.sourceImage) ∧
  (∀ k < s.geom.time, M.critical k =
    {z ∈ s.sourceImage | (quad c)^[k] z = 0}) ∧
  (∀ k, M.degreeWord k ≠ none ↔ k ∈ D.degreeSteps) ∧
  (∀ k ∈ D.degreeSteps, k < s.geom.time ∧ ∃ d,
    M.degreeWord k = some d ∧ s.StepDegree k d) ∧
  (∀ k ∈ D.sheetSteps, k ≤ s.geom.time ∧ M.sheet k =
    connectedComponentIn ((quad c)^[s.geom.time-k] ⁻¹' s.phaseDomain s.geom.time)
      (s.phaseAnchor k)) ∧
  (∀ p ∈ D.obstacles, p.1 ≤ s.geom.time ∧
    M.obstacleHit p.1 p.2 = s.phaseDomain p.1 ∩ p.2) ∧
  M.parent = D.parent ∧
  (∀ P, M.parent = some P → s.sourceCylinder ⊆ P) ∧
  M.localization = s.geom.localization ∧
  M.terminalReturns = D.terminalReturns ∧
  (∀ T ∈ M.terminalReturns, T.Valid c) ∧
  AccessRecord.request '' M.accesses = D.accesses ∧
  (∀ a ∈ M.accesses, a.Valid c ∧
    a.source.boundary.physical '' a.request.sourceCore ⊆ s.sourceCylinder ∧
    a.target.boundary.physical '' a.request.targetCore ⊆ s.geom.declared w) ∧
  (∀ p ∈ D.markedActions, ∃ g ∈ M.accesses, ∃ i ∈ M.accesses,
    g.request = p.1 ∧ i.request = p.2 ∧
    g.request.kind = .covering ∧ i.request.kind = .immersion ∧
    g.source = i.source ∧ g.target = i.target ∧
    i.pulledEndpoints ⊆ g.pulledEndpoints)

end NativeStage

/-- Actual embedding of a new protected surface into its old surface,
including the exact boundary preimage and cyclic order on the defined
protected domain. Physical projection is retained for relative covers. -/
structure BoundaryEmbedding (X : Type*) [TopologicalSpace X] where
  map : X → X
  endMap : Circle → Circle
  definedEnds : Set Circle

def BoundaryEmbedding.Valid {X : Type*} [TopologicalSpace X]
    (e : BoundaryEmbedding X) (new old : CircleMark X) : Prop :=
  MapsTo e.map new.boundary.surface old.boundary.surface ∧
  ContinuousOn e.map new.boundary.surface ∧
  InjOn e.map new.boundary.surface ∧
  (∃ hm : MapsTo e.map new.boundary.surface old.boundary.surface,
    Topology.IsEmbedding (MapsTo.restrict e.map new.boundary.surface old.boundary.surface hm)) ∧
  (∀ x ∈ new.boundary.surface, old.boundary.physical (e.map x) = new.boundary.physical x) ∧
  new.endpoints ⊆ e.definedEnds ∧
  InjOn e.endMap e.definedEnds ∧
  (∀ θ ∈ e.definedEnds, Tendsto e.map (approach new.boundary θ)
    (approach old.boundary (e.endMap θ))) ∧
  (∀ a ∈ e.definedEnds, ∀ b ∈ e.definedEnds, ∀ d ∈ e.definedEnds,
    cyclic new.boundary a b d ↔ cyclic old.boundary (e.endMap a) (e.endMap b) (e.endMap d)) ∧
  new.endpoints = e.definedEnds ∩ e.endMap ⁻¹' old.endpoints ∧
  (∀ θ, new.baseAccess = some θ → old.baseAccess = some (e.endMap θ))

/-- The two analytic squares and exact endpoint and based-loop
compatibility of the source enlargement criterion. -/
def AccessEnlargement {X : Type*} [TopologicalSpace X]
    (old new : AccessRecord X) : Prop :=
  ∃ a a' : BoundaryEmbedding X,
    a.Valid new.target old.target ∧
    a'.Valid new.source old.source ∧
    old.request.kind = new.request.kind ∧ old.request.clock = new.request.clock ∧
    (∀ x ∈ new.source.boundary.surface, a.map (new.map x) = old.map (a'.map x)) ∧
    (∀ θ ∈ new.request.definedEnds,
      θ ∈ a'.definedEnds ∧ new.endMap θ ∈ a.definedEnds ∧
      a'.endMap θ ∈ old.request.definedEnds ∧
      a.endMap (new.endMap θ) = old.endMap (a'.endMap θ)) ∧
    new.pulledEndpoints = a'.definedEnds ∩ a'.endMap ⁻¹' old.pulledEndpoints ∧
    a.map new.request.basepoint = old.request.basepoint ∧
    a'.map new.request.liftBasepoint = old.request.liftBasepoint ∧
    (new.request.kind = .covering → ∀ γ,
      BasedLoop new.target.boundary.surface new.request.basepoint γ →
      (ClosedLift new γ ↔ ClosedLift old (a.map ∘ γ)))

/-- Geometric comparison charts between the actual old and new
declarations. Literal inclusions are allowed; nonliteral comparisons
must carry the actual orbit and equal-clock diagrams. -/
structure EnlargementCharts where
  rootMap : ℂ → ℂ
  phaseMap : ℕ → ℂ → ℂ
  cylinderMap : ℂ → ℂ
  baseMap : ℂ → ℂ

def AnalyticEmbeddingOn (e : ℂ → ℂ) (A B : Set ℂ) : Prop :=
  MapsTo e A B ∧ ContinuousOn e A ∧ InjOn e A ∧ DifferentiableOn ℂ e (interior A)

def StageEnlargement {c : ℂ} {W V X : Type*} [TopologicalSpace X]
    (s : NativeStage c W X) (t : NativeStage c V X) (w : W) (v : V)
    (M N : NativeMarkPacket X) : Prop :=
  s.targetBaseName = t.targetBaseName ∧ s.targetWord w = t.targetWord v ∧
  s.geom.clock = t.geom.clock ∧ s.geom.time = t.geom.time ∧
  ∃ e : EnlargementCharts,
    AnalyticEmbeddingOn e.rootMap s.geom.root t.geom.root ∧
    (∀ k ≤ s.geom.time, AnalyticEmbeddingOn (e.phaseMap k)
      (s.phaseDomain k) (t.phaseDomain k)) ∧
    (∀ z ∈ s.geom.root,
      e.phaseMap 0 (s.geom.sectionMap z) = t.geom.sectionMap (e.rootMap z)) ∧
    (∀ k < s.geom.time, ∀ z ∈ s.phaseDomain k,
      e.phaseMap (k+1) (quad c z) = quad c (e.phaseMap k z)) ∧
    AnalyticEmbeddingOn e.cylinderMap (s.geom.openCylinder w) (t.geom.openCylinder v) ∧
    AnalyticEmbeddingOn e.baseMap s.geom.target t.geom.target ∧
    (∀ z ∈ s.geom.reached, e.phaseMap s.geom.time z = e.cylinderMap z) ∧
    (∀ z ∈ s.geom.openCylinder w,
      (quad c)^[t.geom.clock] (e.cylinderMap z) = e.baseMap ((quad c)^[s.geom.clock] z)) ∧
    MapsTo e.cylinderMap s.geom.localization t.geom.localization ∧
    s.demand.degreeSteps = t.demand.degreeSteps ∧
    s.demand.sheetSteps = t.demand.sheetSteps ∧
    (∀ k ∈ s.demand.degreeSteps, M.degreeWord k = N.degreeWord k) ∧
    (∀ k < s.geom.time, M.critical k =
      s.sourceImage ∩ e.phaseMap 0 ⁻¹' N.critical k) ∧
    (∀ k ∈ s.demand.sheetSteps, MapsTo (e.phaseMap k) (M.sheet k) (N.sheet k) ∧
      ∀ z ∈ s.phaseDomain k, z ∈ M.sheet k ↔
        e.phaseMap k z ∈ N.sheet k) ∧
    (∀ P, M.parent = some P → ∃ P',
      N.parent = some P' ∧ MapsTo (e.phaseMap 0) P P') ∧
    (M.parent = none ↔ N.parent = none) ∧
    M.terminalReturns = N.terminalReturns ∧
    (∃ matchObstacle : (ℕ × Set ℂ) → (ℕ × Set ℂ),
      BijOn matchObstacle s.demand.obstacles t.demand.obstacles ∧
      ∀ p ∈ s.demand.obstacles, (matchObstacle p).1 = p.1 ∧
        ∀ z ∈ s.phaseDomain p.1, z ∈ p.2 ↔ e.phaseMap p.1 z ∈ (matchObstacle p).2) ∧
    (∃ matchAccess : AccessRecord X → AccessRecord X,
      BijOn matchAccess M.accesses N.accesses ∧
      (∀ a ∈ M.accesses, AccessEnlargement a (matchAccess a)) ∧
      (∀ g ∈ M.accesses, ∀ i ∈ M.accesses,
        (g.request, i.request) ∈ s.demand.markedActions ↔
          ((matchAccess g).request, (matchAccess i).request) ∈ t.demand.markedActions))

/-- Source-authorized enlargement of a whole demanded-stage catalog.
The supplied ranking is the source's first-collision order. -/
structure EnlargementRequest (I : Type*) where
  oldStages : Set I
  newStages : Set I
  stageMap : I → I
  rank : I → ℕ

structure NativeBlock (c : ℂ) (I : Type*) (Words : I → Type*)
    (X : Type*) [TopologicalSpace X] where
  stage : (i : I) → NativeStage c (Words i) X
  enlargements : Set (EnlargementRequest I)
  collisionOrder : (i : I) → Words i → Words i → ℕ

variable {c : ℂ} {I : Type*} {Words : I → Type*} {X : Type*} [TopologicalSpace X]

/-- An actual collision of two independently declared closed cylinders.
No equality of labels or finite quotient can witness this relation. -/
def PhysicalCollision (B : NativeBlock c I Words X)
    (i : I) (u v : Words i) : Prop :=
  u ≠ v ∧ ((B.stage i).geom.declared u ∩ (B.stage i).geom.declared v).Nonempty

/-- The collision certificate is explicit, affects the selected word,
and is first in the supplied stage/word order among all actual
collisions in the authorized enlarged catalog. -/
def FirstCollision (B : NativeBlock c I Words X)
    (word : (i : I) → Words i) (E : EnlargementRequest I) (j : I) : Prop :=
  ∃ u v : Words j, (u = word j ∨ v = word j) ∧ PhysicalCollision B j u v ∧
    ∀ k ∈ E.newStages, ∀ a b : Words k, PhysicalCollision B k a b →
      E.rank j < E.rank k ∨
        (E.rank j = E.rank k ∧ B.collisionOrder j u v ≤ B.collisionOrder k a b)

def EnlargementStable (B : NativeBlock c I Words X) (word : (i : I) → Words i)
    (packets : I → NativeMarkPacket X) (E : EnlargementRequest I) : Prop :=
  (BijOn E.stageMap E.oldStages E.newStages ∧
    ∀ i ∈ E.oldStages, StageEnlargement (B.stage i) (B.stage (E.stageMap i))
      (word i) (word (E.stageMap i)) (packets i) (packets (E.stageMap i))) ∨
  (∃ j ∈ E.newStages, FirstCollision B word E j ∧
    BijOn E.stageMap {i ∈ E.oldStages | E.rank (E.stageMap i) < E.rank j}
      {k ∈ E.newStages | E.rank k < E.rank j} ∧
    ∀ i ∈ E.oldStages, E.rank (E.stageMap i) < E.rank j →
      StageEnlargement (B.stage i) (B.stage (E.stageMap i)) (word i) (word (E.stageMap i)) (packets i) (packets (E.stageMap i)))

def NativeMetadata (B : NativeBlock c I Words X) (word : (i : I) → Words i) : Prop :=
  ∃ packets : I → NativeMarkPacket X,
    (∀ i, (B.stage i).CompleteMarks (word i) (packets i)) ∧
    (∀ E ∈ B.enlargements, EnlargementStable B word packets E)

/-- The one residual: actual point membership and localization of the
independently declared word, and the concrete source metadata for that
same word. There is no free marking predicate and no reached-component
equality among the assumptions. -/
def NativeMarkedAnchorAuthorization (B : NativeBlock c I Words X) : Prop :=
  ∃ word, (∀ i, (B.stage i).geom.Anchored (word i)) ∧ NativeMetadata B word

/-- Literal component clause: the localized formulation, or the
globally identical component justified by Jordan-piece recognition.
For the global-only convention the localization is the whole plane. -/
def ReachedClause {W : Type*} (s : Stage c W) (w : W) : Prop :=
  (s.reached ⊆ s.forcedLocal ∧ s.forcedLocal = s.openCylinder w) ∨
  (s.reached ⊆ s.forcedGlobal ∧ s.forcedGlobal = s.openCylinder w ∧
    s.forcedLocal = s.forcedGlobal)

theorem stage_exhausted_iff_reached_clause {W : Type*} (s : Stage c W) (w : W) :
    s.Exhausted w ↔ ReachedClause s w := by
  constructor
  · rintro ⟨hr, hl, _⟩
    exact Or.inl ⟨by simpa only [hl] using hr, hl⟩
  · rintro (⟨hr, hl⟩ | ⟨hr, hg, hlg⟩)
    · have hsub : s.reached ⊆ s.openCylinder w := by simpa only [hl] using hr
      have ha : s.anchor ∈ s.openCylinder w := hsub (stage_anchor_mem s)
      exact ⟨hsub, hl, stage_declared_global s w s.anchor ha⟩
    · exact ⟨by simpa only [hg] using hr, hlg.trans hg, hg⟩

/-- The ledger clause at the typed source interface: every demanded
intermediate image, actual localized (or identical global) component
membership in the declared equal-depth family, complete source marks
and authorized enlargement. The extra local-order and exact nested
restriction consequences are proved separately below. -/
def VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION
    (B : NativeBlock c I Words X) : Prop :=
  ∃ word, (∀ i, ReachedClause (B.stage i).geom (word i)) ∧ NativeMetadata B word

/-- The concrete marked residual suffices at every demanded stage.
All the reached-component conclusions are supplied by the earlier
kernel-checked geometric theorems, not by a field of the mark record. -/
theorem native_marked_anchor_implies_ledger (B : NativeBlock c I Words X)
    (h : NativeMarkedAnchorAuthorization B) :
    VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION B := by
  obtain ⟨word, ha, hm⟩ := h
  exact ⟨word, fun i =>
    (stage_exhausted_iff_reached_clause (B.stage i).geom (word i)).mp
      ((stage_anchored_iff_exhausted (B.stage i).geom (word i)).mp (ha i)), hm⟩

theorem ledger_iff_native_marked_anchor (B : NativeBlock c I Words X) :
    VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION B ↔
      NativeMarkedAnchorAuthorization B := by
  constructor
  · rintro ⟨word, hr, hm⟩
    exact ⟨word, fun i =>
      (stage_anchored_iff_exhausted (B.stage i).geom (word i)).mpr
        ((stage_exhausted_iff_reached_clause (B.stage i).geom (word i)).mpr (hr i)), hm⟩
  · exact native_marked_anchor_implies_ledger B

/-- The strengthened geometric conclusion, including certified local
order and exact nested same-clock restriction, also holds for the
same concrete native records. -/
theorem native_marked_anchor_full_assembly (B : NativeBlock c I Words X)
    (h : NativeMarkedAnchorAuthorization B) :
    NativeReachedExhaustion (fun i => (B.stage i).geom) (NativeMetadata B) :=
  (LoopsVirtualReachedCylinderAssembly.native_reached_decomposition
    (fun i => (B.stage i).geom) (NativeMetadata B)).mp h

end LoopsNativeVirtualAuthorization
