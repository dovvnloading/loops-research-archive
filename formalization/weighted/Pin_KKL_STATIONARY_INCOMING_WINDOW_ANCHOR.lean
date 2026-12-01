import Pin_KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT
import StationaryRelativeCutpoint

open Set Function
namespace StationaryPin

abbrev UnitOpen := Set.Ioo (0 : ℝ) 1
abbrev UnitClosed := Set.Icc (0 : ℝ) 1
abbrev OpenPath (Z : Type*) := UnitOpen → Z
def startParam : UnitClosed := ⟨0, by norm_num⟩
def finishParam : UnitClosed := ⟨1, by norm_num⟩
noncomputable def midParam : UnitOpen := ⟨1/2, by norm_num⟩
def closedParam (t : UnitOpen) : UnitClosed :=
  ⟨t.val, le_of_lt t.property.1, le_of_lt t.property.2⟩

/-- Source line 406: proper ideal ends, not just compact-set escape.
The surface and its actual ideal compactification sit in a common
ambient space; their embeddings are part of the supplied data. -/
def ProperEnds {Z : Type*} [TopologicalSpace Z]
    (surface boundary : Set Z) (path : OpenPath Z) (e0 e1 : Z) : Prop :=
  Continuous path ∧ range path ⊆ surface ∧ e0 ∈ boundary ∧ e1 ∈ boundary ∧
    ∃ ext : UnitClosed → Z, Continuous ext ∧
      (∀ t : UnitOpen, ext (closedParam t) = path t) ∧
      ext startParam = e0 ∧ ext finishParam = e1

/-- A monotone occurrence homeomorphism onto its actual open window. -/
def Window (w : UnitOpen → UnitOpen) (a c : ℝ) (forward : Bool) : Prop :=
  0 ≤ a ∧ a < c ∧ c ≤ 1 ∧
  (∃ e : UnitOpen ≃ₜ Set.Ioo a c, ∀ t, (w t : ℝ) = (e t : ℝ)) ∧
  (if forward then StrictMono w else StrictAnti w)

/-- Full path tails in the physical ambient space; all parent footprints
are read with the existing endpointFootprint/ProperParentSelection. -/
def deepTails {Z : Type*} (path : OpenPath Z) (m : ℕ) : Set Z :=
  path '' {t | 1 - 1 / ((m : ℝ) + 1) < (t : ℝ)}

/-- Primitive proof-used surface and marking data. No existence of a
successful germ, host, tower, separator, retained portion or access is
assumed. Relations for native ideal marking, pass-through, contact,
subordination and provenance denote the source objects, not an open
row. The archive does not yet implement their native KKL semantics;
these fields are an explicitly conditional source-data interface. -/
structure OccurrenceData {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    (S : Setting X V) (Z : Type*) [MetricSpace Z] where
  embed : X → Z
  embedContinuous : Continuous embed
  embedInjective : Injective embed
  base : Set Z
  step : Set Z
  pulled : ℕ → Set Z
  baseBoundary : Set Z
  stepBoundary : Set Z
  pulledBoundary : ℕ → Set Z
  BL0 : Set Z
  iota : Z → Z
  f : Z → Z
  I : ℕ → Z → Z
  P : ℕ → Z → Z
  mixed : ℕ → ℕ → Z → Z
  coord : ℕ → ℕ → Z → Z
  IMaps : ∀ h ≤ S.b+2, MapsTo (I h) (pulled h) base
  PMaps : ∀ h ≤ S.b+2, MapsTo (P h) (pulled h) base
  mixedRoot : ∀ h ≤ S.b+2, mixed h 0 = I h
  mixedDeep : ∀ h ≤ S.b+2, mixed h h = P h
  coordMaps : ∀ h ≤ S.b+2, ∀ r, 0 < r → r ≤ h →
    MapsTo (coord h r) (pulled h) step
  coordLink : ∀ h ≤ S.b+2, ∀ r, 0 < r → r < h →
    ∀ z ∈ pulled h, f (coord h r z) = iota (coord h (r+1) z)
  Icoord : ∀ h, 0 < h → h ≤ S.b+2 →
    ∀ z ∈ pulled h, I h z = iota (coord h 1 z)
  Pcoord : ∀ h, 0 < h → h ≤ S.b+2 →
    ∀ z ∈ pulled h, P h z = f (coord h h z)
  A : ℕ → Set (OpenPath Z)
  output : ℕ → Set (OpenPath Z)
  Wave : ℕ → Set (OpenPath Z) → Prop
  sourceWave : ∀ h ≤ S.b+2, Wave 0 (A h)
  outputWave : ∀ h ≤ S.b+2, Wave h (output h)
  blEnd : OpenPath Z → Z
  otherEnd : OpenPath Z → Z
  leafProper : ∀ h ≤ S.b+2, ∀ path ∈ A h,
    ProperEnds base baseBoundary path (blEnd path) (otherEnd path)
  leafBL0 : ∀ h ≤ S.b+2, ∀ path ∈ A h, blEnd path ∈ BL0
  leafOther : ∀ h ≤ S.b+2, ∀ path ∈ A h, otherEnd path ∉ BL0
  passThrough : ℕ → OpenPath Z → Prop
  contactAt : ℕ → OpenPath Z → ℝ → Z → Prop
  markedLift : ℕ → Z → Z → Prop
  canonicalHost : ℕ → OpenPath Z → ℝ → Z → Set Z → Prop
  fineIntervals : Set (Set Z)
  coarseIntervals : Set (Set Z)
  fineMarked : OpenPath Z → Prop
  subordinate : OpenPath Z → Set Z → Prop
  parentOf : ℕ → Set Z → Set Z → Prop
  sheetOf : ℕ → Set Z → Set Z → Prop
  attachmentOf : ℕ → Set Z → Set Z → Prop

/-- The entire connected inverse-trace host, with a component-maximal
embedded representative and its incoming canonical window. -/
def IncomingHost {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V}
    (D : OccurrenceData S Z) (h : ℕ) (alpha : OpenPath Z)
    (u : ℝ) (deep : Z) (C : Set Z) : Prop :=
  ∃ (gamma : OpenPath Z) (root : Z) (parent : Set Z)
    (w : UnitOpen → UnitOpen),
    0 < u ∧ u < 1 ∧ D.contactAt h alpha u deep ∧
    C = connectedComponentIn (D.pulled h ∩ (D.I h) ⁻¹' range alpha) (gamma midParam) ∧
    range gamma = C ∧
    (∃ e : UnitOpen ≃ₜ C, ∀ t, gamma t = (e t : Z)) ∧
    ProperEnds (D.pulled h) (D.pulledBoundary h) gamma root deep ∧
    Window w 0 u true ∧ (∀ t, D.I h (gamma t) = alpha (w t)) ∧
    (∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ u ∧
      alpha '' {t | u-epsilon < (t : ℝ) ∧ (t : ℝ) < u} ⊆ D.I h '' C) ∧
    D.markedLift h root (D.blEnd alpha) ∧ D.parentOf h C parent ∧
    LoopsStationaryProperParentSelection.ProperParentSelection S.physical.F
      D.embed (D.mixed h) (deepTails gamma) S.physical.L h

/-- All possible raw hosts at the specified incoming target germ.
This is an actual component, not a coarse-locus identifier. -/
def IncomingCandidate {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] {S : Setting X V}
    (D : OccurrenceData S Z) (h : ℕ) (alpha : OpenPath Z)
    (u : ℝ) (C : Set Z) : Prop :=
  (∃ z ∈ C, C = connectedComponentIn
    (D.pulled h ∩ (D.I h) ⁻¹' range alpha) z) ∧
  ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ u ∧
    alpha '' {t | u-epsilon < (t : ℝ) ∧ (t : ℝ) < u} ⊆ D.I h '' C

end StationaryPin

open StationaryPin
/-- Statement-level pin over the supplied source-data interface. -/
def KKL_STATIONARY_INCOMING_WINDOW_ANCHOR.Statement {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] : Prop :=
  ∀ (S : Setting X V) (D : OccurrenceData S Z),
    ∀ n, (n = S.b ∨ n = S.b+1) →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∃ (u : ℝ) (deep : Z) (C : Set Z),
      IncomingHost D (n+1) alpha u deep C ∧
      (D.canonicalHost (n+1) alpha u deep C ∨
        ∀ C' : Set Z, IncomingCandidate D (n+1) alpha u C' →
          IncomingHost D (n+1) alpha u deep C')

theorem KKL_STATIONARY_INCOMING_WINDOW_ANCHOR.statement_def {X V Z : Type*} [TopologicalSpace X] [TopologicalSpace V] [MetricSpace Z] :
    KKL_STATIONARY_INCOMING_WINDOW_ANCHOR.Statement (X := X) (V := V) (Z := Z) ↔
  (∀ (S : Setting X V) (D : OccurrenceData S Z),
    ∀ n, (n = S.b ∨ n = S.b+1) →
    ∀ alpha ∈ D.A (n+1), ¬ D.passThrough n alpha →
    ∃ (u : ℝ) (deep : Z) (C : Set Z),
      IncomingHost D (n+1) alpha u deep C ∧
      (D.canonicalHost (n+1) alpha u deep C ∨
        ∀ C' : Set Z, IncomingCandidate D (n+1) alpha u C' →
          IncomingHost D (n+1) alpha u deep C')) := Iff.rfl
