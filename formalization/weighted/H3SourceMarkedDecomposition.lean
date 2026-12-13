import H3NormalizedReturnReconstruction

/-!
# Source-interface decomposition of marked analytic compactness

The full physical readout types and their topologies must be supplied by
the actual marked category in Definition 4.1 and UPTCR-5. The ledger does
not define these types or one common topology for the four regimes.
This module makes that source realization a named, explicit obligation.
It does not identify an arbitrary instance with the physical source.

The local analytic objects, by contrast, are actual restrictions of
quadratic iterates in their declared affine chart coordinates.
-/

namespace H3SourceMarkedDecomposition

open Set Filter Function
open scoped Topology
open H3NormalizedReturnAtlas H3NormalizedReturnReconstruction
open LoopsQuadraticTransversality LoopsQuadraticInverseHistoryCompactness

noncomputable section

/-- Ordered slots: analytic carriers, branch graphs, relative covers,
protected prime ends, response forms, Value features, exact side state.
The source must supply the actual types and their marked topologies. -/
abbrev FullMarkedRecord (Carrier Graph Cover End Response Value Side : Type*) :=
  Carrier × Graph × Cover × End × Response × Value × Side

abbrev AtlasData (Side : Type*) :=
  (ℂ × (ℕ → ℂ)) × ((ℕ → DiskFunction) × Side)

/-- Quantitative input bounds from the ledger. The source-side
predicate must include the other declared incidence and admissibility
constraints; it is not an analytic compactness conclusion. -/
structure Bounds where
  potential : ℝ
  incidence : ℝ
  congestion : ℝ
  topologyCharge : ℝ

/-- Source data fixed before the sequence is chosen. The two sides
of each compatibility equation are source-declared chart/mark relations,
not predicates selected to describe the closure of a sequence.
A physical instantiation must specify every equation and every readout. -/
structure Presentation (Checkpoint Carrier Graph Cover End Response Value Side EqTarget : Type*) where
  potential : Checkpoint → ℝ
  normalizedIncidence : Checkpoint → ℝ
  congestion : Checkpoint → ℝ
  topologyDensity : Checkpoint → ℝ
  sideOK : Checkpoint → Prop
  parameter : Checkpoint → ℂ
  anchor : Checkpoint → ℂ
  horizon : Checkpoint → ℕ
  selected : Checkpoint → ℕ → SelectedReturn
  degree : ℕ → ℕ
  side : Checkpoint → Side
  sideSet : Set Side
  readout : Checkpoint → FullMarkedRecord Carrier Graph Cover End Response Value Side
  admissible : FullMarkedRecord Carrier Graph Cover End Response Value Side → Prop
  nondegenerate : FullMarkedRecord Carrier Graph Cover End Response Value Side → Prop
  lhs : ℕ → AtlasData Side → EqTarget
  rhs : ℕ → AtlasData Side → EqTarget
  reconstruct : AtlasData Side → FullMarkedRecord Carrier Graph Cover End Response Value Side

variable {X C G R E Q V S Z : Type*}
variable [TopologicalSpace C] [TopologicalSpace G] [TopologicalSpace R]
variable [TopologicalSpace E] [TopologicalSpace Q] [TopologicalSpace V]
variable [TopologicalSpace S] [FirstCountableTopology S]
variable [TopologicalSpace Z] [T2Space Z]

abbrev Source := Presentation X C G R E Q V S Z

def Controlled (P : Presentation X C G R E Q V S Z) (B : Bounds) (x : X) : Prop :=
  P.potential x ≤ B.potential ∧
  P.normalizedIncidence x ≤ B.incidence ∧
  P.congestion x ≤ B.congestion ∧
  P.topologyDensity x ≤ B.topologyCharge ∧ P.sideOK x

def encode (P : Presentation X C G R E Q V S Z) (x : X)
    (f : ℕ → DiskFunction) : AtlasData S :=
  ((P.parameter x,extendHistory (P.parameter x) (P.anchor x) (P.horizon x)),(f,P.side x))

def compatible (P : Presentation X C G R E Q V S Z) : Set (AtlasData S) :=
  {a | ∀ k, P.lhs k a = P.rhs k a}

theorem compatible_closed (P : Presentation X C G R E Q V S Z)
    (h : ∀ k, Continuous (P.lhs k) ∧ Continuous (P.rhs k)) :
    IsClosed (compatible P) := by
  have he : compatible P = ⋂ k : ℕ, {a | P.lhs k a = P.rhs k a} := by
    ext a
    simp [compatible]
  rw [he]
  exact isClosed_iInter fun k => isClosed_eq (h k).1 (h k).2

/-- Actual open analytic graph, with the exact local degree encoded
by the power relation, and properness over compact target subsets. -/
def ProperChart (d : ℕ) (f : DiskFunction) : Prop :=
  IsOpen (powerSource d f) ∧ (0:ℂ) ∈ powerSource d f ∧
  AnalyticOnNhd ℂ (powerReturn d f) (powerSource d f) ∧
  MapsTo (powerReturn d f) (powerSource d f) openDisk ∧
  (∀ w ∈ openDisk, ∀ z : ℂ,
    (z ∈ powerSource d f ∧ powerReturn d f z = w) ↔ z^d = diskExtend f w) ∧
  ∀ B : Set ℂ, IsCompact B → B ⊆ openDisk →
    IsCompact (powerSource d f ∩ (powerReturn d f) ⁻¹' B)

/-- The full H3 statement at the declared source-type interface.
It explicitly requires the limit to be admissible and nondegenerate
in the full marked readout, not just the polynomial graph. -/
def H3_COERCIVITY (P : Presentation X C G R E Q V S Z) : Prop :=
  ∀ (B : Bounds) (seq : ℕ → X), (∀ j, Controlled P B (seq j)) →
    ∃ (lim : FullMarkedRecord C G R E Q V S) (φ : ℕ → ℕ),
      StrictMono φ ∧ P.admissible lim ∧ P.nondegenerate lim ∧
      Tendsto (fun j => P.readout (seq (φ j))) atTop (𝓝 lim)

/-- Numerical uniformity for all controlled actual selected returns,
with constants fixed by the bound and label, not by the sequence.
This statement contains no marked-limit or compactness predicate. -/
def H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY
    (P : Presentation X C G R E Q V S Z) : Prop :=
  ∀ B : Bounds, ∃ M m : ℕ → ℝ, (∀ k, 0 < m k ∧ 0 ≤ M k) ∧
    ∀ x, Controlled P B x → ∀ k, ∃ f : DiskFunction,
      (P.selected x k).realizes f ∧ f ∈ diskBounds (M k) (m k)

/-- The second, unproved physical step. It requires exact local atlas
representation of every finite checkpoint, source-prescribed compatibility
equations, continuous reconstruction of the full readout, and recognition
of that reconstruction from an already proper analytic chart family.
There is no subsequence or compactness assertion about the full record.

The future-observable side compactness input is explicit. The missing
physical part is to define this presentation and verify its equations
and reconstruction for the actual ql/psi-ql/sectorial/puzzle category. -/
def H3_MARKED_ATLAS_AND_OBSERVABLE_REALIZATION
    (P : Presentation X C G R E Q V S Z) : Prop :=
  IsCompact P.sideSet ∧
  (∀ k, P.degree k = 1 ∨ P.degree k = 2) ∧
  (∀ k, Continuous (P.lhs k) ∧ Continuous (P.rhs k)) ∧
  ContinuousOn P.reconstruct (compatible P) ∧
  (∀ B : Bounds, ∃ C₀ R₀ : ℝ, 0 ≤ R₀ ∧ R₀+C₀ ≤ R₀^2 ∧
    ∀ x, Controlled P B x →
      ‖P.parameter x‖ ≤ C₀ ∧
      ‖returnOrbit (P.parameter x) (P.anchor x) (P.horizon x)‖ ≤ R₀ ∧
      P.side x ∈ P.sideSet) ∧
  (∀ (B : Bounds) (x : X) (f : ℕ → DiskFunction), Controlled P B x →
    (∀ k, (P.selected x k).realizes (f k)) →
    (∀ k, (P.selected x k).c = P.parameter x ∧ (P.selected x k).degree = P.degree k) ∧
    encode P x f ∈ compatible P ∧
    P.reconstruct (encode P x f) = P.readout x) ∧
  (∀ (C₀ R₀ : ℝ) (a : AtlasData S), a.1 ∈ boundedHistories C₀ R₀ →
    a.2.2 ∈ P.sideSet → a ∈ compatible P →
    (∀ k, ProperChart (P.degree k) (a.2.1 k)) →
    P.admissible (P.reconstruct a) ∧ P.nondegenerate (P.reconstruct a))

/-- Conditional assembly at the full source interface. The analytic
limit is constructed by actual inverse history extraction, holomorphic
disk limits and proper power-return reconstruction; the second named
part handles the source identification and the remaining marked readouts. -/
theorem H3_COERCIVITY_of_uniform_and_realization
    (P : Presentation X C G R E Q V S Z)
    (hU : H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY P)
    (hA : H3_MARKED_ATLAS_AND_OBSERVABLE_REALIZATION P) :
    H3_COERCIVITY P := by
  rcases hA with ⟨hK,hd,hrel,hcont,hbounded,hfinite,hrecognize⟩
  intro B seq hs
  obtain ⟨C₀,R₀,hR₀,hRC,hb⟩ := hbounded B
  have hsmall : H3NormalizedReturnAtlas.H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY
      (fun j k => P.selected (seq j) k) := by
    obtain ⟨M,m,hm,h⟩ := hU B
    exact ⟨M,m,hm,fun j k => h (seq j) (hs j) k⟩
  obtain ⟨f,g,p,t,φ,hφ,hp,ht,hf,hlim,hg,_⟩ := joint_normalized_atlas_limit
    P.sideSet hK (fun j => P.side (seq j)) (fun j => (hb (seq j) (hs j)).2.2)
    (fun j => P.parameter (seq j)) (fun j => P.anchor (seq j))
    (fun j => P.horizon (seq j)) C₀ R₀ hR₀ hRC
    (fun j => (hb (seq j) (hs j)).1) (fun j => (hb (seq j) (hs j)).2.1)
    (fun j k => P.selected (seq j) k) hsmall
  let a : AtlasData S := (p,(g,t))
  let v : ℕ → AtlasData S := fun j => encode P (seq (φ j)) (f (φ j))
  have hv : Tendsto v atTop (𝓝 a) := hlim
  have hvC (j : ℕ) : v j ∈ compatible P :=
    (hfinite B (seq (φ j)) (f (φ j)) (hs (φ j)) (hf (φ j))).2.1
  have hac : a ∈ compatible P :=
    (compatible_closed P hrel).mem_of_tendsto hv (Eventually.of_forall hvC)
  have hchart (k : ℕ) : ProperChart (P.degree k) (g k) := by
    obtain ⟨ha,_,_,M,m,hm,_,hbm⟩ := hg k
    exact power_return_reconstruction _ (hd k) _ M m hm hbm ha
  have ha := hrecognize C₀ R₀ a hp ht hac hchart
  have hv' : Tendsto v atTop (𝓝[compatible P] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall hvC⟩
  have hread : Tendsto (fun j => P.reconstruct (v j)) atTop (𝓝 (P.reconstruct a)) :=
    (hcont a hac).tendsto.comp hv'
  have he (j : ℕ) : P.reconstruct (v j) = P.readout (seq (φ j)) :=
    (hfinite B (seq (φ j)) (f (φ j)) (hs (φ j)) (hf (φ j))).2.2
  exact ⟨P.reconstruct a,φ,hφ,ha.1,ha.2,by simpa only [he] using hread⟩

end
end H3SourceMarkedDecomposition
