import KKLSourceOccurrenceCover

/-! A direct partition of the locked occurrence manifest by numbered source
sections. The two recursive input files belong to Sections 2.7 and 5.
No display-row assignment is used. -/
namespace KKLSectionBoundaryMap
open KKLSourceOccurrenceCover (Site Occurrence occurrences)

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

inductive Section where
  | value | optimism | dichotomy | tame | wave
  | markings | translation | cloning | wanderers
  deriving DecidableEq, Repr

structure Span where
  owner : Section
  file : Nat
  first : Nat
  last : Nat
  deriving DecidableEq

def sourceSections : List Section :=
  [.value, .optimism, .dichotomy, .tame, .wave,
   .markings, .translation, .cloning, .wanderers]

def spans : List Span := [
  ⟨.value, 2, 1, 125⟩,
  ⟨.optimism, 0, 688, 749⟩,
  ⟨.dichotomy, 0, 750, 912⟩,
  ⟨.tame, 0, 913, 1141⟩,
  ⟨.tame, 1, 1, 606⟩,
  ⟨.wave, 0, 1142, 1797⟩,
  ⟨.markings, 0, 1839, 2181⟩,
  ⟨.translation, 0, 2182, 2235⟩,
  ⟨.cloning, 0, 2236, 2341⟩,
  ⟨.wanderers, 0, 2342, 2410⟩
]

def owners (s : Site) : List Section :=
  (spans.filter fun b => b.file == s.file &&
    decide (b.first ≤ s.lo) && decide (s.hi ≤ b.last)).map (·.owner)

def sectionOccurrences (s : Section) : List Occurrence :=
  occurrences.filter fun o => (owners o.site).contains s

theorem partition_exact :
    occurrences.length = 396 ∧
    occurrences.all (fun o => (owners o.site).length == 1) = true ∧
    (sourceSections.map fun s => (sectionOccurrences s).length) =
      [18, 24, 28, 131, 152, 23, 6, 6, 8] := by
  decide +kernel

theorem wanderers_strict_subcase :
    (sectionOccurrences .wanderers).length = 8 ∧
    0 < (sectionOccurrences .wanderers).length ∧
    (sectionOccurrences .wanderers).length < occurrences.length := by
  decide +kernel


/-! Finite source-demand syntax. Carrier tags distinguish complements, the
base-cut source, and the Galois refinement. A hypothesis record is a
request for a proposition, not a proof of that proposition. -/
inductive Carrier where
  | x | y | z | xc | yc | zc | cut | cut1 | cut2 | cutTrim
  deriving DecidableEq, BEq

inductive Ty where
  | surface (c : Carrier)
  | map (a b : Carrier)
  | point (c : Carrier)
  | pointSet (c : Carrier)
  | restrictedMap (a b : Carrier)
  | deckGroup (a b : Carrier)
  | routeRelation (c : Carrier)
  | compact (c : Carrier)
  | compactFamily (c : Carrier)
  | path (c : Carrier)
  | route (c : Carrier)
  | pathClass (c : Carrier)
  | foliation (c : Carrier)
  | harmonicRectangle (c : Carrier)
  | rectangle (c : Carrier)
  | rectangleFamily (c : Carrier)
  | metric (c : Carrier)
  | measure (c : Carrier)
  | wad (c : Carrier)
  | parameterizedLift (source target : Carrier)
  | geometricRestriction (source target : Carrier)
  | nat | integer | scalar | errorFunction
  deriving DecidableEq, BEq

structure Binder where
  key : String
  ty : Ty
  scope : String
  expression : String
  deriving DecidableEq

structure Formal where
  name : String
  ty : Ty
  deriving DecidableEq

structure Hypothesis where
  formula : String
  operands : List Nat
  disposition : String
  deriving DecidableEq

structure Signature where
  key : String
  node : String
  formals : List Formal
  hypotheses : List Hypothesis
  conclusion : String
  deriving DecidableEq

structure Call where
  key : String
  origin : String
  signature : String
  actuals : List String
  hypothesisActuals : List (List String)
  deriving DecidableEq

structure AtomicRow where
  id : String
  file : Nat
  line : Nat
  endLine : Nat
  column : Nat
  nodes : List String
  calls : List String
  deriving DecidableEq

structure ProseRow where
  origin : String
  span : String
  description : String
  calls : List String
  deriving DecidableEq

structure ConstructorSig where
  key : String
  args : List Ty
  resultTy : Ty
  deriving DecidableEq

structure Derivation where
  key : String
  constructorKey : String
  role : String
  inputs : List String
  deriving DecidableEq

inductive DemandKind where
  | bibliographic | definition | construction | theoremCall | statement | analyticDemand
  deriving DecidableEq

structure DefinitionNode where
  id : String
  kind : String
  label : String
  file : Nat
  line : Nat
  deriving DecidableEq

structure DefinitionAnchor where
  node : String
  locator : String
  deriving DecidableEq

structure DemandCallee where
  key : String
  kind : DemandKind
  anchors : List DefinitionAnchor
  deriving DecidableEq

structure SymbolSite where
  id : String
  span : String
  printed : String
  expected : Ty
  deriving DecidableEq

structure SymbolBinding where
  id : String
  actual : String
  deriving DecidableEq

structure Package where
  binders : List Binder
  signatures : List Signature
  calls : List Call
  atoms : List AtomicRow
  prose : List ProseRow
  constructors : List ConstructorSig
  derivations : List Derivation
  definitions : List DefinitionNode
  callees : List DemandCallee
  symbols : List SymbolSite
  symbolBindings : List SymbolBinding

def unique (xs : List String) : Bool :=
  xs.eraseDups.length == xs.length

def binderType (p : Package) (key : String) : Option Ty :=
  (p.binders.find? (fun b => b.key == key)).map (·.ty)

def signatureFor (p : Package) (key : String) : Option Signature :=
  p.signatures.find? (fun s => s.key == key)

def callFor (p : Package) (key : String) : Option Call :=
  p.calls.find? (fun c => c.key == key)

def validSignature (s : Signature) : Bool :=
  unique (s.formals.map (·.name)) &&
  s.hypotheses.all (fun h => h.operands.all (fun i => decide (i < s.formals.length)))

def validCall (p : Package) (c : Call) : Bool :=
  match signatureFor p c.signature with
  | none => false
  | some s =>
    validSignature s &&
    (c.actuals.map (binderType p) == s.formals.map (fun f => some f.ty)) &&
    (c.hypothesisActuals.map (fun xs => xs.map some) ==
      s.hypotheses.map (fun h => h.operands.map (fun i => c.actuals[i]?)))

def callAt (p : Package) (origin key : String) : Bool :=
  match callFor p key with
  | none => false
  | some c => c.origin == origin && validCall p c

def resolvedNode (p : Package) (key : String) : Option String :=
  (callFor p key).bind (fun c => (signatureFor p c.signature).map (·.node))

def atomMatches (p : Package) (o : Occurrence) (a : AtomicRow) : Bool :=
  a.id == o.id && a.file == o.site.file && a.line == o.site.lo &&
  a.endLine == o.site.hi && a.nodes == o.nodes &&
  !a.calls.isEmpty && unique a.calls &&
  a.calls.all (fun k => callAt p a.id k) &&
  a.calls.all (fun k => a.nodes.any (fun n => resolvedNode p k == some n)) &&
  a.nodes.all (fun n => a.calls.any (fun k => resolvedNode p k == some n))

def validAtomic (p : Package) (o : Occurrence) : Bool :=
  match p.atoms.filter (fun a => a.id == o.id) with
  | [a] => atomMatches p o a
  | _ => false

def validProse (p : Package) (a : ProseRow) : Bool :=
  !a.calls.isEmpty && unique a.calls &&
  a.calls.all (fun k => callAt p a.origin k && resolvedNode p k == some "")

def validDerivation (p : Package) (d : Derivation) : Bool :=
  match p.constructors.find? (fun c => c.key == d.constructorKey) with
  | none => false
  | some c =>
    binderType p d.key == some c.resultTy &&
      d.inputs.map (binderType p) == c.args.map some &&
      ["declared", "universal", "choice", "definition", "repair"].contains d.role

def orderedDeps : List Derivation → List String → Bool
  | [], _ => true
  | d :: ds, done =>
    d.inputs.all done.contains && orderedDeps ds (d.key :: done)

def validDerivationGraph (p : Package) : Bool :=
  unique (p.constructors.map (·.key)) &&
    unique (p.derivations.map (·.key)) &&
    p.binders.length == p.derivations.length &&
    p.binders.all (fun b => p.derivations.any (fun d => d.key == b.key)) &&
    p.derivations.all (validDerivation p) && orderedDeps p.derivations []

def validCallee (p : Package) (c : DemandCallee) : Bool :=
  match signatureFor p c.key with
  | none => false
  | some s =>
    !c.anchors.isEmpty &&
    c.anchors.all (fun a => !a.locator.isEmpty &&
      (a.node == "" || p.definitions.any (fun d => d.id == a.node))) &&
    (s.node == "" || c.anchors.any (fun a => a.node == s.node))

def validCalleeTable (p : Package) : Bool :=
  unique (p.definitions.map (·.id)) &&
    unique (p.callees.map (·.key)) &&
    p.signatures.length == p.callees.length &&
    p.signatures.all (fun s => p.callees.any (fun c => c.key == s.key)) &&
    p.callees.all (validCallee p)

def validSymbolTable (p : Package) : Bool :=
  unique (p.symbols.map (·.id)) &&
    unique (p.symbolBindings.map (·.id)) &&
    (p.symbols.map (·.id) == p.symbolBindings.map (·.id)) &&
    p.symbols.all (fun s =>
      match p.symbolBindings.find? (fun b => b.id == s.id) with
      | none => false
      | some b => binderType p b.actual == some s.expected)

def validPackage (p : Package) : Bool :=
  validDerivationGraph p && validCalleeTable p && validSymbolTable p &&
  unique (p.binders.map (·.key)) && unique (p.signatures.map (·.key)) &&
  unique (p.calls.map (·.key)) && unique (p.atoms.map (·.id)) &&
  unique (p.prose.map (·.origin)) &&
  p.signatures.all validSignature && p.calls.all (validCall p) &&
  p.prose.all (validProse p) &&
  ((p.atoms.flatMap (·.calls) ++ p.prose.flatMap (·.calls)).length == p.calls.length) &&
  (p.atoms.flatMap (·.calls) ++ p.prose.flatMap (·.calls)).all
    (fun k => (p.calls.map (·.key)).contains k) &&
  unique (p.atoms.flatMap (·.calls) ++ p.prose.flatMap (·.calls))

-- BEGIN WANDERERS SOURCE TABLE
def wandererBinders : List Binder := [
  ⟨"X", (.surface .x), "D.1", "source Riemann surface"⟩,
  ⟨"Y", (.surface .y), "D.1", "target Riemann surface"⟩,
  ⟨"g", (.map .x .y), "D.1", "proper holomorphic g:X→Y"⟩,
  ⟨"D", .nat, "D.1", "degree(g)"⟩,
  ⟨"B", (.compactFamily .y), "D.1", "finite disjoint connected compact subsets of Y"⟩,
  ⟨"A", (.compactFamily .x), "D.1", "components(g⁻¹(union B))"⟩,
  ⟨"Ah", (.compactFamily .x), "D.1", "selected subfamily of A"⟩,
  ⟨"d", .nat, "D.1", "fiber bound for g on union Ah"⟩,
  ⟨"n", .nat, "D.1", "positive route-height lower bound after removing initial component"⟩,
  ⟨"F", (.foliation .x), "D.1", "original oriented partial foliation"⟩,
  ⟨"leaf", (.path .x), "D.1 ∀ leaf", "arbitrary oriented leaf of F"⟩,
  ⟨"start", (.compact .x), "D.1 ∀ leaf", "the selected initial component containing the initial end of leaf"⟩,
  ⟨"finish", (.compact .x), "D.1 ∀ leaf", "terminal component containing the terminal end of leaf"⟩,
  ⟨"Xc", (.surface .xc), "D.1", "X minus union A, with relevant ideal ends"⟩,
  ⟨"Yc", (.surface .yc), "D.1", "Y minus union B, with relevant ideal ends"⟩,
  ⟨"g0", (.map .xc .yc), "D.1", "restriction g|Xc:Xc→Yc"⟩,
  ⟨"Wcan", (.wad .yc), "D.1", "canonical horizontal plus vertical WAD on Yc"⟩,
  ⟨"chiY", .integer, "D.1", "Euler characteristic of Y (finite topology needed for finite constant)"⟩,
  ⟨"numB", .nat, "D.1", "cardinality of B"⟩,
  ⟨"constD", .scalar, "D.2", "C(|χ(Y)|,|B|,D), nonnegative additive error"⟩,
  ⟨"widthF", .scalar, "D.2", "norm of width of F"⟩,
  ⟨"boundD", .scalar, "D.2", "2*d/n * norm(Wcan) + constD"⟩,
  ⟨"S", (.surface .cut), "D.3 relative to initial component", "cut surface X with initial compact component removed and represented as base boundary/ideal boundary"⟩,
  ⟨"R", (.compactFamily .cut), "D.3 relative to initial component", "remaining members of A in S; regular compactification or generalization of KL09 is a demand"⟩,
  ⟨"C", (.path .x), "D.3 universal triple", "arbitrary good path C relative to A"⟩,
  ⟨"C1", (.path .x), "D.3 universal triple", "first good path relative to A"⟩,
  ⟨"C2", (.path .x), "D.3 universal triple", "second good path relative to A"⟩,
  ⟨"Ccut", (.path .cut), "D.3 universal triple", "C in base-cut surface S"⟩,
  ⟨"C1cut", (.path .cut1), "D.3 universal triple", "C1 in S1"⟩,
  ⟨"C2cut", (.path .cut2), "D.3 universal triple", "C2 in S2"⟩,
  ⟨"rtC", (.route .x), "D.3", "KL route of C with its initial boundary component retained"⟩,
  ⟨"rtC1", (.route .x), "D.3", "KL route of C1 with its initial boundary component retained"⟩,
  ⟨"rtC2", (.route .x), "D.3", "KL route of C2 with its initial boundary component retained"⟩,
  ⟨"k", .nat, "D.1 Galois proof ∀ rectangle index", "index k of a little rectangle at an attained route"⟩,
  ⟨"prefix", (.path .cut), "KL09 §2.3 / D.3", "initial segment of Ccut up to first entry into kth distinct visited compactum"⟩,
  ⟨"later", (.compactFamily .cut), "KL09 §2.3 / D.3", "Λ_k: kth and still-unvisited compacts"⟩,
  ⟨"earlier", (.compactFamily .cut), "KL09 §2.3 / D.3", "Ω_k: compacts visited before k"⟩,
  ⟨"parallelClass", (.pathClass .cut), "KL09 §2.2–2.3 / D.3", "proper homotopy class of prefix in S minus Λ_k with initial/terminal segment classes and compatible endpoint motions relative to Ω_k"⟩,
  ⟨"delta", (.path .xc), "D.3", "terminal segment δ_k(C) of the kth first-hit prefix, from last previous-compaction exit (or initial base) to first kth entry"⟩,
  ⟨"Q12", (.rectangle .xc), "D.3", "little rectangle Q_k(C1,C2) with common compatible base and roof"⟩,
  ⟨"Ft", (.foliation .x), "D.1 Galois proof", "F after cutting each terminal portion to first entry into nth distinct post-start component"⟩,
  ⟨"trimLeaf", (.path .x), "D.1 Galois proof", "trimmed arbitrary leaf of F"⟩,
  ⟨"trimWidth", .scalar, "D.1 Galois proof", "width norm of Ft"⟩,
  ⟨"p", (.route .x), "D.1 Galois proof ∀ p", "one attained oriented length-n route"⟩,
  ⟨"q", (.route .x), "D.1 Galois proof ∀ p,q", "another attained oriented length-n route"⟩,
  ⟨"Fp", (.foliation .x), "D.1 Galois proof ∀ p", "route fiber {γ in Ft: rt γ=p}"⟩,
  ⟨"Fq", (.foliation .x), "D.1 Galois proof ∀ q", "route fiber {γ in Ft: rt γ=q}"⟩,
  ⟨"muP", (.measure .x), "D.1 Galois proof", "transverse measure given by extremal width on route fiber"⟩,
  ⟨"leftP", (.foliation .x), "D.1 Galois proof", "left width-4 side buffer of Fp"⟩,
  ⟨"rightP", (.foliation .x), "D.1 Galois proof", "right width-4 side buffer of Fp"⟩,
  ⟨"leftQ", (.foliation .x), "D.1 Galois proof", "left width-4 side buffer of Fq"⟩,
  ⟨"rightQ", (.foliation .x), "D.1 Galois proof", "right width-4 side buffer of Fq"⟩,
  ⟨"FtP", (.foliation .x), "D.1 Galois proof", "route fiber Fp with side buffers removed; empty if insufficient width"⟩,
  ⟨"Qp", (.rectangle .xc), "D.1 Galois proof", "Q_k(Fp) before buffer removal"⟩,
  ⟨"Qq", (.rectangle .xc), "D.1 Galois proof", "Q_k(Fq) before buffer removal"⟩,
  ⟨"QtP", (.rectangle .xc), "D.1 Galois proof", "little rectangle of truncated fiber FtP, at index k"⟩,
  ⟨"QtQ", (.rectangle .xc), "D.1 Galois proof", "corresponding truncated rectangle for q"⟩,
  ⟨"sigma", (.map .x .x), "D.1 Galois proof ∃ σ", "deck transformation of g"⟩,
  ⟨"sigma0", (.map .xc .xc), "D.1 Galois proof", "restriction of σ to Xc"⟩,
  ⟨"sigmaP", (.route .x), "D.1 Galois proof", "route obtained by deck action σ on p"⟩,
  ⟨"sigmaFp", (.foliation .x), "D.1 Galois proof", "image σ(Fp)"⟩,
  ⟨"sigmaLeft", (.foliation .x), "D.1 Galois proof", "image σ(leftP)"⟩,
  ⟨"sigmaRight", (.foliation .x), "D.1 Galois proof", "image σ(rightP)"⟩,
  ⟨"sigmaQp", (.rectangle .xc), "D.1 Galois proof", "image σ0(Qp)"⟩,
  ⟨"classSigma", (.pathClass .xc), "D.1 Galois proof", "oriented proper homotopy class represented by σ0(Qp)"⟩,
  ⟨"classQ", (.pathClass .xc), "D.1 Galois proof", "oriented proper homotopy class represented by Qq"⟩,
  ⟨"l1", (.path .x), "D.1 four-buffer choice", "chosen leaf of σ(leftP)"⟩,
  ⟨"l2", (.path .x), "D.1 four-buffer choice", "chosen leaf of σ(rightP)"⟩,
  ⟨"l3", (.path .x), "D.1 four-buffer choice", "chosen leaf of leftQ"⟩,
  ⟨"l4", (.path .x), "D.1 four-buffer choice", "chosen leaf of rightQ"⟩,
  ⟨"callC", (.path .x), "D.1 four-buffer choice", "one selected leaf of one pair, with required terminal segment in the other pair's Q_k"⟩,
  ⟨"callC1", (.path .x), "D.1 four-buffer choice", "first leaf of other pair"⟩,
  ⟨"callC2", (.path .x), "D.1 four-buffer choice", "second leaf of other pair"⟩,
  ⟨"callRt", (.route .x), "D.1 work-backwards application", "route(callC)"⟩,
  ⟨"callRt1", (.route .x), "D.1 work-backwards application", "route(callC1)"⟩,
  ⟨"callRt2", (.route .x), "D.1 work-backwards application", "route(callC2)"⟩,
  ⟨"callDelta", (.path .xc), "D.1 work-backwards application", "δ_k(callC)"⟩,
  ⟨"callRect", (.rectangle .xc), "D.1 work-backwards application", "Q_k(callC1,callC2)"⟩,
  ⟨"canonicalRect", (.rectangle .yc), "D.1 Galois proof", "target canonical rectangle in Yc corresponding to QtP"⟩,
  ⟨"rhoY", (.metric .yc), "D.1 Galois proof", "canonical metric on Yc"⟩,
  ⟨"rhoX", (.metric .xc), "D.1 Galois proof", "restriction of rhoAll to the retained rectangle support"⟩,
  ⟨"rhoLength", .scalar, "D.1 Galois proof", "sum of rhoX lengths of retained leaf's little-rectangle segments"⟩,
  ⟨"rectUnion", (.rectangleFamily .xc), "D.1 Galois proof", "union family of all retained Q̃_k(Fp), over p and k"⟩,
  ⟨"mult", .nat, "D.1 Galois proof", "pointwise selected-sheet multiplicity of g0 over targetPoint on rectSupport"⟩,
  ⟨"areaX", .scalar, "D.1 Galois proof", "area of pullback metric on rectangle union"⟩,
  ⟨"numRoutes", .nat, "D.1 Galois proof", "number of nonempty original route fibers"⟩,
  ⟨"loss", .scalar, "D.1 Galois proof", "total width discarded by two side buffers per route"⟩,
  ⟨"Z", (.surface .z), "D.1 non-Galois proof", "Galois refinement X-breve"⟩,
  ⟨"h", (.map .z .x), "D.1 non-Galois proof", "branched refinement cover h:Z→X"⟩,
  ⟨"gz", (.map .z .y), "D.1 non-Galois proof", "g∘h:Z→Y"⟩,
  ⟨"Dz", .nat, "D.1 non-Galois proof", "degree(gz), ≤D!"⟩,
  ⟨"m", .nat, "D.1 non-Galois proof", "degree(h)>0"⟩,
  ⟨"factD", .nat, "D.1 non-Galois proof", "D factorial"⟩,
  ⟨"Az", (.compactFamily .z), "D.1 non-Galois proof", "components of inverse image of union A under h"⟩,
  ⟨"Ahz", (.compactFamily .z), "D.1 non-Galois proof", "components of inverse image of union Ah under h"⟩,
  ⟨"Fz", (.foliation .z), "D.1 non-Galois proof", "candidate parameterized leaf lift of FhatPrinted; its identification with lift of F requires notation repair"⟩,
  ⟨"lift", (.parameterizedLift .z .x), "D.1 non-Galois proof ∀ γ in F", "for every liftLeaf, fiber product {(t,z):h(z)=liftLeaf(t)}; parameterized leaf lifts"⟩,
  ⟨"restriction", (.geometricRestriction .z .x), "D.1 non-Galois proof ∀ γ in F", "for every liftLeaf, all proper oriented paths in Z with traces contained in h⁻¹(trace liftLeaf), not identified with parameterized fiber product"⟩,
  ⟨"dz", .nat, "D.1 non-Galois proof", "d*degree(h)"⟩,
  ⟨"widthFz", .scalar, "D.1 non-Galois proof", "norm of width of Fz"⟩,
  ⟨"constZ", .scalar, "D.1 non-Galois proof", "Galois topology budget at upper degree bound D!, after monotone enlargement"⟩,
  ⟨"boundZ", .scalar, "D.1 non-Galois proof", "2*dz/n * norm(Wcan) + constZ"⟩,
  ⟨"S1", (.surface .cut1), "D.3 C1", "base-cut surface for C1's initial component"⟩,
  ⟨"S2", (.surface .cut2), "D.3 C2", "base-cut surface for C2's initial component"⟩,
  ⟨"R1", (.compactFamily .cut1), "D.3 C1", "remaining archipelago in S1"⟩,
  ⟨"R2", (.compactFamily .cut2), "D.3 C2", "remaining archipelago in S2"⟩,
  ⟨"trimS", (.surface .cutTrim), "D.1 Galois proof ∀ leaf", "base-cut surface for trimmed leaf's initial component"⟩,
  ⟨"trimR", (.compactFamily .cutTrim), "D.1 Galois proof ∀ leaf", "remaining archipelago in trimS"⟩,
  ⟨"trimCut", (.path .cutTrim), "D.1 Galois proof ∀ leaf", "trimLeaf in trimS"⟩,
  ⟨"Fret", (.foliation .x), "D.1 Galois proof", "union of retained route fibers after buffer removal"⟩,
  ⟨"widthRet", .scalar, "D.1 Galois proof", "width norm of Fret"⟩,
  ⟨"unionB", (.pointSet .y), "D.1", "union of the target compact family B"⟩,
  ⟨"criticalValues", (.pointSet .y), "D.1", "critical-value locus of g"⟩,
  ⟨"preB", (.pointSet .x), "D.1", "g⁻¹(union B)"⟩,
  ⟨"unionA", (.pointSet .x), "D.1", "union of components A, equal to preB"⟩,
  ⟨"unionAh", (.pointSet .x), "D.1", "selected source compact union"⟩,
  ⟨"selectedMap", (.restrictedMap .x .y), "D.1", "g restricted from unionAh to unionB"⟩,
  ⟨"visits", .nat, "D.1 ∀ leaf", "number of distinct intermediate components of A visited by leaf"⟩,
  ⟨"wadNorm", .scalar, "D.2", "norm of horizontal plus vertical canonical WAD"⟩,
  ⟨"WcanAll", (.wad .yc), "D.1 Galois proof", "canonical WAD without h+v qualifier in area estimate"⟩,
  ⟨"wadAllNorm", .scalar, "D.1 Galois proof", "norm of WcanAll"⟩,
  ⟨"deck", (.deckGroup .x .y), "D.1 Galois proof", "Deck(X/Y) for g"⟩,
  ⟨"bufferWidth", .scalar, "D.1 Galois proof", "prescribed side-buffer width 4"⟩,
  ⟨"FtQ", (.foliation .x), "D.1 Galois proof ∀ q", "retained route fiber q"⟩,
  ⟨"rhoAll", (.metric .xc), "D.1 Galois proof", "pullback of target canonical metric to untruncated little rectangles"⟩,
  ⟨"rectSupport", (.pointSet .xc), "D.1 Galois proof", "union of retained little rectangles as point set"⟩,
  ⟨"targetPoint", (.point .yc), "D.1 Galois proof ∀ target point", "point at which selected-sheet multiplicity is counted"⟩,
  ⟨"relation", (.routeRelation .x), "D.1 Galois proof", "deck-related route equivalence on attained routes"⟩,
  ⟨"FhatPrinted", (.foliation .x), "D.1 non-Galois proof repair reading", "undefined printed F-hat; candidate substitution F, equality is an explicit notation-repair demand"⟩,
  ⟨"liftLeaf", (.path .x), "D.1 non-Galois proof ∀ leaf", "arbitrary leaf of printed F-hat, subject to notation repair"⟩,
  ⟨"unionAz", (.pointSet .z), "D.1 non-Galois proof", "union of refined compact component family Az"⟩,
  ⟨"unionAhz", (.pointSet .z), "D.1 non-Galois proof", "union of selected refined compact family"⟩,
  ⟨"selectedMapZ", (.restrictedMap .z .y), "D.1 non-Galois proof", "gz restricted from unionAhz to unionB"⟩,
  ⟨"leafZ", (.path .z), "D.1 Galois reuse ∀ leaf", "arbitrary oriented leaf of lifted foliation Fz"⟩,
  ⟨"startZ", (.compact .z), "D.1 Galois reuse ∀ leaf", "initial selected component of leafZ"⟩,
  ⟨"finishZ", (.compact .z), "D.1 Galois reuse ∀ leaf", "terminal component of leafZ"⟩,
  ⟨"visitsZ", .nat, "D.1 Galois reuse ∀ leaf", "number of distinct intermediate refined compacts visited by leafZ"⟩,
  ⟨"preBz", (.pointSet .z), "D.1 Galois reuse", "gz⁻¹(union B)"⟩,
  ⟨"criticalValuesZ", (.pointSet .y), "D.1 Galois reuse", "critical-value locus of gz"⟩,
  ⟨"Zc", (.surface .zc), "D.1 Galois reuse", "Z minus union Az"⟩,
  ⟨"gz0", (.map .zc .yc), "D.1 Galois reuse", "gz restricted to complementary surfaces"⟩,
  ⟨"kLemma", .nat, "D.3 universal route index", "index k in D.3, separate from the Galois proof's rectangle index"⟩,
  ⟨"errorFunction", .errorFunction, "D.2", "nonnegative topology budget for final theorem; chosen to dominate the Galois budget evaluated at factorial degree"⟩,
  ⟨"absChiY", .nat, "D.2", "absolute Euler characteristic of Y"⟩,
  ⟨"minVisits", .nat, "D.1", "n−1 intermediate visits required by D.1"⟩,
  ⟨"twoD", .nat, "D.1 Galois proof", "2*d sheet multiplicity bound"⟩,
  ⟨"galoisErrorFunction", .errorFunction, "D.1 Galois proof (uniform degree budget)", "nonnegative Galois-case topology budget, chosen nondecreasing in degree by a finite maximum"⟩,
  ⟨"constDz", .scalar, "D.1 non-Galois proof", "Galois budget at exact degree Dz=deg(gz)"⟩,
  ⟨"boundDz", .scalar, "D.1 non-Galois proof", "exact D.2 right side before degree-budget enlargement"⟩,
  ⟨"Mkl", .scalar, "D.1 citation KL09 Lemma 2.14 (conditional realization)", "KL09 threshold M, strictly greater than 8; not the KKL buffer-width literal"⟩,
  ⟨"halfM", .scalar, "D.1 citation KL09 Lemma 2.14 (conditional realization)", "M/2, the KL09 harmonic-buffer width"⟩,
  ⟨"harmP", (.harmonicRectangle .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "candidate harmonic rectangle realizing sigmaFp on the common surface X; existence is a transfer demand, not asserted"⟩,
  ⟨"harmQ", (.harmonicRectangle .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "candidate harmonic rectangle realizing Fq on the common surface X; existence is a transfer demand, not asserted"⟩,
  ⟨"harmPL", (.harmonicRectangle .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "left side harmonic subrectangle of harmP of width M/2"⟩,
  ⟨"harmPR", (.harmonicRectangle .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "right side harmonic subrectangle of harmP of width M/2"⟩,
  ⟨"harmQL", (.harmonicRectangle .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "left side harmonic subrectangle of harmQ of width M/2"⟩,
  ⟨"harmQR", (.harmonicRectangle .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "right side harmonic subrectangle of harmQ of width M/2"⟩,
  ⟨"klLeaf1", (.path .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "candidate vertical leaf of harmPL chosen simultaneously with the other three by the imported conclusion"⟩,
  ⟨"klLeaf2", (.path .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "candidate vertical leaf of harmPR chosen simultaneously with the other three by the imported conclusion"⟩,
  ⟨"klLeaf3", (.path .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "candidate vertical leaf of harmQL chosen simultaneously with the other three by the imported conclusion"⟩,
  ⟨"klLeaf4", (.path .x), "D.1 citation KL09 Lemma 2.14 (conditional realization)", "candidate vertical leaf of harmQR chosen simultaneously with the other three by the imported conclusion"⟩,
  ⟨"harmWidthP", .scalar, "D.1 citation KL09 Lemma 2.14 (conditional realization)", "extremal width of harmP"⟩,
  ⟨"harmWidthQ", .scalar, "D.1 citation KL09 Lemma 2.14 (conditional realization)", "extremal width of harmQ"⟩,
  ⟨"constGaloisD", .scalar, "D.1 Galois proof", "Galois-stage budget at actual original degree D"⟩,
  ⟨"boundGaloisD", .scalar, "D.1 Galois proof", "Galois-stage D.2 bound at actual original degree D"⟩
]

def wandererSignatures : List Signature := [
  ⟨"qa_context", "cite:DED9A6F81117B70548D2AF87", [],
    [],
    "bibliographic comparison only: KL09 QA law and Covering Lemma; no theorem is applied here"⟩,
  ⟨"route_def_C", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cut)⟩, ⟨"A_j", (.compactFamily .cut)⟩, ⟨"C", (.path .cut)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "KL09 §2.2–2.3 pp.568–573: first-visit route with parallel classes, terminal segments and associated rectangles"⟩,
  ⟨"route_def_C1", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cut1)⟩, ⟨"A_j", (.compactFamily .cut1)⟩, ⟨"C", (.path .cut1)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "same formal route constructor at C1"⟩,
  ⟨"route_def_C2", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cut2)⟩, ⟨"A_j", (.compactFamily .cut2)⟩, ⟨"C", (.path .cut2)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "same formal route constructor at C2"⟩,
  ⟨"good_trim", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cutTrim)⟩, ⟨"A_j", (.compactFamily .cutTrim)⟩, ⟨"C", (.path .cutTrim)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "KL09 good-path definition for arbitrary trimmed leaf in its own cut surface"⟩,
  ⟨"little_rectangles", "cite:DED9A6F81117B70548D2AF87", [⟨"route", (.route .x)⟩, ⟨"family", (.foliation .x)⟩, ⟨"truncated", (.foliation .x)⟩, ⟨"k", .nat⟩, ⟨"Q", (.rectangle .xc)⟩, ⟨"Qtilde", (.rectangle .xc)⟩, ⟨"A", (.compactFamily .x)⟩],
    [⟨"same-route leaves parallel, disjoint, suitable rectangle and 1≤k≤route height", [0, 1, 3, 6], "demand"⟩, ⟨"two side buffers removed and surviving family determines nested little rectangle", [1, 2, 4, 5], "adaptation required"⟩],
    "KL09 §2.3, §2.6 and Lemma 2.11: Q_k and truncated Q_k"⟩,
  ⟨"four_buffers", "cite:DED9A6F81117B70548D2AF87", [⟨"P", (.foliation .x)⟩, ⟨"Q", (.foliation .x)⟩, ⟨"B1L", (.foliation .x)⟩, ⟨"B1R", (.foliation .x)⟩, ⟨"B2L", (.foliation .x)⟩, ⟨"B2R", (.foliation .x)⟩, ⟨"leaf1", (.path .x)⟩, ⟨"leaf2", (.path .x)⟩, ⟨"leaf3", (.path .x)⟩, ⟨"leaf4", (.path .x)⟩, ⟨"bufferWidth", .scalar⟩, ⟨"deck", (.deckGroup .x .y)⟩, ⟨"sigma", (.map .x .x)⟩],
    [⟨"Transfer demand: arbitrary KKL route fibers with width-four buffers must support a disjoint-leaf selection argument; the harmonic-rectangle version is not literally instantiated at M/2=4.", [0, 1, 2, 3, 4, 5, 10], "adaptation required"⟩, ⟨"one leaf from each indicated buffer, all four pairwise disjoint", [2, 3, 4, 5, 6, 7, 8, 9], "output demand"⟩, ⟨"bufferWidth=4; sigma∈Deck(X/Y); KL09 harmonic rectangle threshold and exact four-width choice are separate", [10, 11, 12], "demand"⟩],
    "Choose four pairwise disjoint actual KKL leaves; conditional harmonic realization is recorded separately in kl09_four_buffers. A direct adaptation via KL09 Lemma 2.13 would need genuinely vertical realizations, width additivity and crossing-measure control."⟩,
  ⟨"work_backwards", "def:280043528B9DE1A853DF62F8", [⟨"X", (.surface .x)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"C", (.path .x)⟩, ⟨"C1", (.path .x)⟩, ⟨"C2", (.path .x)⟩, ⟨"rt(C)", (.route .x)⟩, ⟨"rt(C1)", (.route .x)⟩, ⟨"rt(C2)", (.route .x)⟩, ⟨"k", .nat⟩, ⟨"delta_k(C)", (.path .xc)⟩, ⟨"Q_k(C1,C2)", (.rectangle .xc)⟩],
    [⟨"three good paths relative to A", [0, 1, 2, 3, 4], "demand"⟩, ⟨"rt(C1)=rt(C2)", [6, 7], "demand"⟩, ⟨"height(rt(C))=height(rt(C1))", [5, 6], "demand"⟩, ⟨"k in valid range and δ_k(C) contained in Q_k(C1,C2)", [8, 9, 10], "demand"⟩, ⟨"Q_k defined: disjoint parallel bounding paths with common compatible base and roof", [1, 3, 4, 6, 8, 10], "definition precondition"⟩],
    "D.3 conclusion rt(C)=rt(C1); proof of D.3 not supplied here"⟩,
  ⟨"galois_refinement", "cite:DED9A6F81117B70548D2AF87", [⟨"U", (.surface .x)⟩, ⟨"V", (.surface .y)⟩, ⟨"f", (.map .x .y)⟩, ⟨"N", .nat⟩, ⟨"S", (.surface .z)⟩, ⟨"h", (.map .z .x)⟩, ⟨"g", (.map .z .y)⟩, ⟨"degree(g)", .nat⟩],
    [⟨"f branched cover of degree N", [0, 1, 2, 3], "source hypothesis"⟩],
    "KL09 Proposition 3.1 p.584: exists Galois branched cover g:S→V and h:S→U, g=f∘h, degree(g)≤N!, critical values of g contained in critical values of f"⟩,
  ⟨"galois_case_reuse", "def:B92BADD6C886D983E289A5DC", [⟨"X", (.surface .z)⟩, ⟨"Y", (.surface .y)⟩, ⟨"g", (.map .z .y)⟩, ⟨"D", .nat⟩, ⟨"B", (.compactFamily .y)⟩, ⟨"A", (.compactFamily .z)⟩, ⟨"Ahat", (.compactFamily .z)⟩, ⟨"d", .nat⟩, ⟨"n", .nat⟩, ⟨"F", (.foliation .z)⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"chi", .integer⟩, ⟨"card", .nat⟩, ⟨"C", .scalar⟩, ⟨"width", .scalar⟩, ⟨"bound", .scalar⟩, ⟨"unionB", (.pointSet .y)⟩, ⟨"criticalValues", (.pointSet .y)⟩, ⟨"preB", (.pointSet .z)⟩, ⟨"unionA", (.pointSet .z)⟩, ⟨"unionAhat", (.pointSet .z)⟩, ⟨"gSelected", (.restrictedMap .z .y)⟩, ⟨"leaf", (.path .z)⟩, ⟨"start", (.compact .z)⟩, ⟨"end", (.compact .z)⟩, ⟨"visits", .nat⟩, ⟨"Xc", (.surface .zc)⟩, ⟨"Yc", (.surface .yc)⟩, ⟨"g0", (.map .zc .yc)⟩, ⟨"wadNorm", .scalar⟩, ⟨"errorFunction", .errorFunction⟩, ⟨"absChi", .nat⟩, ⟨"minVisits", .nat⟩],
    [⟨"g proper holomorphic degree D, B finite disjoint compact connected contains all critical values", [0, 1, 2, 3, 4], "source hypothesis"⟩, ⟨"A components of preimage; Ahat subfamily; restricted fiber cardinality ≤d", [2, 4, 5, 6, 7], "source hypothesis"⟩, ⟨"F oriented partial foliation and leaf conditions (start, end, intermediate visits, no crossing of start)", [5, 6, 8, 9], "source hypothesis"⟩, ⟨"n>0; finite topology for finite error", [8, 11, 12], "implicit domain requirement"⟩, ⟨"criticalValues⊆unionB; preB=g⁻¹(unionB); A is the connected-component family of preB, with unionA=preB", [2, 4, 16, 17, 18, 5, 19], "demand"⟩, ⟨"Ahat⊂A and gSelected=g|unionAhat:unionAhat→unionB, at most d preimages per target point", [2, 6, 5, 20, 16, 21, 7], "demand"⟩, ⟨"for every oriented leaf of F, its initial end is in start∈Ahat", [9, 22, 23, 6], "demand"⟩, ⟨"for every oriented leaf of F, its terminal end is in end∈A", [9, 22, 24, 5], "demand"⟩, ⟨"for every oriented leaf of F, it visits at least n−1 distinct intermediate elements of A", [9, 22, 5, 25, 8], "demand"⟩, ⟨"for every oriented leaf of F, it does not cross through start", [9, 22, 23], "demand"⟩, ⟨"Xc=X∖unionA, Yc=Y∖unionB and g0 is the restricted unbranched covering", [0, 1, 26, 27, 19, 16, 2, 28], "demand"⟩, ⟨"Wcan is the canonical h+v WAD on Yc, wadNorm=norm Wcan; bound=2*d/n*wadNorm+C", [27, 10, 29, 7, 8, 13, 15], "demand"⟩, ⟨"absChi=|chi|, C is the evaluation of errorFunction at (absChi,card,D); minVisits=n−1", [31, 11, 13, 30, 12, 3, 32, 8], "demand"⟩],
    "D.2 exactly with the D.1 signature instantiated at Z, gz, Dz, Az, Ahz, dz, Fz; adjust the topology/degree budget in divide"⟩,
  ⟨"theorem_statement", "", [⟨"X", (.surface .x)⟩, ⟨"Y", (.surface .y)⟩, ⟨"g", (.map .x .y)⟩, ⟨"D", .nat⟩, ⟨"B", (.compactFamily .y)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"d", .nat⟩, ⟨"n", .nat⟩, ⟨"F", (.foliation .x)⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"chi", .integer⟩, ⟨"card", .nat⟩, ⟨"C", .scalar⟩, ⟨"width", .scalar⟩, ⟨"bound", .scalar⟩, ⟨"unionB", (.pointSet .y)⟩, ⟨"criticalValues", (.pointSet .y)⟩, ⟨"preB", (.pointSet .x)⟩, ⟨"unionA", (.pointSet .x)⟩, ⟨"unionAhat", (.pointSet .x)⟩, ⟨"gSelected", (.restrictedMap .x .y)⟩, ⟨"leaf", (.path .x)⟩, ⟨"start", (.compact .x)⟩, ⟨"end", (.compact .x)⟩, ⟨"visits", .nat⟩, ⟨"Xc", (.surface .xc)⟩, ⟨"Yc", (.surface .yc)⟩, ⟨"g0", (.map .xc .yc)⟩, ⟨"wadNorm", .scalar⟩, ⟨"errorFunction", .errorFunction⟩, ⟨"absChi", .nat⟩, ⟨"minVisits", .nat⟩],
    [⟨"g proper holomorphic degree D, B finite disjoint compact connected contains all critical values", [0, 1, 2, 3, 4], "source hypothesis"⟩, ⟨"A components of preimage; Ahat subfamily; restricted fiber cardinality ≤d", [2, 4, 5, 6, 7], "source hypothesis"⟩, ⟨"F oriented partial foliation and leaf conditions (start, end, intermediate visits, no crossing of start)", [5, 6, 8, 9], "source hypothesis"⟩, ⟨"n>0; finite topology for finite error", [8, 11, 12], "implicit domain requirement"⟩, ⟨"criticalValues⊆unionB; preB=g⁻¹(unionB); A is the connected-component family of preB, with unionA=preB", [2, 4, 16, 17, 18, 5, 19], "demand"⟩, ⟨"Ahat⊂A and gSelected=g|unionAhat:unionAhat→unionB, at most d preimages per target point", [2, 6, 5, 20, 16, 21, 7], "demand"⟩, ⟨"for every oriented leaf of F, its initial end is in start∈Ahat", [9, 22, 23, 6], "demand"⟩, ⟨"for every oriented leaf of F, its terminal end is in end∈A", [9, 22, 24, 5], "demand"⟩, ⟨"for every oriented leaf of F, it visits at least n−1 distinct intermediate elements of A", [9, 22, 5, 25, 8], "demand"⟩, ⟨"for every oriented leaf of F, it does not cross through start", [9, 22, 23], "demand"⟩, ⟨"Xc=X∖unionA, Yc=Y∖unionB and g0 is the restricted unbranched covering", [0, 1, 26, 27, 19, 16, 2, 28], "demand"⟩, ⟨"Wcan is the canonical h+v WAD on Yc, wadNorm=norm Wcan; bound=2*d/n*wadNorm+C", [27, 10, 29, 7, 8, 13, 15], "demand"⟩, ⟨"absChi=|chi|, C is the evaluation of errorFunction at (absChi,card,D); minVisits=n−1", [31, 11, 13, 30, 12, 3, 32, 8], "demand"⟩],
    "width(F) ≤ boundD; statement, not established analytic truth"⟩,
  ⟨"leaf_binders", "", [⟨"F", (.foliation .x)⟩, ⟨"γ", (.path .x)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"start", (.compact .x)⟩, ⟨"end", (.compact .x)⟩, ⟨"n", .nat⟩, ⟨"visits", .nat⟩],
    [⟨"for every γ in F, start∈Ahat and end∈A; ≥n−1 intermediate components; γ does not cross start", [0, 1, 2, 3, 4, 5, 6], "source hypothesis"⟩, ⟨"the number visits counts distinct intermediate components of A", [1, 3, 7], "demand"⟩],
    "oriented leaf/endpoint/visit binders; distinction between visits and distinct first entries is retained"⟩,
  ⟨"route_prefix", "", [⟨"S", (.surface .cut)⟩, ⟨"A", (.compactFamily .cut)⟩, ⟨"C", (.path .cut)⟩, ⟨"k", .nat⟩, ⟨"C_k", (.path .cut)⟩, ⟨"Λ_k", (.compactFamily .cut)⟩, ⟨"Ω_k", (.compactFamily .cut)⟩, ⟨"α_k", (.pathClass .cut)⟩, ⟨"δ_k", (.path .xc)⟩, ⟨"rt", (.route .x)⟩],
    [⟨"cut base and compactification; k within first-visit list; prefix through kth first hit", [0, 1, 2, 3, 4, 5, 6], "demand"⟩, ⟨"relative proper homotopies of prefix and initial/terminal segments with compatible endpoint motions", [4, 5, 6, 7, 8], "demand"⟩],
    "KL09 §2.2–2.3 route is ordered sequence of relative parallel classes, not just an unordered set or trace"⟩,
  ⟨"work_backwards_statement", "", [⟨"X", (.surface .x)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"C", (.path .x)⟩, ⟨"C1", (.path .x)⟩, ⟨"C2", (.path .x)⟩, ⟨"rt(C)", (.route .x)⟩, ⟨"rt(C1)", (.route .x)⟩, ⟨"rt(C2)", (.route .x)⟩, ⟨"k", .nat⟩, ⟨"delta_k(C)", (.path .xc)⟩, ⟨"Q_k(C1,C2)", (.rectangle .xc)⟩],
    [⟨"three good paths relative to A", [0, 1, 2, 3, 4], "demand"⟩, ⟨"rt(C1)=rt(C2)", [6, 7], "demand"⟩, ⟨"height(rt(C))=height(rt(C1))", [5, 6], "demand"⟩, ⟨"k in valid range and δ_k(C) contained in Q_k(C1,C2)", [8, 9, 10], "demand"⟩, ⟨"Q_k defined: disjoint parallel bounding paths with common compatible base and roof", [1, 3, 4, 6, 8, 10], "definition precondition"⟩],
    "rt(C)=rt(C1), asserted lemma; proof left to reader"⟩,
  ⟨"trim", "", [⟨"F", (.foliation .x)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"γ", (.path .x)⟩, ⟨"γ'", (.path .x)⟩, ⟨"n", .nat⟩, ⟨"F'", (.foliation .x)⟩, ⟨"oldWidth", .scalar⟩, ⟨"newWidth", .scalar⟩],
    [⟨"every leaf has at least n distinct post-start first visits; appropriate base boundary and no-return condition", [0, 1, 2, 3, 5], "adaptation required"⟩, ⟨"trimmed path is initial subpath of original; simultaneous measurable partial foliation", [0, 3, 4, 6], "demand"⟩, ⟨"extremal width monotonicity under leaf shortening", [0, 6, 7, 8], "demand"⟩],
    "height exactly n and width(Ft) ≥ width(F)"⟩,
  ⟨"route_partition", "", [⟨"F", (.foliation .x)⟩, ⟨"p", (.route .x)⟩, ⟨"F_p", (.foliation .x)⟩, ⟨"μ_p", (.measure .x)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"N", .nat⟩],
    [⟨"all leaves good and of equal finite height; same-route leaves parallel, ordered up to reversal", [0, 1, 2, 4], "demand"⟩, ⟨"extremal width is additive transverse measure for this family", [2, 3], "demand"⟩, ⟨"finite route count bounded by topology, compact-family count, degree; KL09 Lemma 2.8 is for its archipelago hypotheses", [0, 4, 5], "adaptation required"⟩],
    "F_p are route fibers with transverse measure and finite number of nonempty fibers"⟩,
  ⟨"buffer_loss", "", [⟨"F_p", (.foliation .x)⟩, ⟨"B_L", (.foliation .x)⟩, ⟨"B_R", (.foliation .x)⟩, ⟨"Ftilde_p", (.foliation .x)⟩, ⟨"N", .nat⟩, ⟨"loss", .scalar⟩, ⟨"C", .scalar⟩, ⟨"bufferWidth", .scalar⟩, ⟨"Fret", (.foliation .x)⟩],
    [⟨"buffers of width four at each side, or discard narrow fiber; width additive", [0, 1, 2, 3], "demand"⟩, ⟨"route count controlled, loss ≤8N and absorbed by topology/degree error", [4, 5, 6], "demand"⟩, ⟨"bufferWidth=4; Fret is the union of all surviving route fibers", [7, 8, 3], "demand"⟩],
    "retained foliation and additive width-loss budget"⟩,
  ⟨"deck_overlap", "", [⟨"g", (.map .x .y)⟩, ⟨"σ", (.map .x .x)⟩, ⟨"σ0", (.map .xc .xc)⟩, ⟨"p", (.route .x)⟩, ⟨"q", (.route .x)⟩, ⟨"σp", (.route .x)⟩, ⟨"Qp", (.rectangle .xc)⟩, ⟨"Qq", (.rectangle .xc)⟩, ⟨"σQp", (.rectangle .xc)⟩, ⟨"class1", (.pathClass .xc)⟩, ⟨"class2", (.pathClass .xc)⟩, ⟨"deck", (.deckGroup .x .y)⟩, ⟨"Xc", (.surface .xc)⟩],
    [⟨"g Galois; σ deck automorphism preserving compact family and orientation", [0, 1, 2], "demand"⟩, ⟨"oriented homotopy classes of σQp and Qq overlap/match in complement; literal phrase distinguished from point-set intersection", [6, 7, 8, 9, 10], "demand"⟩, ⟨"route equivariant under deck action", [1, 3, 5], "demand"⟩, ⟨"sigma is in Deck(X/Y); the oriented homotopy classes are in Xc", [11, 1, 12, 9, 10], "demand"⟩],
    "typed precondition for four-buffer choice"⟩,
  ⟨"choose_triple", "", [⟨"l1", (.path .x)⟩, ⟨"l2", (.path .x)⟩, ⟨"l3", (.path .x)⟩, ⟨"l4", (.path .x)⟩, ⟨"C", (.path .x)⟩, ⟨"C1", (.path .x)⟩, ⟨"C2", (.path .x)⟩, ⟨"δ", (.path .xc)⟩, ⟨"Q", (.rectangle .xc)⟩, ⟨"σp", (.route .x)⟩, ⟨"q", (.route .x)⟩],
    [⟨"four leaves pairwise disjoint, C1/C2 from one route pair and C from the other", [0, 1, 2, 3, 4, 5, 6, 9, 10], "demand"⟩, ⟨"choose triple with δ_k(C)⊂Q_k(C1,C2); not implied by type or mere trace intersection", [4, 5, 6, 7, 8], "demand"⟩],
    "explicit existential substitution for D.3 and hence σp=q, conditional on selection"⟩,
  ⟨"inject_canonical", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"Qtilde", (.rectangle .xc)⟩, ⟨"Pcan", (.rectangle .yc)⟩, ⟨"Wcan", (.wad .yc)⟩],
    [⟨"g0 unbranched covering on complements", [0], "source hypothesis consequence"⟩, ⟨"truncated rectangle maps injectively into corresponding canonical rectangle; canonical collar comparison after buffers", [0, 1, 2, 3], "demand"⟩],
    "injective restricted covering of retained little rectangle"⟩,
  ⟨"metric_length", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"ρY", (.metric .yc)⟩, ⟨"ρX", (.metric .xc)⟩, ⟨"Q", (.rectangle .xc)⟩, ⟨"n", .nat⟩, ⟨"length", .scalar⟩, ⟨"rhoAll", (.metric .xc)⟩, ⟨"support", (.pointSet .xc)⟩, ⟨"Fret", (.foliation .x)⟩, ⟨"Qoriginal", (.rectangle .xc)⟩],
    [⟨"ρX is g0*ρY restricted to little rectangles; every retained leaf vertically crosses its n ordered segments", [0, 1, 2, 3, 4], "demand"⟩, ⟨"each segment has length ≥1 and counted intervals have disjoint interiors", [2, 3, 4, 5], "demand"⟩, ⟨"rhoAll is the canonical metric pulled back to the printed untruncated Q; rhoX is its restriction to retained support, and lengths are taken on Fret", [0, 1, 6, 9, 2, 7, 8], "demand"⟩],
    "length≥n on retained leaves; metric pullback is not an immersion inverse-path restriction"⟩,
  ⟨"same_orientation", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"QtP", (.rectangle .xc)⟩, ⟨"QtQ", (.rectangle .xc)⟩, ⟨"σ", (.map .x .x)⟩, ⟨"p", (.route .x)⟩, ⟨"q", (.route .x)⟩, ⟨"σp", (.route .x)⟩],
    [⟨"Galois deck correspondence lifts overlapping same-orientation images; route implication from four-buffer selection and D.3", [0, 1, 2, 3, 4, 5, 6], "demand"⟩],
    "σp=q"⟩,
  ⟨"deck_count", "", [⟨"g", (.map .x .y)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"d", .nat⟩, ⟨"p", (.route .x)⟩, ⟨"q", (.route .x)⟩, ⟨"rectangles", (.rectangleFamily .xc)⟩, ⟨"m", .nat⟩, ⟨"relation", (.routeRelation .x)⟩, ⟨"deck", (.deckGroup .x .y)⟩, ⟨"point", (.point .yc)⟩, ⟨"support", (.pointSet .xc)⟩, ⟨"selectedMap", (.restrictedMap .x .y)⟩],
    [⟨"deck-related route equality is equivalence; initial point in union Ahat; count stabilizers/sheets and at most one relevant rectangle per oriented lift", [0, 1, 2, 3, 4, 5], "demand"⟩, ⟨"at most d same-orientation sheets and two orientations", [2, 5, 6], "demand"⟩, ⟨"relation is deck-related equivalence of attained oriented routes; the sheet count at point uses support and the bound on selectedMap", [7, 8, 3, 4, 9, 10, 11, 2], "demand"⟩],
    "multiplicity ≤2d on retained rectangle union"⟩,
  ⟨"area", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"rectangles", (.rectangleFamily .xc)⟩, ⟨"ρX", (.metric .xc)⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"m", .nat⟩, ⟨"area", .scalar⟩, ⟨"d", .nat⟩, ⟨"WcanAll", (.wad .yc)⟩, ⟨"wadAllNorm", .scalar⟩, ⟨"wadNorm", .scalar⟩, ⟨"support", (.pointSet .xc)⟩],
    [⟨"area formula on unbranched restriction; multiplicity bound ≤2d; canonical metric area equals norm of canonical WAD", [0, 1, 2, 3, 4, 6], "demand"⟩, ⟨"printed area estimate uses norm WcanAll; comparison with norm Wcan^{h+v} is a demand, not an implicit identification", [7, 8, 3, 9], "demand"⟩, ⟨"rhoX is restricted to support", [2, 10], "demand"⟩],
    "areaX ≤2d·norm(Wcan)"⟩,
  ⟨"length_area", "", [⟨"F", (.foliation .x)⟩, ⟨"ρ", (.metric .xc)⟩, ⟨"length", .scalar⟩, ⟨"area", .scalar⟩, ⟨"n", .nat⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"d", .nat⟩, ⟨"loss", .scalar⟩, ⟨"C", .scalar⟩, ⟨"bound", .scalar⟩, ⟨"originalF", (.foliation .x)⟩, ⟨"widthRet", .scalar⟩, ⟨"widthF", .scalar⟩, ⟨"trimWidth", .scalar⟩, ⟨"finalError", .scalar⟩, ⟨"finalBound", .scalar⟩, ⟨"D", .nat⟩, ⟨"GaloisBudget", .errorFunction⟩, ⟨"finalBudget", .errorFunction⟩, ⟨"absChi", .nat⟩, ⟨"card", .nat⟩],
    [⟨"metric is admissible on retained family after normalization; length and area bounds apply to same leaf family", [0, 1, 2, 3, 4], "demand"⟩, ⟨"width discarded ≤C; if n≥1 a 1/n² bound implies 1/n bound", [4, 5, 6, 7, 8], "demand"⟩, ⟨"widthRet is the width of the union of retained route fibers; widthF≤trimWidth≤widthRet+loss", [0, 7, 10, 11, 12, 13], "demand"⟩, ⟨"GaloisBudget is chosen nondecreasing in degree; finalBudget at D dominates GaloisBudget at D and D!; this gives finalBound≥bound", [8, 9, 14, 15, 16, 17, 18, 19, 20], "demand"⟩],
    "Galois-stage width of original F≤bound; hence width≤finalBound after topology-budget enlargement. The geometric length-area estimate and budget choice are separate demands."⟩,
  ⟨"lift_compacts", "", [⟨"h", (.map .z .x)⟩, ⟨"g", (.map .x .y)⟩, ⟨"gz", (.map .z .y)⟩, ⟨"B", (.compactFamily .y)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"Az", (.compactFamily .z)⟩, ⟨"Ahz", (.compactFamily .z)⟩, ⟨"unionB", (.pointSet .y)⟩, ⟨"unionAz", (.pointSet .z)⟩, ⟨"unionAhz", (.pointSet .z)⟩, ⟨"preBz", (.pointSet .z)⟩, ⟨"criticalValuesZ", (.pointSet .y)⟩],
    [⟨"gz=g∘h, branch values of gz in union B; component refinement of inverse images, selection preserved", [0, 1, 2, 3, 4, 5, 6, 7], "demand"⟩, ⟨"criticalValuesZ⊂unionB; preBz=gz⁻¹(unionB); Az are its components; unionAz and unionAhz are the actual source unions", [12, 8, 2, 11, 6, 7, 9, 10], "demand"⟩],
    "Az, Ahz are families of components, not raw inverse-image point sets"⟩,
  ⟨"lift_foliation", "", [⟨"h", (.map .z .x)⟩, ⟨"F", (.foliation .x)⟩, ⟨"Fz", (.foliation .z)⟩, ⟨"fiberProduct", (.parameterizedLift .z .x)⟩, ⟨"allTracePaths", (.geometricRestriction .z .x)⟩, ⟨"A", (.compactFamily .z)⟩, ⟨"Ahat", (.compactFamily .z)⟩, ⟨"n", .nat⟩, ⟨"FhatPrinted", (.foliation .x)⟩, ⟨"leaf", (.path .x)⟩],
    [⟨"printed F-hat is undefined; explicit candidate is F (original or appropriate trimmed representative)", [1, 2], "repair reading"⟩, ⟨"parameterized leaf lifts under h preserve orientation and define simultaneous foliation; do not identify with all trace-contained paths", [0, 1, 2, 3, 4], "demand"⟩, ⟨"lifted start, end, number of intermediate distinct visits and no-crossing hypotheses", [2, 5, 6, 7], "demand"⟩, ⟨"FhatPrinted is undefined in the source; candidate FhatPrinted=F, and the universal leaf is in FhatPrinted", [8, 1, 9], "repair reading"⟩],
    "candidate lifted Fz; all-trace restriction is separate intensional binder"⟩,
  ⟨"lift_degree_width", "", [⟨"h", (.map .z .x)⟩, ⟨"g", (.map .x .y)⟩, ⟨"gz", (.map .z .y)⟩, ⟨"m", .nat⟩, ⟨"d", .nat⟩, ⟨"dz", .nat⟩, ⟨"Ah", (.compactFamily .x)⟩, ⟨"Ahz", (.compactFamily .z)⟩, ⟨"F", (.foliation .x)⟩, ⟨"Fz", (.foliation .z)⟩, ⟨"w", .scalar⟩, ⟨"wz", .scalar⟩, ⟨"selectedMap", (.restrictedMap .x .y)⟩, ⟨"selectedMapZ", (.restrictedMap .z .y)⟩, ⟨"unionAh", (.pointSet .x)⟩, ⟨"unionAhz", (.pointSet .z)⟩, ⟨"unionB", (.pointSet .y)⟩],
    [⟨"m=deg h positive; gz=g∘h; count fibers on selected inverse-image union", [0, 1, 2, 3, 4, 5, 6, 7], "demand"⟩, ⟨"unbranched leaf-lift width multiplicativity, branch locus handled at compact components", [0, 3, 8, 9, 10, 11], "demand"⟩, ⟨"source and refined restricted maps are on the compact unions (not maps between families), with common target unionB", [12, 13, 14, 15, 16, 4, 5], "demand"⟩],
    "width(Fz)=m·width(F); dz=d·m bounds selected multiplicity"⟩,
  ⟨"divide", "", [⟨"widthZ", .scalar⟩, ⟨"width", .scalar⟩, ⟨"m", .nat⟩, ⟨"n", .nat⟩, ⟨"d", .nat⟩, ⟨"dz", .nat⟩, ⟨"D", .nat⟩, ⟨"Dz", .nat⟩, ⟨"D!", .nat⟩, ⟨"errorZ", .scalar⟩, ⟨"error", .scalar⟩, ⟨"boundZ", .scalar⟩, ⟨"bound", .scalar⟩, ⟨"wadNorm", .scalar⟩, ⟨"chi", .integer⟩, ⟨"card", .nat⟩, ⟨"exactError", .scalar⟩, ⟨"exactBound", .scalar⟩, ⟨"GaloisBudget", .errorFunction⟩, ⟨"finalBudget", .errorFunction⟩, ⟨"absChi", .nat⟩],
    [⟨"Galois estimate widthZ≤exactBound; widthZ=m·width, dz=d·m, m≥1", [0, 1, 2, 3, 4, 5, 17], "demand"⟩, ⟨"Dz≤D!; enlarge Galois budget monotonically so exactError≤errorZ; final budget at D dominates errorZ/m", [2, 6, 7, 8, 9, 10, 16, 18, 19, 20, 15], "demand"⟩, ⟨"boundZ=2*dz/n*wadNorm+errorZ; bound=2*d/n*wadNorm+error; error depends only on |chi|, card, D", [11, 12, 5, 4, 3, 13, 9, 10, 14, 15, 6], "demand"⟩, ⟨"exactError=GaloisBudget(absChi,card,Dz); errorZ=GaloisBudget(absChi,card,D!); error=finalBudget(absChi,card,D); absChi=|chi|", [16, 18, 20, 15, 7, 9, 8, 10, 19, 6, 14], "demand"⟩, ⟨"exactBound=2*dz/n*wadNorm+exactError≤boundZ", [17, 5, 3, 13, 16, 11], "demand"⟩],
    "width≤bound; final division and additive topology/degree budget are separate required steps"⟩,
  ⟨"kl09_four_buffers", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .x)⟩, ⟨"M", .scalar⟩, ⟨"Mhalf", .scalar⟩, ⟨"Palpha", (.harmonicRectangle .x)⟩, ⟨"Pbeta", (.harmonicRectangle .x)⟩, ⟨"widthP", .scalar⟩, ⟨"widthQ", .scalar⟩, ⟨"BLalpha", (.harmonicRectangle .x)⟩, ⟨"BRalpha", (.harmonicRectangle .x)⟩, ⟨"BLbeta", (.harmonicRectangle .x)⟩, ⟨"BRbeta", (.harmonicRectangle .x)⟩, ⟨"gammaLalpha", (.path .x)⟩, ⟨"gammaRalpha", (.path .x)⟩, ⟨"gammaLbeta", (.path .x)⟩, ⟨"gammaRbeta", (.path .x)⟩],
    [⟨"M>8 and Mhalf=M/2", [1, 2], "demand"⟩, ⟨"Palpha and Pbeta harmonic rectangles in common Riemann surface S; their widths exceed M", [0, 3, 4, 5, 6, 1], "demand"⟩, ⟨"BLalpha and BRalpha are harmonic subrectangles attached respectively to the two vertical sides of Palpha, each of width Mhalf", [3, 7, 8, 2], "demand"⟩, ⟨"BLbeta and BRbeta are harmonic subrectangles attached respectively to the two vertical sides of Pbeta, each of width Mhalf", [4, 9, 10, 2], "demand"⟩],
    "KL09 Lemma 2.14 p.579: four simultaneous pairwise disjoint vertical leaves, respectively in BLalpha, BRalpha, BLbeta, BRbeta. Output slots are witnesses; no assertion of actual harmonic realization of KKL buffers."⟩
]

def wandererCalls : List Call := [
  ⟨"qa_context", "occ:BA9E5AF2C41990FE249A7FB7", "qa_context", [], []⟩,
  ⟨"route_def_C", "occ:537AA405009C55FE0B1B3DBE", "route_def_C", ["S", "R", "Ccut"], [["S", "R"], ["S", "R", "Ccut"]]⟩,
  ⟨"route_def_C1", "occ:537AA405009C55FE0B1B3DBE", "route_def_C1", ["S1", "R1", "C1cut"], [["S1", "R1"], ["S1", "R1", "C1cut"]]⟩,
  ⟨"route_def_C2", "occ:537AA405009C55FE0B1B3DBE", "route_def_C2", ["S2", "R2", "C2cut"], [["S2", "R2"], ["S2", "R2", "C2cut"]]⟩,
  ⟨"good_trim", "occ:808461F2B90A43B35EAB1FE2", "good_trim", ["trimS", "trimR", "trimCut"], [["trimS", "trimR"], ["trimS", "trimR", "trimCut"]]⟩,
  ⟨"little_rectangles", "occ:085B42F69F56264E37BDB8F1", "little_rectangles", ["p", "Fp", "FtP", "k", "Qp", "QtP", "A"], [["p", "Fp", "k", "A"], ["Fp", "FtP", "Qp", "QtP"]]⟩,
  ⟨"four_buffers", "occ:81A05C29BFB24C0E0D9FD994", "four_buffers", ["sigmaFp", "Fq", "sigmaLeft", "sigmaRight", "leftQ", "rightQ", "l1", "l2", "l3", "l4", "bufferWidth", "deck", "sigma"], [["sigmaFp", "Fq", "sigmaLeft", "sigmaRight", "leftQ", "rightQ", "bufferWidth"], ["sigmaLeft", "sigmaRight", "leftQ", "rightQ", "l1", "l2", "l3", "l4"], ["bufferWidth", "deck", "sigma"]]⟩,
  ⟨"work_backwards", "occ:3B8BF01C5ABC756D943CD048", "work_backwards", ["X", "A", "callC", "callC1", "callC2", "callRt", "callRt1", "callRt2", "k", "callDelta", "callRect"], [["X", "A", "callC", "callC1", "callC2"], ["callRt1", "callRt2"], ["callRt", "callRt1"], ["k", "callDelta", "callRect"], ["A", "callC1", "callC2", "callRt1", "k", "callRect"]]⟩,
  ⟨"galois_refinement", "occ:6C5E85B8826816D94488D11D", "galois_refinement", ["X", "Y", "g", "D", "Z", "h", "gz", "Dz"], [["X", "Y", "g", "D"]]⟩,
  ⟨"galois_case_reuse", "occ:3041C913B2545087741E7814", "galois_case_reuse", ["Z", "Y", "gz", "Dz", "B", "Az", "Ahz", "dz", "n", "Fz", "Wcan", "chiY", "numB", "constDz", "widthFz", "boundDz", "unionB", "criticalValuesZ", "preBz", "unionAz", "unionAhz", "selectedMapZ", "leafZ", "startZ", "finishZ", "visitsZ", "Zc", "Yc", "gz0", "wadNorm", "galoisErrorFunction", "absChiY", "minVisits"], [["Z", "Y", "gz", "Dz", "B"], ["gz", "B", "Az", "Ahz", "dz"], ["Az", "Ahz", "n", "Fz"], ["n", "chiY", "numB"], ["gz", "B", "unionB", "criticalValuesZ", "preBz", "Az", "unionAz"], ["gz", "Ahz", "Az", "unionAhz", "unionB", "selectedMapZ", "dz"], ["Fz", "leafZ", "startZ", "Ahz"], ["Fz", "leafZ", "finishZ", "Az"], ["Fz", "leafZ", "Az", "visitsZ", "n"], ["Fz", "leafZ", "startZ"], ["Z", "Y", "Zc", "Yc", "unionAz", "unionB", "gz", "gz0"], ["Yc", "Wcan", "wadNorm", "dz", "n", "constDz", "boundDz"], ["absChiY", "chiY", "constDz", "galoisErrorFunction", "numB", "Dz", "minVisits", "n"]]⟩,
  ⟨"theorem_statement", "prose:theorem_statement", "theorem_statement", ["X", "Y", "g", "D", "B", "A", "Ah", "d", "n", "F", "Wcan", "chiY", "numB", "constD", "widthF", "boundD", "unionB", "criticalValues", "preB", "unionA", "unionAh", "selectedMap", "leaf", "start", "finish", "visits", "Xc", "Yc", "g0", "wadNorm", "errorFunction", "absChiY", "minVisits"], [["X", "Y", "g", "D", "B"], ["g", "B", "A", "Ah", "d"], ["A", "Ah", "n", "F"], ["n", "chiY", "numB"], ["g", "B", "unionB", "criticalValues", "preB", "A", "unionA"], ["g", "Ah", "A", "unionAh", "unionB", "selectedMap", "d"], ["F", "leaf", "start", "Ah"], ["F", "leaf", "finish", "A"], ["F", "leaf", "A", "visits", "n"], ["F", "leaf", "start"], ["X", "Y", "Xc", "Yc", "unionA", "unionB", "g", "g0"], ["Yc", "Wcan", "wadNorm", "d", "n", "constD", "boundD"], ["absChiY", "chiY", "constD", "errorFunction", "numB", "D", "minVisits", "n"]]⟩,
  ⟨"leaf_binders", "prose:leaf_binders", "leaf_binders", ["F", "leaf", "Ah", "A", "start", "finish", "n", "visits"], [["F", "leaf", "Ah", "A", "start", "finish", "n"], ["leaf", "A", "visits"]]⟩,
  ⟨"route_prefix", "prose:route_prefix", "route_prefix", ["S", "R", "Ccut", "kLemma", "prefix", "later", "earlier", "parallelClass", "delta", "rtC"], [["S", "R", "Ccut", "kLemma", "prefix", "later", "earlier"], ["prefix", "later", "earlier", "parallelClass", "delta"]]⟩,
  ⟨"work_backwards_statement", "prose:work_backwards_statement", "work_backwards_statement", ["X", "A", "C", "C1", "C2", "rtC", "rtC1", "rtC2", "kLemma", "delta", "Q12"], [["X", "A", "C", "C1", "C2"], ["rtC1", "rtC2"], ["rtC", "rtC1"], ["kLemma", "delta", "Q12"], ["A", "C1", "C2", "rtC1", "kLemma", "Q12"]]⟩,
  ⟨"trim", "prose:trim", "trim", ["F", "A", "Ah", "leaf", "trimLeaf", "n", "Ft", "widthF", "trimWidth"], [["F", "A", "Ah", "leaf", "n"], ["F", "leaf", "trimLeaf", "Ft"], ["F", "Ft", "widthF", "trimWidth"]]⟩,
  ⟨"route_partition", "prose:route_partition", "route_partition", ["Ft", "p", "Fp", "muP", "A", "numRoutes"], [["Ft", "p", "Fp", "A"], ["Fp", "muP"], ["Ft", "A", "numRoutes"]]⟩,
  ⟨"buffer_loss", "prose:buffer_loss", "buffer_loss", ["Fp", "leftP", "rightP", "FtP", "numRoutes", "loss", "constGaloisD", "bufferWidth", "Fret"], [["Fp", "leftP", "rightP", "FtP"], ["numRoutes", "loss", "constGaloisD"], ["bufferWidth", "Fret", "FtP"]]⟩,
  ⟨"deck_overlap", "prose:deck_overlap", "deck_overlap", ["g", "sigma", "sigma0", "p", "q", "sigmaP", "Qp", "Qq", "sigmaQp", "classSigma", "classQ", "deck", "Xc"], [["g", "sigma", "sigma0"], ["Qp", "Qq", "sigmaQp", "classSigma", "classQ"], ["sigma", "p", "sigmaP"], ["deck", "sigma", "Xc", "classSigma", "classQ"]]⟩,
  ⟨"choose_triple", "prose:choose_triple", "choose_triple", ["l1", "l2", "l3", "l4", "callC", "callC1", "callC2", "callDelta", "callRect", "sigmaP", "q"], [["l1", "l2", "l3", "l4", "callC", "callC1", "callC2", "sigmaP", "q"], ["callC", "callC1", "callC2", "callDelta", "callRect"]]⟩,
  ⟨"inject_canonical", "prose:inject_canonical", "inject_canonical", ["g0", "QtP", "canonicalRect", "Wcan"], [["g0"], ["g0", "QtP", "canonicalRect", "Wcan"]]⟩,
  ⟨"metric_length", "prose:metric_length", "metric_length", ["g0", "rhoY", "rhoX", "QtP", "n", "rhoLength", "rhoAll", "rectSupport", "Fret", "Qp"], [["g0", "rhoY", "rhoX", "QtP", "n"], ["rhoX", "QtP", "n", "rhoLength"], ["g0", "rhoY", "rhoAll", "Qp", "rhoX", "rectSupport", "Fret"]]⟩,
  ⟨"same_orientation", "prose:same_orientation", "same_orientation", ["g0", "QtP", "QtQ", "sigma", "p", "q", "sigmaP"], [["g0", "QtP", "QtQ", "sigma", "p", "q", "sigmaP"]]⟩,
  ⟨"deck_count", "prose:deck_count", "deck_count", ["g", "Ah", "d", "p", "q", "rectUnion", "mult", "relation", "deck", "targetPoint", "rectSupport", "selectedMap"], [["g", "Ah", "d", "p", "q", "rectUnion"], ["d", "rectUnion", "mult"], ["relation", "deck", "p", "q", "targetPoint", "rectSupport", "selectedMap", "d"]]⟩,
  ⟨"area", "prose:area", "area", ["g0", "rectUnion", "rhoX", "Wcan", "mult", "areaX", "d", "WcanAll", "wadAllNorm", "wadNorm", "rectSupport"], [["g0", "rectUnion", "rhoX", "Wcan", "mult", "d"], ["WcanAll", "wadAllNorm", "Wcan", "wadNorm"], ["rhoX", "rectSupport"]]⟩,
  ⟨"length_area", "prose:length_area", "length_area", ["Fret", "rhoX", "rhoLength", "areaX", "n", "Wcan", "d", "loss", "constGaloisD", "boundGaloisD", "F", "widthRet", "widthF", "trimWidth", "constD", "boundD", "D", "galoisErrorFunction", "errorFunction", "absChiY", "numB"], [["Fret", "rhoX", "rhoLength", "areaX", "n"], ["n", "Wcan", "d", "loss", "constGaloisD"], ["Fret", "loss", "F", "widthRet", "widthF", "trimWidth"], ["constGaloisD", "boundGaloisD", "constD", "boundD", "D", "galoisErrorFunction", "errorFunction", "absChiY", "numB"]]⟩,
  ⟨"lift_compacts", "prose:lift_compacts", "lift_compacts", ["h", "g", "gz", "B", "A", "Ah", "Az", "Ahz", "unionB", "unionAz", "unionAhz", "preBz", "criticalValuesZ"], [["h", "g", "gz", "B", "A", "Ah", "Az", "Ahz"], ["criticalValuesZ", "unionB", "gz", "preBz", "Az", "Ahz", "unionAz", "unionAhz"]]⟩,
  ⟨"lift_foliation", "prose:lift_foliation", "lift_foliation", ["h", "F", "Fz", "lift", "restriction", "Az", "Ahz", "n", "FhatPrinted", "liftLeaf"], [["F", "Fz"], ["h", "F", "Fz", "lift", "restriction"], ["Fz", "Az", "Ahz", "n"], ["FhatPrinted", "F", "liftLeaf"]]⟩,
  ⟨"lift_degree_width", "prose:lift_degree_width", "lift_degree_width", ["h", "g", "gz", "m", "d", "dz", "Ah", "Ahz", "F", "Fz", "widthF", "widthFz", "selectedMap", "selectedMapZ", "unionAh", "unionAhz", "unionB"], [["h", "g", "gz", "m", "d", "dz", "Ah", "Ahz"], ["h", "m", "F", "Fz", "widthF", "widthFz"], ["selectedMap", "selectedMapZ", "unionAh", "unionAhz", "unionB", "d", "dz"]]⟩,
  ⟨"divide", "prose:divide", "divide", ["widthFz", "widthF", "m", "n", "d", "dz", "D", "Dz", "factD", "constZ", "constD", "boundZ", "boundD", "wadNorm", "chiY", "numB", "constDz", "boundDz", "galoisErrorFunction", "errorFunction", "absChiY"], [["widthFz", "widthF", "m", "n", "d", "dz", "boundDz"], ["m", "D", "Dz", "factD", "constZ", "constD", "constDz", "galoisErrorFunction", "errorFunction", "absChiY", "numB"], ["boundZ", "boundD", "dz", "d", "n", "wadNorm", "constZ", "constD", "chiY", "numB", "D"], ["constDz", "galoisErrorFunction", "absChiY", "numB", "Dz", "constZ", "factD", "constD", "errorFunction", "D", "chiY"], ["boundDz", "dz", "n", "wadNorm", "constDz", "boundZ"]]⟩,
  ⟨"kl09_four_buffers", "occ:81A05C29BFB24C0E0D9FD994", "kl09_four_buffers", ["X", "Mkl", "halfM", "harmP", "harmQ", "harmWidthP", "harmWidthQ", "harmPL", "harmPR", "harmQL", "harmQR", "klLeaf1", "klLeaf2", "klLeaf3", "klLeaf4"], [["Mkl", "halfM"], ["X", "harmP", "harmQ", "harmWidthP", "harmWidthQ", "Mkl"], ["harmP", "harmPL", "harmPR", "halfM"], ["harmQ", "harmQL", "harmQR", "halfM"]]⟩
]

def wandererAtoms : List AtomicRow := [
  ⟨"occ:BA9E5AF2C41990FE249A7FB7", 0, 2344, 2344, 84, ["cite:DED9A6F81117B70548D2AF87"], ["qa_context"]⟩,
  ⟨"occ:537AA405009C55FE0B1B3DBE", 0, 2370, 2370, 80, ["cite:DED9A6F81117B70548D2AF87"], ["route_def_C", "route_def_C1", "route_def_C2"]⟩,
  ⟨"occ:808461F2B90A43B35EAB1FE2", 0, 2390, 2390, 110, ["cite:DED9A6F81117B70548D2AF87"], ["good_trim"]⟩,
  ⟨"occ:085B42F69F56264E37BDB8F1", 0, 2391, 2391, 471, ["cite:DED9A6F81117B70548D2AF87"], ["little_rectangles"]⟩,
  ⟨"occ:81A05C29BFB24C0E0D9FD994", 0, 2393, 2393, 196, ["cite:DED9A6F81117B70548D2AF87"], ["kl09_four_buffers", "four_buffers"]⟩,
  ⟨"occ:3B8BF01C5ABC756D943CD048", 0, 2393, 2393, 465, ["def:280043528B9DE1A853DF62F8"], ["work_backwards"]⟩,
  ⟨"occ:6C5E85B8826816D94488D11D", 0, 2406, 2406, 43, ["cite:DED9A6F81117B70548D2AF87"], ["galois_refinement"]⟩,
  ⟨"occ:3041C913B2545087741E7814", 0, 2406, 2406, 396, ["def:B92BADD6C886D983E289A5DC"], ["galois_case_reuse"]⟩
]

def wandererProse : List ProseRow := [
  ⟨"prose:theorem_statement", "2347–2368", "D.1 input and conclusion", ["theorem_statement"]⟩,
  ⟨"prose:leaf_binders", "2350–2364", "universal leaf conditions", ["leaf_binders"]⟩,
  ⟨"prose:route_prefix", "2370–2388", "KL route and δ construction with relative homotopy data", ["route_prefix"]⟩,
  ⟨"prose:work_backwards_statement", "2372–2388", "D.3 universal statement and omitted proof", ["work_backwards_statement"]⟩,
  ⟨"prose:trim", "2390", "trim to height n and width monotonicity", ["trim"]⟩,
  ⟨"prose:route_partition", "2390–2391", "partition, order, transverse measure and finite route census", ["route_partition"]⟩,
  ⟨"prose:buffer_loss", "2391", "two buffers and additive error", ["buffer_loss"]⟩,
  ⟨"prose:deck_overlap", "2392–2393", "deck action and oriented-class comparison", ["deck_overlap"]⟩,
  ⟨"prose:choose_triple", "2393", "select and label three of four leaves", ["choose_triple"]⟩,
  ⟨"prose:inject_canonical", "2394–2395", "injective restriction to target canonical rectangle", ["inject_canonical"]⟩,
  ⟨"prose:metric_length", "2394–2395", "canonical metric pullback, length lower bound", ["metric_length"]⟩,
  ⟨"prose:same_orientation", "2395", "intersecting images with matched orientation", ["same_orientation"]⟩,
  ⟨"prose:deck_count", "2396–2404", "equivalence and multiplicity bound", ["deck_count"]⟩,
  ⟨"prose:area", "2396–2404", "area of pullback metric", ["area"]⟩,
  ⟨"prose:length_area", "2396–2404", "extremal-length step and error addition", ["length_area"]⟩,
  ⟨"prose:lift_compacts", "2406–2410", "non-Galois inverse compact families", ["lift_compacts"]⟩,
  ⟨"prose:lift_foliation", "2406–2410", "non-Galois pullback foliation and separate restriction sorts", ["lift_foliation"]⟩,
  ⟨"prose:lift_degree_width", "2406–2410", "width and selected-fiber scaling", ["lift_degree_width"]⟩,
  ⟨"prose:divide", "2406–2410", "finish non-Galois reduction by degree division", ["divide"]⟩
]

def wandererConstructors : List ConstructorSig := [
  ⟨"declared_X", [], (.surface .x)⟩,
  ⟨"declared_Y", [], (.surface .y)⟩,
  ⟨"declared_g", [(.surface .x), (.surface .y)], (.map .x .y)⟩,
  ⟨"degree_xy", [(.map .x .y)], .nat⟩,
  ⟨"declared_B", [(.surface .y)], (.compactFamily .y)⟩,
  ⟨"union_y", [(.compactFamily .y)], (.pointSet .y)⟩,
  ⟨"criticalValues_xy", [(.map .x .y)], (.pointSet .y)⟩,
  ⟨"preimage_xy", [(.map .x .y), (.pointSet .y)], (.pointSet .x)⟩,
  ⟨"components_x", [(.pointSet .x)], (.compactFamily .x)⟩,
  ⟨"union_x", [(.compactFamily .x)], (.pointSet .x)⟩,
  ⟨"declared_Ah", [(.compactFamily .x)], (.compactFamily .x)⟩,
  ⟨"restrict_xy", [(.map .x .y), (.pointSet .x), (.pointSet .y)], (.restrictedMap .x .y)⟩,
  ⟨"declared_d", [(.restrictedMap .x .y)], .nat⟩,
  ⟨"declared_n", [], .nat⟩,
  ⟨"declared_F", [(.surface .x)], (.foliation .x)⟩,
  ⟨"leaf_x", [(.foliation .x)], (.path .x)⟩,
  ⟨"initial_component_x", [(.path .x), (.compactFamily .x)], (.compact .x)⟩,
  ⟨"terminal_component_x", [(.path .x), (.compactFamily .x)], (.compact .x)⟩,
  ⟨"distinct_intermediate_visits_x", [(.path .x), (.compactFamily .x), (.compact .x), (.compact .x)], .nat⟩,
  ⟨"complement_x", [(.surface .x), (.pointSet .x)], (.surface .xc)⟩,
  ⟨"complement_y", [(.surface .y), (.pointSet .y)], (.surface .yc)⟩,
  ⟨"cover_on_complements_xy", [(.map .x .y), (.surface .xc), (.surface .yc)], (.map .xc .yc)⟩,
  ⟨"canonical_hv_yc", [(.surface .yc)], (.wad .yc)⟩,
  ⟨"canonical_all_yc", [(.surface .yc)], (.wad .yc)⟩,
  ⟨"wad_norm_yc", [(.wad .yc)], .scalar⟩,
  ⟨"euler_y", [(.surface .y)], .integer⟩,
  ⟨"card_compact_family_y", [(.compactFamily .y)], .nat⟩,
  ⟨"topology_error", [.errorFunction, .nat, .nat, .nat], .scalar⟩,
  ⟨"foliation_width_x", [(.foliation .x)], .scalar⟩,
  ⟨"wanderers_bound", [.nat, .nat, .scalar, .scalar], .scalar⟩,
  ⟨"good_path_x", [(.surface .x), (.compactFamily .x)], (.path .x)⟩,
  ⟨"cut_base_cut", [(.surface .x), (.compactFamily .x), (.path .x)], (.surface .cut)⟩,
  ⟨"remaining_archipelago_cut", [(.surface .cut), (.compactFamily .x)], (.compactFamily .cut)⟩,
  ⟨"path_in_base_cut_cut", [(.path .x), (.surface .cut)], (.path .cut)⟩,
  ⟨"route_with_base_cut", [(.surface .cut), (.compactFamily .cut), (.path .cut), (.path .x)], (.route .x)⟩,
  ⟨"cut_base_cut1", [(.surface .x), (.compactFamily .x), (.path .x)], (.surface .cut1)⟩,
  ⟨"remaining_archipelago_cut1", [(.surface .cut1), (.compactFamily .x)], (.compactFamily .cut1)⟩,
  ⟨"path_in_base_cut_cut1", [(.path .x), (.surface .cut1)], (.path .cut1)⟩,
  ⟨"route_with_base_cut1", [(.surface .cut1), (.compactFamily .cut1), (.path .cut1), (.path .x)], (.route .x)⟩,
  ⟨"cut_base_cut2", [(.surface .x), (.compactFamily .x), (.path .x)], (.surface .cut2)⟩,
  ⟨"remaining_archipelago_cut2", [(.surface .cut2), (.compactFamily .x)], (.compactFamily .cut2)⟩,
  ⟨"path_in_base_cut_cut2", [(.path .x), (.surface .cut2)], (.path .cut2)⟩,
  ⟨"route_with_base_cut2", [(.surface .cut2), (.compactFamily .cut2), (.path .cut2), (.path .x)], (.route .x)⟩,
  ⟨"route_index_lemma", [(.route .x), (.route .x), (.route .x)], .nat⟩,
  ⟨"first_hit_prefix_cut", [(.path .cut), (.compactFamily .cut), .nat], (.path .cut)⟩,
  ⟨"unvisited_archipelago_cut", [(.compactFamily .cut), (.path .cut), .nat], (.compactFamily .cut)⟩,
  ⟨"visited_archipelago_cut", [(.compactFamily .cut), (.path .cut), .nat], (.compactFamily .cut)⟩,
  ⟨"relative_parallel_class_cut", [(.path .cut), (.surface .cut), (.compactFamily .cut), (.compactFamily .cut)], (.pathClass .cut)⟩,
  ⟨"terminal_segment_xc", [(.path .x), (.compactFamily .x), (.surface .xc), .nat], (.path .xc)⟩,
  ⟨"between_paths_xc", [(.path .x), (.path .x), (.compactFamily .x), (.surface .xc), .nat], (.rectangle .xc)⟩,
  ⟨"trim_at_nth_visit", [(.path .x), (.compactFamily .x), .nat], (.path .x)⟩,
  ⟨"trim_foliation", [(.foliation .x), (.compactFamily .x), .nat], (.foliation .x)⟩,
  ⟨"cut_base_cutTrim", [(.surface .x), (.compactFamily .x), (.path .x)], (.surface .cutTrim)⟩,
  ⟨"remaining_archipelago_cutTrim", [(.surface .cutTrim), (.compactFamily .x)], (.compactFamily .cutTrim)⟩,
  ⟨"path_in_base_cut_cutTrim", [(.path .x), (.surface .cutTrim)], (.path .cutTrim)⟩,
  ⟨"attained_route_x", [(.foliation .x), (.compactFamily .x), .nat], (.route .x)⟩,
  ⟨"route_index_galois", [(.route .x), (.route .x), .nat], .nat⟩,
  ⟨"route_fiber_x", [(.foliation .x), (.route .x), (.compactFamily .x)], (.foliation .x)⟩,
  ⟨"width_measure_x", [(.foliation .x)], (.measure .x)⟩,
  ⟨"four_literal", [], .scalar⟩,
  ⟨"buffer_left_x", [(.foliation .x), .scalar], (.foliation .x)⟩,
  ⟨"buffer_right_x", [(.foliation .x), .scalar], (.foliation .x)⟩,
  ⟨"remove_buffers_x", [(.foliation .x), (.foliation .x), (.foliation .x)], (.foliation .x)⟩,
  ⟨"little_rectangle_xc", [(.foliation .x), (.surface .xc), (.compactFamily .x), .nat], (.rectangle .xc)⟩,
  ⟨"all_buffer_retained_fibers_x", [(.foliation .x), (.compactFamily .x), .scalar], (.foliation .x)⟩,
  ⟨"deck_group_xy", [(.map .x .y)], (.deckGroup .x .y)⟩,
  ⟨"deck_witness_xy", [(.deckGroup .x .y), (.rectangle .xc), (.rectangle .xc)], (.map .x .x)⟩,
  ⟨"deck_on_complement_x", [(.map .x .x), (.surface .xc)], (.map .xc .xc)⟩,
  ⟨"deck_route_x", [(.map .x .x), (.route .x)], (.route .x)⟩,
  ⟨"deck_foliation_x", [(.map .x .x), (.foliation .x)], (.foliation .x)⟩,
  ⟨"deck_rectangle_xc", [(.map .xc .xc), (.rectangle .xc)], (.rectangle .xc)⟩,
  ⟨"oriented_rectangle_class_xc", [(.rectangle .xc), (.surface .xc)], (.pathClass .xc)⟩,
  ⟨"buffer_leaf_x", [(.foliation .x)], (.path .x)⟩,
  ⟨"selected_other_leaf", [(.path .x), (.path .x), (.path .x), (.path .x), .nat], (.path .x)⟩,
  ⟨"selected_first_bounding_leaf", [(.path .x), (.path .x), (.path .x), (.path .x), .nat], (.path .x)⟩,
  ⟨"selected_second_bounding_leaf", [(.path .x), (.path .x), (.path .x), (.path .x), .nat], (.path .x)⟩,
  ⟨"route_of_selected_good_path_x", [(.path .x), (.compactFamily .x)], (.route .x)⟩,
  ⟨"corresponding_canonical_rectangle_yc", [(.map .xc .yc), (.rectangle .xc), (.wad .yc)], (.rectangle .yc)⟩,
  ⟨"canonical_metric_yc", [(.surface .yc), (.wad .yc)], (.metric .yc)⟩,
  ⟨"pullback_metric_on_rectangles", [(.map .xc .yc), (.metric .yc), (.foliation .x), (.compactFamily .x)], (.metric .xc)⟩,
  ⟨"retained_rectangle_family", [(.foliation .x), (.surface .xc), (.compactFamily .x), .nat, .scalar], (.rectangleFamily .xc)⟩,
  ⟨"union_rectangles_xc", [(.rectangleFamily .xc)], (.pointSet .xc)⟩,
  ⟨"restrict_metric_xc", [(.metric .xc), (.pointSet .xc)], (.metric .xc)⟩,
  ⟨"retained_leaf_length_lower_bound", [(.metric .xc), (.foliation .x), (.rectangleFamily .xc), .nat], .scalar⟩,
  ⟨"point_yc", [(.surface .yc)], (.point .yc)⟩,
  ⟨"fiber_multiplicity_xyc", [(.map .xc .yc), (.pointSet .xc), (.point .yc)], .nat⟩,
  ⟨"area_restricted_metric_xc", [(.metric .xc), (.pointSet .xc)], .scalar⟩,
  ⟨"deck_route_relation_x", [(.deckGroup .x .y), (.foliation .x), (.compactFamily .x)], (.routeRelation .x)⟩,
  ⟨"route_count_x", [(.foliation .x), (.compactFamily .x)], .nat⟩,
  ⟨"discarded_width_x", [(.foliation .x), (.foliation .x)], .scalar⟩,
  ⟨"galois_refinement_surface", [(.map .x .y)], (.surface .z)⟩,
  ⟨"galois_refinement_map", [(.surface .z), (.map .x .y)], (.map .z .x)⟩,
  ⟨"compose_zxy", [(.map .z .x), (.map .x .y)], (.map .z .y)⟩,
  ⟨"degree_zy", [(.map .z .y)], .nat⟩,
  ⟨"degree_zx", [(.map .z .x)], .nat⟩,
  ⟨"factorial", [.nat], .nat⟩,
  ⟨"preimage_zy", [(.map .z .y), (.pointSet .y)], (.pointSet .z)⟩,
  ⟨"criticalValues_zy", [(.map .z .y)], (.pointSet .y)⟩,
  ⟨"components_z", [(.pointSet .z)], (.compactFamily .z)⟩,
  ⟨"refined_selected_components_z", [(.map .z .x), (.compactFamily .x), (.compactFamily .z)], (.compactFamily .z)⟩,
  ⟨"union_z", [(.compactFamily .z)], (.pointSet .z)⟩,
  ⟨"restrict_zy", [(.map .z .y), (.pointSet .z), (.pointSet .y)], (.restrictedMap .z .y)⟩,
  ⟨"complement_z", [(.surface .z), (.pointSet .z)], (.surface .zc)⟩,
  ⟨"cover_on_complements_zy", [(.map .z .y), (.surface .zc), (.surface .yc)], (.map .zc .yc)⟩,
  ⟨"unresolved_notation_Fhat", [(.foliation .x)], (.foliation .x)⟩,
  ⟨"fiber_product_parameterized_zx", [(.map .z .x), (.path .x)], (.parameterizedLift .z .x)⟩,
  ⟨"all_trace_contained_proper_paths_zx", [(.map .z .x), (.path .x)], (.geometricRestriction .z .x)⟩,
  ⟨"foliation_from_parameterized_lifts_z", [(.map .z .x), (.foliation .x), (.parameterizedLift .z .x)], (.foliation .z)⟩,
  ⟨"multiply_degrees", [.nat, .nat], .nat⟩,
  ⟨"foliation_width_z", [(.foliation .z)], .scalar⟩,
  ⟨"leaf_z", [(.foliation .z)], (.path .z)⟩,
  ⟨"initial_component_z", [(.path .z), (.compactFamily .z)], (.compact .z)⟩,
  ⟨"terminal_component_z", [(.path .z), (.compactFamily .z)], (.compact .z)⟩,
  ⟨"distinct_intermediate_visits_z", [(.path .z), (.compactFamily .z), (.compact .z), (.compact .z)], .nat⟩,
  ⟨"topology_budget_function", [], .errorFunction⟩,
  ⟨"absolute_euler", [.integer], .nat⟩,
  ⟨"predecessor_nat", [.nat], .nat⟩,
  ⟨"twice_degree", [.nat], .nat⟩,
  ⟨"galois_budget_function", [], .errorFunction⟩,
  ⟨"kl_threshold", [], .scalar⟩,
  ⟨"half_scalar", [.scalar], .scalar⟩,
  ⟨"harmonic_realization_x", [(.foliation .x), (.surface .x)], (.harmonicRectangle .x)⟩,
  ⟨"harmonic_left_buffer_x", [(.harmonicRectangle .x), .scalar], (.harmonicRectangle .x)⟩,
  ⟨"harmonic_right_buffer_x", [(.harmonicRectangle .x), .scalar], (.harmonicRectangle .x)⟩,
  ⟨"harmonic_vertical_leaf_x", [(.harmonicRectangle .x)], (.path .x)⟩,
  ⟨"harmonic_rectangle_width_x", [(.harmonicRectangle .x)], .scalar⟩
]

def wandererDerivations : List Derivation := [
  ⟨"X", "declared_X", "declared", []⟩,
  ⟨"Y", "declared_Y", "declared", []⟩,
  ⟨"g", "declared_g", "declared", ["X", "Y"]⟩,
  ⟨"D", "degree_xy", "definition", ["g"]⟩,
  ⟨"B", "declared_B", "declared", ["Y"]⟩,
  ⟨"unionB", "union_y", "definition", ["B"]⟩,
  ⟨"criticalValues", "criticalValues_xy", "definition", ["g"]⟩,
  ⟨"preB", "preimage_xy", "definition", ["g", "unionB"]⟩,
  ⟨"A", "components_x", "definition", ["preB"]⟩,
  ⟨"unionA", "union_x", "definition", ["A"]⟩,
  ⟨"Ah", "declared_Ah", "declared", ["A"]⟩,
  ⟨"unionAh", "union_x", "definition", ["Ah"]⟩,
  ⟨"selectedMap", "restrict_xy", "definition", ["g", "unionAh", "unionB"]⟩,
  ⟨"d", "declared_d", "declared", ["selectedMap"]⟩,
  ⟨"n", "declared_n", "declared", []⟩,
  ⟨"F", "declared_F", "declared", ["X"]⟩,
  ⟨"leaf", "leaf_x", "universal", ["F"]⟩,
  ⟨"start", "initial_component_x", "definition", ["leaf", "Ah"]⟩,
  ⟨"finish", "terminal_component_x", "definition", ["leaf", "A"]⟩,
  ⟨"visits", "distinct_intermediate_visits_x", "definition", ["leaf", "A", "start", "finish"]⟩,
  ⟨"Xc", "complement_x", "definition", ["X", "unionA"]⟩,
  ⟨"Yc", "complement_y", "definition", ["Y", "unionB"]⟩,
  ⟨"g0", "cover_on_complements_xy", "definition", ["g", "Xc", "Yc"]⟩,
  ⟨"Wcan", "canonical_hv_yc", "definition", ["Yc"]⟩,
  ⟨"WcanAll", "canonical_all_yc", "definition", ["Yc"]⟩,
  ⟨"wadNorm", "wad_norm_yc", "definition", ["Wcan"]⟩,
  ⟨"wadAllNorm", "wad_norm_yc", "definition", ["WcanAll"]⟩,
  ⟨"chiY", "euler_y", "definition", ["Y"]⟩,
  ⟨"numB", "card_compact_family_y", "definition", ["B"]⟩,
  ⟨"widthF", "foliation_width_x", "definition", ["F"]⟩,
  ⟨"C", "good_path_x", "universal", ["X", "A"]⟩,
  ⟨"C1", "good_path_x", "universal", ["X", "A"]⟩,
  ⟨"C2", "good_path_x", "universal", ["X", "A"]⟩,
  ⟨"S", "cut_base_cut", "definition", ["X", "A", "C"]⟩,
  ⟨"R", "remaining_archipelago_cut", "definition", ["S", "A"]⟩,
  ⟨"Ccut", "path_in_base_cut_cut", "definition", ["C", "S"]⟩,
  ⟨"rtC", "route_with_base_cut", "definition", ["S", "R", "Ccut", "C"]⟩,
  ⟨"S1", "cut_base_cut1", "definition", ["X", "A", "C1"]⟩,
  ⟨"R1", "remaining_archipelago_cut1", "definition", ["S1", "A"]⟩,
  ⟨"C1cut", "path_in_base_cut_cut1", "definition", ["C1", "S1"]⟩,
  ⟨"rtC1", "route_with_base_cut1", "definition", ["S1", "R1", "C1cut", "C1"]⟩,
  ⟨"S2", "cut_base_cut2", "definition", ["X", "A", "C2"]⟩,
  ⟨"R2", "remaining_archipelago_cut2", "definition", ["S2", "A"]⟩,
  ⟨"C2cut", "path_in_base_cut_cut2", "definition", ["C2", "S2"]⟩,
  ⟨"rtC2", "route_with_base_cut2", "definition", ["S2", "R2", "C2cut", "C2"]⟩,
  ⟨"kLemma", "route_index_lemma", "universal", ["rtC", "rtC1", "rtC2"]⟩,
  ⟨"prefix", "first_hit_prefix_cut", "definition", ["Ccut", "R", "kLemma"]⟩,
  ⟨"later", "unvisited_archipelago_cut", "definition", ["R", "prefix", "kLemma"]⟩,
  ⟨"earlier", "visited_archipelago_cut", "definition", ["R", "prefix", "kLemma"]⟩,
  ⟨"parallelClass", "relative_parallel_class_cut", "definition", ["prefix", "S", "later", "earlier"]⟩,
  ⟨"delta", "terminal_segment_xc", "definition", ["C", "A", "Xc", "kLemma"]⟩,
  ⟨"Q12", "between_paths_xc", "definition", ["C1", "C2", "A", "Xc", "kLemma"]⟩,
  ⟨"trimLeaf", "trim_at_nth_visit", "definition", ["leaf", "A", "n"]⟩,
  ⟨"Ft", "trim_foliation", "definition", ["F", "A", "n"]⟩,
  ⟨"trimWidth", "foliation_width_x", "definition", ["Ft"]⟩,
  ⟨"trimS", "cut_base_cutTrim", "definition", ["X", "A", "trimLeaf"]⟩,
  ⟨"trimR", "remaining_archipelago_cutTrim", "definition", ["trimS", "A"]⟩,
  ⟨"trimCut", "path_in_base_cut_cutTrim", "definition", ["trimLeaf", "trimS"]⟩,
  ⟨"p", "attained_route_x", "universal", ["Ft", "A", "n"]⟩,
  ⟨"q", "attained_route_x", "universal", ["Ft", "A", "n"]⟩,
  ⟨"k", "route_index_galois", "universal", ["p", "q", "n"]⟩,
  ⟨"Fp", "route_fiber_x", "definition", ["Ft", "p", "A"]⟩,
  ⟨"Fq", "route_fiber_x", "definition", ["Ft", "q", "A"]⟩,
  ⟨"muP", "width_measure_x", "definition", ["Fp"]⟩,
  ⟨"bufferWidth", "four_literal", "definition", []⟩,
  ⟨"leftP", "buffer_left_x", "definition", ["Fp", "bufferWidth"]⟩,
  ⟨"rightP", "buffer_right_x", "definition", ["Fp", "bufferWidth"]⟩,
  ⟨"leftQ", "buffer_left_x", "definition", ["Fq", "bufferWidth"]⟩,
  ⟨"rightQ", "buffer_right_x", "definition", ["Fq", "bufferWidth"]⟩,
  ⟨"FtP", "remove_buffers_x", "definition", ["Fp", "leftP", "rightP"]⟩,
  ⟨"FtQ", "remove_buffers_x", "definition", ["Fq", "leftQ", "rightQ"]⟩,
  ⟨"Qp", "little_rectangle_xc", "definition", ["Fp", "Xc", "A", "k"]⟩,
  ⟨"Qq", "little_rectangle_xc", "definition", ["Fq", "Xc", "A", "k"]⟩,
  ⟨"QtP", "little_rectangle_xc", "definition", ["FtP", "Xc", "A", "k"]⟩,
  ⟨"QtQ", "little_rectangle_xc", "definition", ["FtQ", "Xc", "A", "k"]⟩,
  ⟨"Fret", "all_buffer_retained_fibers_x", "definition", ["Ft", "A", "bufferWidth"]⟩,
  ⟨"widthRet", "foliation_width_x", "definition", ["Fret"]⟩,
  ⟨"deck", "deck_group_xy", "definition", ["g"]⟩,
  ⟨"sigma", "deck_witness_xy", "choice", ["deck", "Qp", "Qq"]⟩,
  ⟨"sigma0", "deck_on_complement_x", "definition", ["sigma", "Xc"]⟩,
  ⟨"sigmaP", "deck_route_x", "definition", ["sigma", "p"]⟩,
  ⟨"sigmaFp", "deck_foliation_x", "definition", ["sigma", "Fp"]⟩,
  ⟨"sigmaLeft", "deck_foliation_x", "definition", ["sigma", "leftP"]⟩,
  ⟨"sigmaRight", "deck_foliation_x", "definition", ["sigma", "rightP"]⟩,
  ⟨"sigmaQp", "deck_rectangle_xc", "definition", ["sigma0", "Qp"]⟩,
  ⟨"classSigma", "oriented_rectangle_class_xc", "definition", ["sigmaQp", "Xc"]⟩,
  ⟨"classQ", "oriented_rectangle_class_xc", "definition", ["Qq", "Xc"]⟩,
  ⟨"l1", "buffer_leaf_x", "choice", ["sigmaLeft"]⟩,
  ⟨"l2", "buffer_leaf_x", "choice", ["sigmaRight"]⟩,
  ⟨"l3", "buffer_leaf_x", "choice", ["leftQ"]⟩,
  ⟨"l4", "buffer_leaf_x", "choice", ["rightQ"]⟩,
  ⟨"callC", "selected_other_leaf", "choice", ["l1", "l2", "l3", "l4", "k"]⟩,
  ⟨"callC1", "selected_first_bounding_leaf", "choice", ["l1", "l2", "l3", "l4", "k"]⟩,
  ⟨"callC2", "selected_second_bounding_leaf", "choice", ["l1", "l2", "l3", "l4", "k"]⟩,
  ⟨"callRt", "route_of_selected_good_path_x", "definition", ["callC", "A"]⟩,
  ⟨"callRt1", "route_of_selected_good_path_x", "definition", ["callC1", "A"]⟩,
  ⟨"callRt2", "route_of_selected_good_path_x", "definition", ["callC2", "A"]⟩,
  ⟨"callDelta", "terminal_segment_xc", "definition", ["callC", "A", "Xc", "k"]⟩,
  ⟨"callRect", "between_paths_xc", "definition", ["callC1", "callC2", "A", "Xc", "k"]⟩,
  ⟨"canonicalRect", "corresponding_canonical_rectangle_yc", "definition", ["g0", "QtP", "Wcan"]⟩,
  ⟨"rhoY", "canonical_metric_yc", "definition", ["Yc", "WcanAll"]⟩,
  ⟨"rhoAll", "pullback_metric_on_rectangles", "definition", ["g0", "rhoY", "Ft", "A"]⟩,
  ⟨"rectUnion", "retained_rectangle_family", "definition", ["Ft", "Xc", "A", "n", "bufferWidth"]⟩,
  ⟨"rectSupport", "union_rectangles_xc", "definition", ["rectUnion"]⟩,
  ⟨"rhoX", "restrict_metric_xc", "definition", ["rhoAll", "rectSupport"]⟩,
  ⟨"rhoLength", "retained_leaf_length_lower_bound", "definition", ["rhoX", "Fret", "rectUnion", "n"]⟩,
  ⟨"targetPoint", "point_yc", "universal", ["Yc"]⟩,
  ⟨"mult", "fiber_multiplicity_xyc", "definition", ["g0", "rectSupport", "targetPoint"]⟩,
  ⟨"areaX", "area_restricted_metric_xc", "definition", ["rhoX", "rectSupport"]⟩,
  ⟨"relation", "deck_route_relation_x", "definition", ["deck", "Ft", "A"]⟩,
  ⟨"numRoutes", "route_count_x", "definition", ["Ft", "A"]⟩,
  ⟨"loss", "discarded_width_x", "definition", ["Ft", "Fret"]⟩,
  ⟨"Z", "galois_refinement_surface", "choice", ["g"]⟩,
  ⟨"h", "galois_refinement_map", "choice", ["Z", "g"]⟩,
  ⟨"gz", "compose_zxy", "definition", ["h", "g"]⟩,
  ⟨"Dz", "degree_zy", "definition", ["gz"]⟩,
  ⟨"m", "degree_zx", "definition", ["h"]⟩,
  ⟨"factD", "factorial", "definition", ["D"]⟩,
  ⟨"preBz", "preimage_zy", "definition", ["gz", "unionB"]⟩,
  ⟨"criticalValuesZ", "criticalValues_zy", "definition", ["gz"]⟩,
  ⟨"Az", "components_z", "definition", ["preBz"]⟩,
  ⟨"Ahz", "refined_selected_components_z", "definition", ["h", "Ah", "Az"]⟩,
  ⟨"unionAz", "union_z", "definition", ["Az"]⟩,
  ⟨"unionAhz", "union_z", "definition", ["Ahz"]⟩,
  ⟨"selectedMapZ", "restrict_zy", "definition", ["gz", "unionAhz", "unionB"]⟩,
  ⟨"Zc", "complement_z", "definition", ["Z", "unionAz"]⟩,
  ⟨"gz0", "cover_on_complements_zy", "definition", ["gz", "Zc", "Yc"]⟩,
  ⟨"FhatPrinted", "unresolved_notation_Fhat", "repair", ["F"]⟩,
  ⟨"liftLeaf", "leaf_x", "universal", ["FhatPrinted"]⟩,
  ⟨"lift", "fiber_product_parameterized_zx", "definition", ["h", "liftLeaf"]⟩,
  ⟨"restriction", "all_trace_contained_proper_paths_zx", "definition", ["h", "liftLeaf"]⟩,
  ⟨"Fz", "foliation_from_parameterized_lifts_z", "definition", ["h", "FhatPrinted", "lift"]⟩,
  ⟨"dz", "multiply_degrees", "definition", ["d", "m"]⟩,
  ⟨"widthFz", "foliation_width_z", "definition", ["Fz"]⟩,
  ⟨"leafZ", "leaf_z", "universal", ["Fz"]⟩,
  ⟨"startZ", "initial_component_z", "definition", ["leafZ", "Ahz"]⟩,
  ⟨"finishZ", "terminal_component_z", "definition", ["leafZ", "Az"]⟩,
  ⟨"visitsZ", "distinct_intermediate_visits_z", "definition", ["leafZ", "Az", "startZ", "finishZ"]⟩,
  ⟨"errorFunction", "topology_budget_function", "choice", []⟩,
  ⟨"absChiY", "absolute_euler", "definition", ["chiY"]⟩,
  ⟨"minVisits", "predecessor_nat", "definition", ["n"]⟩,
  ⟨"twoD", "twice_degree", "definition", ["d"]⟩,
  ⟨"constD", "topology_error", "definition", ["errorFunction", "absChiY", "numB", "D"]⟩,
  ⟨"boundD", "wanderers_bound", "definition", ["d", "n", "wadNorm", "constD"]⟩,
  ⟨"galoisErrorFunction", "galois_budget_function", "choice", []⟩,
  ⟨"constDz", "topology_error", "definition", ["galoisErrorFunction", "absChiY", "numB", "Dz"]⟩,
  ⟨"boundDz", "wanderers_bound", "definition", ["dz", "n", "wadNorm", "constDz"]⟩,
  ⟨"Mkl", "kl_threshold", "choice", []⟩,
  ⟨"halfM", "half_scalar", "definition", ["Mkl"]⟩,
  ⟨"harmP", "harmonic_realization_x", "repair", ["sigmaFp", "X"]⟩,
  ⟨"harmQ", "harmonic_realization_x", "repair", ["Fq", "X"]⟩,
  ⟨"harmPL", "harmonic_left_buffer_x", "definition", ["harmP", "halfM"]⟩,
  ⟨"harmPR", "harmonic_right_buffer_x", "definition", ["harmP", "halfM"]⟩,
  ⟨"harmQL", "harmonic_left_buffer_x", "definition", ["harmQ", "halfM"]⟩,
  ⟨"harmQR", "harmonic_right_buffer_x", "definition", ["harmQ", "halfM"]⟩,
  ⟨"klLeaf1", "harmonic_vertical_leaf_x", "choice", ["harmPL"]⟩,
  ⟨"klLeaf2", "harmonic_vertical_leaf_x", "choice", ["harmPR"]⟩,
  ⟨"klLeaf3", "harmonic_vertical_leaf_x", "choice", ["harmQL"]⟩,
  ⟨"klLeaf4", "harmonic_vertical_leaf_x", "choice", ["harmQR"]⟩,
  ⟨"harmWidthP", "harmonic_rectangle_width_x", "definition", ["harmP"]⟩,
  ⟨"harmWidthQ", "harmonic_rectangle_width_x", "definition", ["harmQ"]⟩,
  ⟨"constZ", "topology_error", "definition", ["galoisErrorFunction", "absChiY", "numB", "factD"]⟩,
  ⟨"boundZ", "wanderers_bound", "definition", ["dz", "n", "wadNorm", "constZ"]⟩,
  ⟨"constGaloisD", "topology_error", "definition", ["galoisErrorFunction", "absChiY", "numB", "D"]⟩,
  ⟨"boundGaloisD", "wanderers_bound", "definition", ["d", "n", "wadNorm", "constGaloisD"]⟩
]

def wandererDefinitionNodes : List DefinitionNode := [
  ⟨"def:EEFD45304E204EA585A28D0F", "native", "thm:wanderers", 0, 2347⟩,
  ⟨"def:B92BADD6C886D983E289A5DC", "native", "eq:wanderers", 0, 2365⟩,
  ⟨"def:280043528B9DE1A853DF62F8", "native", "lem:work-backwards", 0, 2372⟩,
  ⟨"cite:DED9A6F81117B70548D2AF87", "external", "KL:QA", 0, 0⟩,
  ⟨"def:F57645773235C06807226877", "native", "app:wcan", 0, 1916⟩,
  ⟨"def:BEEA1886E33DA8BDD829A026", "native", "app:dynamics", 0, 2060⟩
]

def wandererCallees : List DemandCallee := [
  ⟨"qa_context", .bibliographic, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 Quasi-Additivity Law and Covering Lemma"⟩]⟩,
  ⟨"route_def_C", .definition, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §§2.2–2.3, good paths and routes"⟩]⟩,
  ⟨"route_def_C1", .definition, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §§2.2–2.3, good paths and routes"⟩]⟩,
  ⟨"route_def_C2", .definition, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §§2.2–2.3, good paths and routes"⟩]⟩,
  ⟨"good_trim", .definition, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §2.2, good paths"⟩]⟩,
  ⟨"little_rectangles", .construction, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §2.3 and Lemma 2.11, little rectangles"⟩]⟩,
  ⟨"four_buffers", .analyticDemand, [⟨"cite:DED9A6F81117B70548D2AF87", "KKL Appendix D, 2393: width-four partial-foliation adaptation of KL09 Lemma 2.14"⟩]⟩,
  ⟨"work_backwards", .theoremCall, [⟨"def:280043528B9DE1A853DF62F8", "KKL Lemma D.3"⟩]⟩,
  ⟨"galois_refinement", .theoremCall, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 Proposition 3.1, Galois refinement"⟩]⟩,
  ⟨"galois_case_reuse", .theoremCall, [⟨"def:B92BADD6C886D983E289A5DC", "KKL inequality D.2"⟩, ⟨"def:EEFD45304E204EA585A28D0F", "KKL Theorem D.1, Galois case"⟩]⟩,
  ⟨"theorem_statement", .statement, [⟨"def:EEFD45304E204EA585A28D0F", "KKL Theorem D.1"⟩, ⟨"def:B92BADD6C886D983E289A5DC", "KKL inequality D.2"⟩, ⟨"def:F57645773235C06807226877", "KKL A.2.3, canonical WAD"⟩]⟩,
  ⟨"leaf_binders", .definition, [⟨"def:EEFD45304E204EA585A28D0F", "KKL Theorem D.1, quantified leaf conditions"⟩]⟩,
  ⟨"route_prefix", .definition, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §§2.2–2.3, first-hit prefixes and relative parallelism"⟩]⟩,
  ⟨"work_backwards_statement", .statement, [⟨"def:280043528B9DE1A853DF62F8", "KKL Lemma D.3"⟩]⟩,
  ⟨"trim", .construction, [⟨"", "waves-with-Misha.tex:2390-2390: terminal trimming and extremal-width monotonicity"⟩, ⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §2.2, good paths"⟩]⟩,
  ⟨"route_partition", .analyticDemand, [⟨"", "waves-with-Misha.tex:2390-2391: route partition, order and measure"⟩, ⟨"cite:DED9A6F81117B70548D2AF87", "KL09 §2.3 and Lemma 2.8, route definitions and count"⟩]⟩,
  ⟨"buffer_loss", .analyticDemand, [⟨"", "waves-with-Misha.tex:2391-2391: two side buffers and additive budget"⟩]⟩,
  ⟨"deck_overlap", .construction, [⟨"", "waves-with-Misha.tex:2392-2393: deck action on oriented route classes"⟩]⟩,
  ⟨"choose_triple", .analyticDemand, [⟨"", "waves-with-Misha.tex:2393-2393: selection and labeling of three leaves"⟩, ⟨"def:280043528B9DE1A853DF62F8", "KKL Lemma D.3 hypotheses"⟩, ⟨"cite:DED9A6F81117B70548D2AF87", "KL09 Lemma 2.14, disjoint buffer leaves"⟩]⟩,
  ⟨"inject_canonical", .analyticDemand, [⟨"", "waves-with-Misha.tex:2394-2395: injectivity into corresponding canonical rectangle"⟩, ⟨"def:F57645773235C06807226877", "KKL A.2.3, canonical lamination/WAD"⟩, ⟨"cite:DED9A6F81117B70548D2AF87", "KL09 separation argument, Lemma 2.14"⟩]⟩,
  ⟨"metric_length", .analyticDemand, [⟨"", "waves-with-Misha.tex:2394-2395: pullback canonical metric and length lower bound"⟩, ⟨"def:F57645773235C06807226877", "KKL A.2.3 canonical WAD"⟩]⟩,
  ⟨"same_orientation", .analyticDemand, [⟨"", "waves-with-Misha.tex:2395-2395: same-orientation intersection and deck relation"⟩, ⟨"def:280043528B9DE1A853DF62F8", "KKL Lemma D.3 consequence used in proof"⟩]⟩,
  ⟨"deck_count", .analyticDemand, [⟨"", "waves-with-Misha.tex:2396-2404: route equivalence and multiplicity on retained rectangle union"⟩]⟩,
  ⟨"area", .analyticDemand, [⟨"", "waves-with-Misha.tex:2396-2404: area bound for pulled-back canonical metric"⟩, ⟨"def:F57645773235C06807226877", "KKL A.2.3 canonical WAD"⟩]⟩,
  ⟨"length_area", .analyticDemand, [⟨"", "waves-with-Misha.tex:2396-2404: unprinted extremal-length conclusion and additive buffer cost"⟩, ⟨"def:B92BADD6C886D983E289A5DC", "KKL inequality D.2"⟩]⟩,
  ⟨"lift_compacts", .construction, [⟨"", "waves-with-Misha.tex:2406-2410: refined compact-component families"⟩, ⟨"cite:DED9A6F81117B70548D2AF87", "KL09 Proposition 3.1"⟩]⟩,
  ⟨"lift_foliation", .construction, [⟨"", "waves-with-Misha.tex:2406-2410: lifted foliation and printed notation-repair demand"⟩, ⟨"def:BEEA1886E33DA8BDD829A026", "KKL A.3 pullbacks; keep covering leaf lifts distinct from trace restrictions"⟩]⟩,
  ⟨"lift_degree_width", .analyticDemand, [⟨"", "waves-with-Misha.tex:2406-2410: degree and lifted-width scaling"⟩]⟩,
  ⟨"divide", .analyticDemand, [⟨"", "waves-with-Misha.tex:2406-2410: degree division and topology-budget adjustment"⟩, ⟨"def:B92BADD6C886D983E289A5DC", "KKL inequality D.2"⟩]⟩,
  ⟨"kl09_four_buffers", .theoremCall, [⟨"cite:DED9A6F81117B70548D2AF87", "KL09 Lemma 2.14 p.579: exact harmonic-rectangle signature and existential witnesses"⟩]⟩
]

def wandererSymbolSites : List SymbolSite := [
  ⟨"D1.map:01", "2347–2350", "X", (.surface .x)⟩,
  ⟨"D1.map:02", "2347–2350", "Y", (.surface .y)⟩,
  ⟨"D1.map:03", "2347–2350", "g:X→Y", (.map .x .y)⟩,
  ⟨"D1.map:04", "2347–2350", "X (domain)", (.surface .x)⟩,
  ⟨"D1.map:05", "2347–2350", "Y (codomain)", (.surface .y)⟩,
  ⟨"D1.map:06", "2347–2350", "D", .nat⟩,
  ⟨"D1.compacts:01", "2347–2350", "B", (.compactFamily .y)⟩,
  ⟨"D1.compacts:02", "2347–2350", "Y", (.surface .y)⟩,
  ⟨"D1.compacts:03", "2347–2350", "union B", (.pointSet .y)⟩,
  ⟨"D1.compacts:04", "2347–2350", "critical values of g", (.pointSet .y)⟩,
  ⟨"D1.compacts:05", "2347–2350", "g", (.map .x .y)⟩,
  ⟨"D1.compacts:06", "2347–2350", "A", (.compactFamily .x)⟩,
  ⟨"D1.compacts:07", "2347–2350", "g⁻¹(union B)", (.pointSet .x)⟩,
  ⟨"D1.compacts:08", "2347–2350", "g", (.map .x .y)⟩,
  ⟨"D1.compacts:09", "2347–2350", "B", (.compactFamily .y)⟩,
  ⟨"D1.compacts:10", "2347–2350", "A-hat", (.compactFamily .x)⟩,
  ⟨"D1.compacts:11", "2347–2350", "A", (.compactFamily .x)⟩,
  ⟨"D1.compacts:12", "2347–2350", "g restricted", (.restrictedMap .x .y)⟩,
  ⟨"D1.compacts:13", "2347–2350", "union A-hat", (.pointSet .x)⟩,
  ⟨"D1.compacts:14", "2347–2350", "A-hat", (.compactFamily .x)⟩,
  ⟨"D1.compacts:15", "2347–2350", "union B", (.pointSet .y)⟩,
  ⟨"D1.compacts:16", "2347–2350", "B", (.compactFamily .y)⟩,
  ⟨"D1.compacts:17", "2347–2350", "d", .nat⟩,
  ⟨"D1.foliation:01", "2350–2364", "F", (.foliation .x)⟩,
  ⟨"D1.foliation:02", "2350–2364", "X", (.surface .x)⟩,
  ⟨"D1.foliation:03", "2350–2364", "every leaf", (.path .x)⟩,
  ⟨"D1.foliation:04", "2350–2364", "initial component", (.compact .x)⟩,
  ⟨"D1.foliation:05", "2350–2364", "A-hat", (.compactFamily .x)⟩,
  ⟨"D1.foliation:06", "2350–2364", "terminal component", (.compact .x)⟩,
  ⟨"D1.foliation:07", "2350–2364", "A", (.compactFamily .x)⟩,
  ⟨"D1.foliation:08", "2350–2364", "n−1", .nat⟩,
  ⟨"D1.foliation:09", "2350–2364", "n", .nat⟩,
  ⟨"D1.foliation:10", "2350–2364", "A", (.compactFamily .x)⟩,
  ⟨"D1.foliation:11", "2350–2364", "number of intermediate visits", .nat⟩,
  ⟨"D1.foliation:12", "2350–2364", "A-hat", (.compactFamily .x)⟩,
  ⟨"D1.foliation:13", "2350–2364", "initial component not crossed", (.compact .x)⟩,
  ⟨"D2.inequality:01", "2365–2368", "norm W(F)", .scalar⟩,
  ⟨"D2.inequality:02", "2365–2368", "F", (.foliation .x)⟩,
  ⟨"D2.inequality:03", "2365–2368", "2d", .nat⟩,
  ⟨"D2.inequality:04", "2365–2368", "d", .nat⟩,
  ⟨"D2.inequality:05", "2365–2368", "n", .nat⟩,
  ⟨"D2.inequality:06", "2365–2368", "norm W_can^(h+v)", .scalar⟩,
  ⟨"D2.inequality:07", "2365–2368", "W_can^(h+v)", (.wad .yc)⟩,
  ⟨"D2.inequality:08", "2365–2368", "Y minus union B", (.surface .yc)⟩,
  ⟨"D2.inequality:09", "2365–2368", "Y", (.surface .y)⟩,
  ⟨"D2.inequality:10", "2365–2368", "union B", (.pointSet .y)⟩,
  ⟨"D2.inequality:11", "2365–2368", "B", (.compactFamily .y)⟩,
  ⟨"D2.inequality:12", "2365–2368", "C", .errorFunction⟩,
  ⟨"D2.inequality:13", "2365–2368", "C(|chi(Y)|,|B|,D)", .scalar⟩,
  ⟨"D2.inequality:14", "2365–2368", "|chi(Y)|", .nat⟩,
  ⟨"D2.inequality:15", "2365–2368", "chi(Y)", .integer⟩,
  ⟨"D2.inequality:16", "2365–2368", "Y", (.surface .y)⟩,
  ⟨"D2.inequality:17", "2365–2368", "|B|", .nat⟩,
  ⟨"D2.inequality:18", "2365–2368", "B", (.compactFamily .y)⟩,
  ⟨"D2.inequality:19", "2365–2368", "D", .nat⟩,
  ⟨"D2.inequality:20", "2365–2368", "right-hand side", .scalar⟩,
  ⟨"D3.paths:01", "2370–2378", "C", (.path .x)⟩,
  ⟨"D3.paths:02", "2370–2378", "C1", (.path .x)⟩,
  ⟨"D3.paths:03", "2370–2378", "C2", (.path .x)⟩,
  ⟨"D3.paths:04", "2370–2378", "X", (.surface .x)⟩,
  ⟨"D3.paths:05", "2370–2378", "A", (.compactFamily .x)⟩,
  ⟨"D3.paths:06", "2370–2378", "base-cut for C", (.surface .cut)⟩,
  ⟨"D3.paths:07", "2370–2378", "remaining archipelago for C", (.compactFamily .cut)⟩,
  ⟨"D3.paths:08", "2370–2378", "C in base-cut", (.path .cut)⟩,
  ⟨"D3.paths:09", "2370–2378", "base-cut for C1", (.surface .cut1)⟩,
  ⟨"D3.paths:10", "2370–2378", "remaining archipelago for C1", (.compactFamily .cut1)⟩,
  ⟨"D3.paths:11", "2370–2378", "C1 in base-cut", (.path .cut1)⟩,
  ⟨"D3.paths:12", "2370–2378", "base-cut for C2", (.surface .cut2)⟩,
  ⟨"D3.paths:13", "2370–2378", "remaining archipelago for C2", (.compactFamily .cut2)⟩,
  ⟨"D3.paths:14", "2370–2378", "C2 in base-cut", (.path .cut2)⟩,
  ⟨"D3.routes:01", "2372–2388", "rt(C1)", (.route .x)⟩,
  ⟨"D3.routes:02", "2372–2388", "C1", (.path .x)⟩,
  ⟨"D3.routes:03", "2372–2388", "rt(C2)", (.route .x)⟩,
  ⟨"D3.routes:04", "2372–2388", "C2", (.path .x)⟩,
  ⟨"D3.routes:05", "2372–2388", "rt(C) in height equality", (.route .x)⟩,
  ⟨"D3.routes:06", "2372–2388", "C", (.path .x)⟩,
  ⟨"D3.routes:07", "2372–2388", "rt(C1) in height equality", (.route .x)⟩,
  ⟨"D3.routes:08", "2372–2388", "C1", (.path .x)⟩,
  ⟨"D3.routes:09", "2372–2388", "delta_k(C)", (.path .xc)⟩,
  ⟨"D3.routes:10", "2372–2388", "k", .nat⟩,
  ⟨"D3.routes:11", "2372–2388", "C", (.path .x)⟩,
  ⟨"D3.routes:12", "2372–2388", "Q_k(C1,C2)", (.rectangle .xc)⟩,
  ⟨"D3.routes:13", "2372–2388", "k", .nat⟩,
  ⟨"D3.routes:14", "2372–2388", "C1", (.path .x)⟩,
  ⟨"D3.routes:15", "2372–2388", "C2", (.path .x)⟩,
  ⟨"D3.routes:16", "2372–2388", "rt(C) in conclusion", (.route .x)⟩,
  ⟨"D3.routes:17", "2372–2388", "C", (.path .x)⟩,
  ⟨"D3.routes:18", "2372–2388", "rt(C1) in conclusion", (.route .x)⟩,
  ⟨"D3.routes:19", "2372–2388", "C1", (.path .x)⟩,
  ⟨"D3.route_definition:01", "2370–2388", "kth first-hit prefix", (.path .cut)⟩,
  ⟨"D3.route_definition:02", "2370–2388", "Lambda_k", (.compactFamily .cut)⟩,
  ⟨"D3.route_definition:03", "2370–2388", "Omega_k", (.compactFamily .cut)⟩,
  ⟨"D3.route_definition:04", "2370–2388", "relative parallel class", (.pathClass .cut)⟩,
  ⟨"D3.route_definition:05", "2370–2388", "k", .nat⟩,
  ⟨"Galois.trim:01", "2390", "g", (.map .x .y)⟩,
  ⟨"Galois.trim:02", "2390", "F before trimming", (.foliation .x)⟩,
  ⟨"Galois.trim:03", "2390", "leaf before trimming", (.path .x)⟩,
  ⟨"Galois.trim:04", "2390", "trimmed leaf", (.path .x)⟩,
  ⟨"Galois.trim:05", "2390", "n", .nat⟩,
  ⟨"Galois.trim:06", "2390", "F after trimming (same printed glyph)", (.foliation .x)⟩,
  ⟨"Galois.trim:07", "2390", "trimmed width", .scalar⟩,
  ⟨"Galois.trim:08", "2390", "original F", (.foliation .x)⟩,
  ⟨"Galois.trim:09", "2390", "trimmed leaf base-cut", (.surface .cutTrim)⟩,
  ⟨"Galois.trim:10", "2390", "trimmed leaf remaining compacts", (.compactFamily .cutTrim)⟩,
  ⟨"Galois.trim:11", "2390", "trimmed leaf in base-cut", (.path .cutTrim)⟩,
  ⟨"Galois.trim:12", "2390", "F in partition", (.foliation .x)⟩,
  ⟨"Galois.fibers:01", "2390–2391", "p", (.route .x)⟩,
  ⟨"Galois.fibers:02", "2390–2391", "F_p", (.foliation .x)⟩,
  ⟨"Galois.fibers:03", "2390–2391", "F", (.foliation .x)⟩,
  ⟨"Galois.fibers:04", "2390–2391", "F_p", (.foliation .x)⟩,
  ⟨"Galois.fibers:05", "2390–2391", "F", (.foliation .x)⟩,
  ⟨"Galois.fibers:06", "2390–2391", "extremal-width measure on F_p", (.measure .x)⟩,
  ⟨"Galois.fibers:07", "2390–2391", "4", .scalar⟩,
  ⟨"Galois.fibers:08", "2390–2391", "left buffer p", (.foliation .x)⟩,
  ⟨"Galois.fibers:09", "2390–2391", "right buffer p", (.foliation .x)⟩,
  ⟨"Galois.fibers:10", "2390–2391", "F-tilde_p", (.foliation .x)⟩,
  ⟨"Galois.fibers:11", "2390–2391", "Q-tilde_k(F_p)", (.rectangle .xc)⟩,
  ⟨"Galois.fibers:12", "2390–2391", "k", .nat⟩,
  ⟨"Galois.fibers:13", "2390–2391", "F_p", (.foliation .x)⟩,
  ⟨"Galois.fibers:14", "2390–2391", "retained union of fibers", (.foliation .x)⟩,
  ⟨"Galois.fibers:15", "2390–2391", "route count", .nat⟩,
  ⟨"Galois.fibers:16", "2390–2391", "discarded width", .scalar⟩,
  ⟨"Galois.overlap:01", "2392–2393", "p", (.route .x)⟩,
  ⟨"Galois.overlap:02", "2392–2393", "q", (.route .x)⟩,
  ⟨"Galois.overlap:03", "2392–2393", "sigma", (.map .x .x)⟩,
  ⟨"Galois.overlap:04", "2392–2393", "Deck(X/Y)", (.deckGroup .x .y)⟩,
  ⟨"Galois.overlap:05", "2392–2393", "X", (.surface .x)⟩,
  ⟨"Galois.overlap:06", "2392–2393", "Y", (.surface .y)⟩,
  ⟨"Galois.overlap:07", "2392–2393", "sigma Q_k(F_p)", (.rectangle .xc)⟩,
  ⟨"Galois.overlap:08", "2392–2393", "sigma on complement", (.map .xc .xc)⟩,
  ⟨"Galois.overlap:09", "2392–2393", "Q_k(F_p)", (.rectangle .xc)⟩,
  ⟨"Galois.overlap:10", "2392–2393", "k", .nat⟩,
  ⟨"Galois.overlap:11", "2392–2393", "F_p", (.foliation .x)⟩,
  ⟨"Galois.overlap:12", "2392–2393", "Q_k(F_q)", (.rectangle .xc)⟩,
  ⟨"Galois.overlap:13", "2392–2393", "k", .nat⟩,
  ⟨"Galois.overlap:14", "2392–2393", "F_q", (.foliation .x)⟩,
  ⟨"Galois.overlap:15", "2392–2393", "oriented homotopy class of sigma Q_k", (.pathClass .xc)⟩,
  ⟨"Galois.overlap:16", "2392–2393", "oriented homotopy class of Q_k", (.pathClass .xc)⟩,
  ⟨"Galois.overlap:17", "2392–2393", "X minus union A", (.surface .xc)⟩,
  ⟨"Galois.overlap:18", "2392–2393", "X", (.surface .x)⟩,
  ⟨"Galois.overlap:19", "2392–2393", "union A", (.pointSet .x)⟩,
  ⟨"Galois.overlap:20", "2392–2393", "A", (.compactFamily .x)⟩,
  ⟨"Galois.buffers_and_call:01", "2393", "sigma F_p", (.foliation .x)⟩,
  ⟨"Galois.buffers_and_call:02", "2393", "sigma", (.map .x .x)⟩,
  ⟨"Galois.buffers_and_call:03", "2393", "F_p", (.foliation .x)⟩,
  ⟨"Galois.buffers_and_call:04", "2393", "F_q", (.foliation .x)⟩,
  ⟨"Galois.buffers_and_call:05", "2393", "sigma left buffer", (.foliation .x)⟩,
  ⟨"Galois.buffers_and_call:06", "2393", "sigma right buffer", (.foliation .x)⟩,
  ⟨"Galois.buffers_and_call:07", "2393", "q left buffer", (.foliation .x)⟩,
  ⟨"Galois.buffers_and_call:08", "2393", "q right buffer", (.foliation .x)⟩,
  ⟨"Galois.buffers_and_call:09", "2393", "first chosen leaf", (.path .x)⟩,
  ⟨"Galois.buffers_and_call:10", "2393", "second chosen leaf", (.path .x)⟩,
  ⟨"Galois.buffers_and_call:11", "2393", "third chosen leaf", (.path .x)⟩,
  ⟨"Galois.buffers_and_call:12", "2393", "fourth chosen leaf", (.path .x)⟩,
  ⟨"Galois.buffers_and_call:13", "2393", "C at D.3 invocation", (.path .x)⟩,
  ⟨"Galois.buffers_and_call:14", "2393", "C1 at D.3 invocation", (.path .x)⟩,
  ⟨"Galois.buffers_and_call:15", "2393", "C2 at D.3 invocation", (.path .x)⟩,
  ⟨"Galois.buffers_and_call:16", "2393", "rt(C) at call", (.route .x)⟩,
  ⟨"Galois.buffers_and_call:17", "2393", "rt(C1) at call", (.route .x)⟩,
  ⟨"Galois.buffers_and_call:18", "2393", "rt(C2) at call", (.route .x)⟩,
  ⟨"Galois.buffers_and_call:19", "2393", "delta at call", (.path .xc)⟩,
  ⟨"Galois.buffers_and_call:20", "2393", "little rectangle at call", (.rectangle .xc)⟩,
  ⟨"Galois.buffers_and_call:21", "2393", "sigma p", (.route .x)⟩,
  ⟨"Galois.buffers_and_call:22", "2393", "sigma", (.map .x .x)⟩,
  ⟨"Galois.buffers_and_call:23", "2393", "p", (.route .x)⟩,
  ⟨"Galois.buffers_and_call:24", "2393", "q", (.route .x)⟩,
  ⟨"Galois.inject_length:01", "2394–2395", "Q-tilde_k(F_p)", (.rectangle .xc)⟩,
  ⟨"Galois.inject_length:02", "2394–2395", "k", .nat⟩,
  ⟨"Galois.inject_length:03", "2394–2395", "F_p", (.foliation .x)⟩,
  ⟨"Galois.inject_length:04", "2394–2395", "g on complementary surfaces", (.map .xc .yc)⟩,
  ⟨"Galois.inject_length:05", "2394–2395", "corresponding canonical rectangle", (.rectangle .yc)⟩,
  ⟨"Galois.inject_length:06", "2394–2395", "Y minus union B", (.surface .yc)⟩,
  ⟨"Galois.inject_length:07", "2394–2395", "Y", (.surface .y)⟩,
  ⟨"Galois.inject_length:08", "2394–2395", "B", (.compactFamily .y)⟩,
  ⟨"Galois.inject_length:09", "2394–2395", "canonical metric", (.metric .yc)⟩,
  ⟨"Galois.inject_length:10", "2394–2395", "Q_k(F_p), untruncated", (.rectangle .xc)⟩,
  ⟨"Galois.inject_length:11", "2394–2395", "k", .nat⟩,
  ⟨"Galois.inject_length:12", "2394–2395", "F_p", (.foliation .x)⟩,
  ⟨"Galois.inject_length:13", "2394–2395", "metric on original little rectangles", (.metric .xc)⟩,
  ⟨"Galois.inject_length:14", "2394–2395", "metric on retained support", (.metric .xc)⟩,
  ⟨"Galois.inject_length:15", "2394–2395", "F-tilde_p", (.foliation .x)⟩,
  ⟨"Galois.inject_length:16", "2394–2395", "length of retained leaf", .scalar⟩,
  ⟨"Galois.inject_length:17", "2394–2395", "n", .nat⟩,
  ⟨"Galois.inject_length:18", "2394–2395", "first Q-tilde_k", (.rectangle .xc)⟩,
  ⟨"Galois.inject_length:19", "2394–2395", "second Q-tilde_k", (.rectangle .xc)⟩,
  ⟨"Galois.inject_length:20", "2394–2395", "second retained fiber", (.foliation .x)⟩,
  ⟨"Galois.inject_length:21", "2394–2395", "g", (.map .xc .yc)⟩,
  ⟨"Galois.inject_length:22", "2394–2395", "sigma", (.map .x .x)⟩,
  ⟨"Galois.inject_length:23", "2394–2395", "deck group", (.deckGroup .x .y)⟩,
  ⟨"Galois.count_area:01", "2396–2404", "equivalence relation on routes", (.routeRelation .x)⟩,
  ⟨"Galois.count_area:02", "2396–2404", "d", .nat⟩,
  ⟨"Galois.count_area:03", "2396–2404", "F", (.foliation .x)⟩,
  ⟨"Galois.count_area:04", "2396–2404", "A-hat", (.compactFamily .x)⟩,
  ⟨"Galois.count_area:05", "2396–2404", "g on complementary surfaces", (.map .xc .yc)⟩,
  ⟨"Galois.count_area:06", "2396–2404", "2d", .nat⟩,
  ⟨"Galois.count_area:07", "2396–2404", "d", .nat⟩,
  ⟨"Galois.count_area:08", "2396–2404", "union of Q-tilde_k(F_p)", (.pointSet .xc)⟩,
  ⟨"Galois.count_area:09", "2396–2404", "rectangle family before union", (.rectangleFamily .xc)⟩,
  ⟨"Galois.count_area:10", "2396–2404", "p", (.route .x)⟩,
  ⟨"Galois.count_area:11", "2396–2404", "Q-tilde_k(F_p)", (.rectangle .xc)⟩,
  ⟨"Galois.count_area:12", "2396–2404", "k", .nat⟩,
  ⟨"Galois.count_area:13", "2396–2404", "F_p", (.foliation .x)⟩,
  ⟨"Galois.count_area:14", "2396–2404", "target point", (.point .yc)⟩,
  ⟨"Galois.count_area:15", "2396–2404", "fiber multiplicity", .nat⟩,
  ⟨"Galois.count_area:16", "2396–2404", "area of pullback metric", .scalar⟩,
  ⟨"Galois.count_area:17", "2396–2404", "2d", .nat⟩,
  ⟨"Galois.count_area:18", "2396–2404", "norm W_can", .scalar⟩,
  ⟨"Galois.count_area:19", "2396–2404", "W_can without h+v qualifier", (.wad .yc)⟩,
  ⟨"Galois.count_area:20", "2396–2404", "Y minus union B", (.surface .yc)⟩,
  ⟨"Galois.count_area:21", "2396–2404", "Y", (.surface .y)⟩,
  ⟨"Galois.count_area:22", "2396–2404", "B", (.compactFamily .y)⟩,
  ⟨"Galois.count_area:23", "2396–2404", "retained width", .scalar⟩,
  ⟨"Galois.count_area:24", "2396–2404", "buffer loss", .scalar⟩,
  ⟨"Galois.count_area:25", "2396–2404", "Galois-stage D.2 right-hand side", .scalar⟩,
  ⟨"NonGalois.refinement:01", "2406", "g", (.map .x .y)⟩,
  ⟨"NonGalois.refinement:02", "2406", "h:breve X→X", (.map .z .x)⟩,
  ⟨"NonGalois.refinement:03", "2406", "breve X", (.surface .z)⟩,
  ⟨"NonGalois.refinement:04", "2406", "X", (.surface .x)⟩,
  ⟨"NonGalois.refinement:05", "2406", "breve g", (.map .z .y)⟩,
  ⟨"NonGalois.refinement:06", "2406", "g", (.map .x .y)⟩,
  ⟨"NonGalois.refinement:07", "2406", "h", (.map .z .x)⟩,
  ⟨"NonGalois.refinement:08", "2406", "degree of breve g", .nat⟩,
  ⟨"NonGalois.refinement:09", "2406", "D!", .nat⟩,
  ⟨"NonGalois.refinement:10", "2406", "D", .nat⟩,
  ⟨"NonGalois.inverse_families:01", "2406–2410", "breve A", (.compactFamily .z)⟩,
  ⟨"NonGalois.inverse_families:02", "2406–2410", "h", (.map .z .x)⟩,
  ⟨"NonGalois.inverse_families:03", "2406–2410", "A", (.compactFamily .x)⟩,
  ⟨"NonGalois.inverse_families:04", "2406–2410", "breve A-hat", (.compactFamily .z)⟩,
  ⟨"NonGalois.inverse_families:05", "2406–2410", "h", (.map .z .x)⟩,
  ⟨"NonGalois.inverse_families:06", "2406–2410", "A-hat", (.compactFamily .x)⟩,
  ⟨"NonGalois.inverse_families:07", "2406–2410", "breve F", (.foliation .z)⟩,
  ⟨"NonGalois.inverse_families:08", "2406–2410", "h", (.map .z .x)⟩,
  ⟨"NonGalois.inverse_families:09", "2406–2410", "printed F-hat", (.foliation .x)⟩,
  ⟨"NonGalois.inverse_families:10", "2406–2410", "candidate F", (.foliation .x)⟩,
  ⟨"NonGalois.inverse_families:11", "2406–2410", "arbitrary leaf of printed F-hat", (.path .x)⟩,
  ⟨"NonGalois.inverse_families:12", "2406–2410", "parameterized inverse-image fiber product", (.parameterizedLift .z .x)⟩,
  ⟨"NonGalois.inverse_families:13", "2406–2410", "entire geometric trace restriction", (.geometricRestriction .z .x)⟩,
  ⟨"NonGalois.scale:01", "2406–2410", "W(breve F)", .scalar⟩,
  ⟨"NonGalois.scale:02", "2406–2410", "breve F", (.foliation .z)⟩,
  ⟨"NonGalois.scale:03", "2406–2410", "deg h", .nat⟩,
  ⟨"NonGalois.scale:04", "2406–2410", "h", (.map .z .x)⟩,
  ⟨"NonGalois.scale:05", "2406–2410", "W(F)", .scalar⟩,
  ⟨"NonGalois.scale:06", "2406–2410", "F", (.foliation .x)⟩,
  ⟨"NonGalois.scale:07", "2406–2410", "breve g restricted", (.restrictedMap .z .y)⟩,
  ⟨"NonGalois.scale:08", "2406–2410", "breve A-hat", (.compactFamily .z)⟩,
  ⟨"NonGalois.scale:09", "2406–2410", "selected union", (.pointSet .z)⟩,
  ⟨"NonGalois.scale:10", "2406–2410", "B", (.compactFamily .y)⟩,
  ⟨"NonGalois.scale:11", "2406–2410", "target union", (.pointSet .y)⟩,
  ⟨"NonGalois.scale:12", "2406–2410", "d(deg h)", .nat⟩,
  ⟨"NonGalois.scale:13", "2406–2410", "d", .nat⟩,
  ⟨"NonGalois.scale:14", "2406–2410", "deg h", .nat⟩,
  ⟨"NonGalois.scale:15", "2406–2410", "h", (.map .z .x)⟩,
  ⟨"NonGalois.scale:16", "2406–2410", "breve g for D.2 reuse", (.map .z .y)⟩,
  ⟨"NonGalois.inequality:01", "2406–2410", "norm W(breve F)", .scalar⟩,
  ⟨"NonGalois.inequality:02", "2406–2410", "breve F", (.foliation .z)⟩,
  ⟨"NonGalois.inequality:03", "2406–2410", "d", .nat⟩,
  ⟨"NonGalois.inequality:04", "2406–2410", "deg h", .nat⟩,
  ⟨"NonGalois.inequality:05", "2406–2410", "h", (.map .z .x)⟩,
  ⟨"NonGalois.inequality:06", "2406–2410", "n", .nat⟩,
  ⟨"NonGalois.inequality:07", "2406–2410", "norm W_can^(h+v)", .scalar⟩,
  ⟨"NonGalois.inequality:08", "2406–2410", "W_can^(h+v)", (.wad .yc)⟩,
  ⟨"NonGalois.inequality:09", "2406–2410", "Y minus union B", (.surface .yc)⟩,
  ⟨"NonGalois.inequality:10", "2406–2410", "Y", (.surface .y)⟩,
  ⟨"NonGalois.inequality:11", "2406–2410", "union B", (.pointSet .y)⟩,
  ⟨"NonGalois.inequality:12", "2406–2410", "B", (.compactFamily .y)⟩,
  ⟨"NonGalois.inequality:13", "2406–2410", "C", .errorFunction⟩,
  ⟨"NonGalois.inequality:14", "2406–2410", "C(|chi(Y)|,|B|,D!)", .scalar⟩,
  ⟨"NonGalois.inequality:15", "2406–2410", "|chi(Y)|", .nat⟩,
  ⟨"NonGalois.inequality:16", "2406–2410", "chi(Y)", .integer⟩,
  ⟨"NonGalois.inequality:17", "2406–2410", "Y", (.surface .y)⟩,
  ⟨"NonGalois.inequality:18", "2406–2410", "|B|", .nat⟩,
  ⟨"NonGalois.inequality:19", "2406–2410", "B", (.compactFamily .y)⟩,
  ⟨"NonGalois.inequality:20", "2406–2410", "D!", .nat⟩,
  ⟨"NonGalois.inequality:21", "2406–2410", "D", .nat⟩,
  ⟨"NonGalois.inequality:22", "2406–2410", "right-hand side", .scalar⟩
]

def wandererSymbolBindings : List SymbolBinding := [
  ⟨"D1.map:01", "X"⟩,
  ⟨"D1.map:02", "Y"⟩,
  ⟨"D1.map:03", "g"⟩,
  ⟨"D1.map:04", "X"⟩,
  ⟨"D1.map:05", "Y"⟩,
  ⟨"D1.map:06", "D"⟩,
  ⟨"D1.compacts:01", "B"⟩,
  ⟨"D1.compacts:02", "Y"⟩,
  ⟨"D1.compacts:03", "unionB"⟩,
  ⟨"D1.compacts:04", "criticalValues"⟩,
  ⟨"D1.compacts:05", "g"⟩,
  ⟨"D1.compacts:06", "A"⟩,
  ⟨"D1.compacts:07", "preB"⟩,
  ⟨"D1.compacts:08", "g"⟩,
  ⟨"D1.compacts:09", "B"⟩,
  ⟨"D1.compacts:10", "Ah"⟩,
  ⟨"D1.compacts:11", "A"⟩,
  ⟨"D1.compacts:12", "selectedMap"⟩,
  ⟨"D1.compacts:13", "unionAh"⟩,
  ⟨"D1.compacts:14", "Ah"⟩,
  ⟨"D1.compacts:15", "unionB"⟩,
  ⟨"D1.compacts:16", "B"⟩,
  ⟨"D1.compacts:17", "d"⟩,
  ⟨"D1.foliation:01", "F"⟩,
  ⟨"D1.foliation:02", "X"⟩,
  ⟨"D1.foliation:03", "leaf"⟩,
  ⟨"D1.foliation:04", "start"⟩,
  ⟨"D1.foliation:05", "Ah"⟩,
  ⟨"D1.foliation:06", "finish"⟩,
  ⟨"D1.foliation:07", "A"⟩,
  ⟨"D1.foliation:08", "minVisits"⟩,
  ⟨"D1.foliation:09", "n"⟩,
  ⟨"D1.foliation:10", "A"⟩,
  ⟨"D1.foliation:11", "visits"⟩,
  ⟨"D1.foliation:12", "Ah"⟩,
  ⟨"D1.foliation:13", "start"⟩,
  ⟨"D2.inequality:01", "widthF"⟩,
  ⟨"D2.inequality:02", "F"⟩,
  ⟨"D2.inequality:03", "twoD"⟩,
  ⟨"D2.inequality:04", "d"⟩,
  ⟨"D2.inequality:05", "n"⟩,
  ⟨"D2.inequality:06", "wadNorm"⟩,
  ⟨"D2.inequality:07", "Wcan"⟩,
  ⟨"D2.inequality:08", "Yc"⟩,
  ⟨"D2.inequality:09", "Y"⟩,
  ⟨"D2.inequality:10", "unionB"⟩,
  ⟨"D2.inequality:11", "B"⟩,
  ⟨"D2.inequality:12", "errorFunction"⟩,
  ⟨"D2.inequality:13", "constD"⟩,
  ⟨"D2.inequality:14", "absChiY"⟩,
  ⟨"D2.inequality:15", "chiY"⟩,
  ⟨"D2.inequality:16", "Y"⟩,
  ⟨"D2.inequality:17", "numB"⟩,
  ⟨"D2.inequality:18", "B"⟩,
  ⟨"D2.inequality:19", "D"⟩,
  ⟨"D2.inequality:20", "boundD"⟩,
  ⟨"D3.paths:01", "C"⟩,
  ⟨"D3.paths:02", "C1"⟩,
  ⟨"D3.paths:03", "C2"⟩,
  ⟨"D3.paths:04", "X"⟩,
  ⟨"D3.paths:05", "A"⟩,
  ⟨"D3.paths:06", "S"⟩,
  ⟨"D3.paths:07", "R"⟩,
  ⟨"D3.paths:08", "Ccut"⟩,
  ⟨"D3.paths:09", "S1"⟩,
  ⟨"D3.paths:10", "R1"⟩,
  ⟨"D3.paths:11", "C1cut"⟩,
  ⟨"D3.paths:12", "S2"⟩,
  ⟨"D3.paths:13", "R2"⟩,
  ⟨"D3.paths:14", "C2cut"⟩,
  ⟨"D3.routes:01", "rtC1"⟩,
  ⟨"D3.routes:02", "C1"⟩,
  ⟨"D3.routes:03", "rtC2"⟩,
  ⟨"D3.routes:04", "C2"⟩,
  ⟨"D3.routes:05", "rtC"⟩,
  ⟨"D3.routes:06", "C"⟩,
  ⟨"D3.routes:07", "rtC1"⟩,
  ⟨"D3.routes:08", "C1"⟩,
  ⟨"D3.routes:09", "delta"⟩,
  ⟨"D3.routes:10", "kLemma"⟩,
  ⟨"D3.routes:11", "C"⟩,
  ⟨"D3.routes:12", "Q12"⟩,
  ⟨"D3.routes:13", "kLemma"⟩,
  ⟨"D3.routes:14", "C1"⟩,
  ⟨"D3.routes:15", "C2"⟩,
  ⟨"D3.routes:16", "rtC"⟩,
  ⟨"D3.routes:17", "C"⟩,
  ⟨"D3.routes:18", "rtC1"⟩,
  ⟨"D3.routes:19", "C1"⟩,
  ⟨"D3.route_definition:01", "prefix"⟩,
  ⟨"D3.route_definition:02", "later"⟩,
  ⟨"D3.route_definition:03", "earlier"⟩,
  ⟨"D3.route_definition:04", "parallelClass"⟩,
  ⟨"D3.route_definition:05", "kLemma"⟩,
  ⟨"Galois.trim:01", "g"⟩,
  ⟨"Galois.trim:02", "F"⟩,
  ⟨"Galois.trim:03", "leaf"⟩,
  ⟨"Galois.trim:04", "trimLeaf"⟩,
  ⟨"Galois.trim:05", "n"⟩,
  ⟨"Galois.trim:06", "Ft"⟩,
  ⟨"Galois.trim:07", "trimWidth"⟩,
  ⟨"Galois.trim:08", "F"⟩,
  ⟨"Galois.trim:09", "trimS"⟩,
  ⟨"Galois.trim:10", "trimR"⟩,
  ⟨"Galois.trim:11", "trimCut"⟩,
  ⟨"Galois.trim:12", "Ft"⟩,
  ⟨"Galois.fibers:01", "p"⟩,
  ⟨"Galois.fibers:02", "Fp"⟩,
  ⟨"Galois.fibers:03", "Ft"⟩,
  ⟨"Galois.fibers:04", "Fp"⟩,
  ⟨"Galois.fibers:05", "Ft"⟩,
  ⟨"Galois.fibers:06", "muP"⟩,
  ⟨"Galois.fibers:07", "bufferWidth"⟩,
  ⟨"Galois.fibers:08", "leftP"⟩,
  ⟨"Galois.fibers:09", "rightP"⟩,
  ⟨"Galois.fibers:10", "FtP"⟩,
  ⟨"Galois.fibers:11", "QtP"⟩,
  ⟨"Galois.fibers:12", "k"⟩,
  ⟨"Galois.fibers:13", "Fp"⟩,
  ⟨"Galois.fibers:14", "Fret"⟩,
  ⟨"Galois.fibers:15", "numRoutes"⟩,
  ⟨"Galois.fibers:16", "loss"⟩,
  ⟨"Galois.overlap:01", "p"⟩,
  ⟨"Galois.overlap:02", "q"⟩,
  ⟨"Galois.overlap:03", "sigma"⟩,
  ⟨"Galois.overlap:04", "deck"⟩,
  ⟨"Galois.overlap:05", "X"⟩,
  ⟨"Galois.overlap:06", "Y"⟩,
  ⟨"Galois.overlap:07", "sigmaQp"⟩,
  ⟨"Galois.overlap:08", "sigma0"⟩,
  ⟨"Galois.overlap:09", "Qp"⟩,
  ⟨"Galois.overlap:10", "k"⟩,
  ⟨"Galois.overlap:11", "Fp"⟩,
  ⟨"Galois.overlap:12", "Qq"⟩,
  ⟨"Galois.overlap:13", "k"⟩,
  ⟨"Galois.overlap:14", "Fq"⟩,
  ⟨"Galois.overlap:15", "classSigma"⟩,
  ⟨"Galois.overlap:16", "classQ"⟩,
  ⟨"Galois.overlap:17", "Xc"⟩,
  ⟨"Galois.overlap:18", "X"⟩,
  ⟨"Galois.overlap:19", "unionA"⟩,
  ⟨"Galois.overlap:20", "A"⟩,
  ⟨"Galois.buffers_and_call:01", "sigmaFp"⟩,
  ⟨"Galois.buffers_and_call:02", "sigma"⟩,
  ⟨"Galois.buffers_and_call:03", "Fp"⟩,
  ⟨"Galois.buffers_and_call:04", "Fq"⟩,
  ⟨"Galois.buffers_and_call:05", "sigmaLeft"⟩,
  ⟨"Galois.buffers_and_call:06", "sigmaRight"⟩,
  ⟨"Galois.buffers_and_call:07", "leftQ"⟩,
  ⟨"Galois.buffers_and_call:08", "rightQ"⟩,
  ⟨"Galois.buffers_and_call:09", "l1"⟩,
  ⟨"Galois.buffers_and_call:10", "l2"⟩,
  ⟨"Galois.buffers_and_call:11", "l3"⟩,
  ⟨"Galois.buffers_and_call:12", "l4"⟩,
  ⟨"Galois.buffers_and_call:13", "callC"⟩,
  ⟨"Galois.buffers_and_call:14", "callC1"⟩,
  ⟨"Galois.buffers_and_call:15", "callC2"⟩,
  ⟨"Galois.buffers_and_call:16", "callRt"⟩,
  ⟨"Galois.buffers_and_call:17", "callRt1"⟩,
  ⟨"Galois.buffers_and_call:18", "callRt2"⟩,
  ⟨"Galois.buffers_and_call:19", "callDelta"⟩,
  ⟨"Galois.buffers_and_call:20", "callRect"⟩,
  ⟨"Galois.buffers_and_call:21", "sigmaP"⟩,
  ⟨"Galois.buffers_and_call:22", "sigma"⟩,
  ⟨"Galois.buffers_and_call:23", "p"⟩,
  ⟨"Galois.buffers_and_call:24", "q"⟩,
  ⟨"Galois.inject_length:01", "QtP"⟩,
  ⟨"Galois.inject_length:02", "k"⟩,
  ⟨"Galois.inject_length:03", "Fp"⟩,
  ⟨"Galois.inject_length:04", "g0"⟩,
  ⟨"Galois.inject_length:05", "canonicalRect"⟩,
  ⟨"Galois.inject_length:06", "Yc"⟩,
  ⟨"Galois.inject_length:07", "Y"⟩,
  ⟨"Galois.inject_length:08", "B"⟩,
  ⟨"Galois.inject_length:09", "rhoY"⟩,
  ⟨"Galois.inject_length:10", "Qp"⟩,
  ⟨"Galois.inject_length:11", "k"⟩,
  ⟨"Galois.inject_length:12", "Fp"⟩,
  ⟨"Galois.inject_length:13", "rhoAll"⟩,
  ⟨"Galois.inject_length:14", "rhoX"⟩,
  ⟨"Galois.inject_length:15", "FtP"⟩,
  ⟨"Galois.inject_length:16", "rhoLength"⟩,
  ⟨"Galois.inject_length:17", "n"⟩,
  ⟨"Galois.inject_length:18", "QtP"⟩,
  ⟨"Galois.inject_length:19", "QtQ"⟩,
  ⟨"Galois.inject_length:20", "FtQ"⟩,
  ⟨"Galois.inject_length:21", "g0"⟩,
  ⟨"Galois.inject_length:22", "sigma"⟩,
  ⟨"Galois.inject_length:23", "deck"⟩,
  ⟨"Galois.count_area:01", "relation"⟩,
  ⟨"Galois.count_area:02", "d"⟩,
  ⟨"Galois.count_area:03", "Ft"⟩,
  ⟨"Galois.count_area:04", "Ah"⟩,
  ⟨"Galois.count_area:05", "g0"⟩,
  ⟨"Galois.count_area:06", "twoD"⟩,
  ⟨"Galois.count_area:07", "d"⟩,
  ⟨"Galois.count_area:08", "rectSupport"⟩,
  ⟨"Galois.count_area:09", "rectUnion"⟩,
  ⟨"Galois.count_area:10", "p"⟩,
  ⟨"Galois.count_area:11", "QtP"⟩,
  ⟨"Galois.count_area:12", "k"⟩,
  ⟨"Galois.count_area:13", "Fp"⟩,
  ⟨"Galois.count_area:14", "targetPoint"⟩,
  ⟨"Galois.count_area:15", "mult"⟩,
  ⟨"Galois.count_area:16", "areaX"⟩,
  ⟨"Galois.count_area:17", "twoD"⟩,
  ⟨"Galois.count_area:18", "wadAllNorm"⟩,
  ⟨"Galois.count_area:19", "WcanAll"⟩,
  ⟨"Galois.count_area:20", "Yc"⟩,
  ⟨"Galois.count_area:21", "Y"⟩,
  ⟨"Galois.count_area:22", "B"⟩,
  ⟨"Galois.count_area:23", "widthRet"⟩,
  ⟨"Galois.count_area:24", "loss"⟩,
  ⟨"Galois.count_area:25", "boundGaloisD"⟩,
  ⟨"NonGalois.refinement:01", "g"⟩,
  ⟨"NonGalois.refinement:02", "h"⟩,
  ⟨"NonGalois.refinement:03", "Z"⟩,
  ⟨"NonGalois.refinement:04", "X"⟩,
  ⟨"NonGalois.refinement:05", "gz"⟩,
  ⟨"NonGalois.refinement:06", "g"⟩,
  ⟨"NonGalois.refinement:07", "h"⟩,
  ⟨"NonGalois.refinement:08", "Dz"⟩,
  ⟨"NonGalois.refinement:09", "factD"⟩,
  ⟨"NonGalois.refinement:10", "D"⟩,
  ⟨"NonGalois.inverse_families:01", "Az"⟩,
  ⟨"NonGalois.inverse_families:02", "h"⟩,
  ⟨"NonGalois.inverse_families:03", "A"⟩,
  ⟨"NonGalois.inverse_families:04", "Ahz"⟩,
  ⟨"NonGalois.inverse_families:05", "h"⟩,
  ⟨"NonGalois.inverse_families:06", "Ah"⟩,
  ⟨"NonGalois.inverse_families:07", "Fz"⟩,
  ⟨"NonGalois.inverse_families:08", "h"⟩,
  ⟨"NonGalois.inverse_families:09", "FhatPrinted"⟩,
  ⟨"NonGalois.inverse_families:10", "F"⟩,
  ⟨"NonGalois.inverse_families:11", "liftLeaf"⟩,
  ⟨"NonGalois.inverse_families:12", "lift"⟩,
  ⟨"NonGalois.inverse_families:13", "restriction"⟩,
  ⟨"NonGalois.scale:01", "widthFz"⟩,
  ⟨"NonGalois.scale:02", "Fz"⟩,
  ⟨"NonGalois.scale:03", "m"⟩,
  ⟨"NonGalois.scale:04", "h"⟩,
  ⟨"NonGalois.scale:05", "widthF"⟩,
  ⟨"NonGalois.scale:06", "F"⟩,
  ⟨"NonGalois.scale:07", "selectedMapZ"⟩,
  ⟨"NonGalois.scale:08", "Ahz"⟩,
  ⟨"NonGalois.scale:09", "unionAhz"⟩,
  ⟨"NonGalois.scale:10", "B"⟩,
  ⟨"NonGalois.scale:11", "unionB"⟩,
  ⟨"NonGalois.scale:12", "dz"⟩,
  ⟨"NonGalois.scale:13", "d"⟩,
  ⟨"NonGalois.scale:14", "m"⟩,
  ⟨"NonGalois.scale:15", "h"⟩,
  ⟨"NonGalois.scale:16", "gz"⟩,
  ⟨"NonGalois.inequality:01", "widthFz"⟩,
  ⟨"NonGalois.inequality:02", "Fz"⟩,
  ⟨"NonGalois.inequality:03", "d"⟩,
  ⟨"NonGalois.inequality:04", "m"⟩,
  ⟨"NonGalois.inequality:05", "h"⟩,
  ⟨"NonGalois.inequality:06", "n"⟩,
  ⟨"NonGalois.inequality:07", "wadNorm"⟩,
  ⟨"NonGalois.inequality:08", "Wcan"⟩,
  ⟨"NonGalois.inequality:09", "Yc"⟩,
  ⟨"NonGalois.inequality:10", "Y"⟩,
  ⟨"NonGalois.inequality:11", "unionB"⟩,
  ⟨"NonGalois.inequality:12", "B"⟩,
  ⟨"NonGalois.inequality:13", "galoisErrorFunction"⟩,
  ⟨"NonGalois.inequality:14", "constZ"⟩,
  ⟨"NonGalois.inequality:15", "absChiY"⟩,
  ⟨"NonGalois.inequality:16", "chiY"⟩,
  ⟨"NonGalois.inequality:17", "Y"⟩,
  ⟨"NonGalois.inequality:18", "numB"⟩,
  ⟨"NonGalois.inequality:19", "B"⟩,
  ⟨"NonGalois.inequality:20", "factD"⟩,
  ⟨"NonGalois.inequality:21", "D"⟩,
  ⟨"NonGalois.inequality:22", "boundZ"⟩
]
-- END WANDERERS SOURCE TABLE

def wandererPackage : Package :=
  ⟨wandererBinders, wandererSignatures, wandererCalls, wandererAtoms, wandererProse,
    wandererConstructors, wandererDerivations, wandererDefinitionNodes, wandererCallees,
    wandererSymbolSites, wandererSymbolBindings⟩

theorem wanderer_atomic_total :
    (sectionOccurrences .wanderers).all (validAtomic wandererPackage) = true ∧
    wandererAtoms.map (·.id) = (sectionOccurrences .wanderers).map (·.id) := by
  decide +kernel

-- Source-audited list of invocation anchors, independent of the call lookup.
def wanderersProseInventory : List (String × String) := [
  ("prose:theorem_statement", "2347–2368"),
  ("prose:leaf_binders", "2350–2364"),
  ("prose:route_prefix", "2370–2388"),
  ("prose:work_backwards_statement", "2372–2388"),
  ("prose:trim", "2390"),
  ("prose:route_partition", "2390–2391"),
  ("prose:buffer_loss", "2391"),
  ("prose:deck_overlap", "2392–2393"),
  ("prose:choose_triple", "2393"),
  ("prose:inject_canonical", "2394–2395"),
  ("prose:metric_length", "2394–2395"),
  ("prose:same_orientation", "2395"),
  ("prose:deck_count", "2396–2404"),
  ("prose:area", "2396–2404"),
  ("prose:length_area", "2396–2404"),
  ("prose:lift_compacts", "2406–2410"),
  ("prose:lift_foliation", "2406–2410"),
  ("prose:lift_degree_width", "2406–2410"),
  ("prose:divide", "2406–2410")
]

theorem wanderer_prose_total :
    wandererProse.map (fun a => (a.origin, a.span)) = wanderersProseInventory ∧
    wandererProse.all (validProse wandererPackage) = true := by
  decide +kernel

theorem wanderer_table_typed :
    validPackage wandererPackage = true ∧
    wandererBinders.length = 165 ∧ wandererCalls.length = 30 ∧
    wandererProse.length = 19 := by
  decide +kernel

theorem wanderer_symbols_total :
    validSymbolTable wandererPackage = true ∧
    wandererSymbolSites.length = 275 := by
  decide +kernel

theorem wanderer_callees_total :
    validCalleeTable wandererPackage = true ∧
    wandererCallees.length = 30 := by
  decide +kernel

theorem wanderer_binder_graph_typed :
    validDerivationGraph wandererPackage = true ∧
    wandererDerivations.length = 165 := by
  decide +kernel

theorem distinct_lift_and_restriction :
    binderType wandererPackage "lift" = some (.parameterizedLift .z .x) ∧
    binderType wandererPackage "restriction" = some (.geometricRestriction .z .x) ∧
    Ty.parameterizedLift .z .x ≠ Ty.geometricRestriction .z .x := by
  decide +kernel

def refineCarrier : Carrier → Carrier
  | .x => .z
  | .xc => .zc
  | c => c

def refineTy : Ty → Ty
  | .surface c => .surface (refineCarrier c)
  | .map a b => .map (refineCarrier a) (refineCarrier b)
  | .point c => .point (refineCarrier c)
  | .pointSet c => .pointSet (refineCarrier c)
  | .restrictedMap a b => .restrictedMap (refineCarrier a) (refineCarrier b)
  | .deckGroup a b => .deckGroup (refineCarrier a) (refineCarrier b)
  | .routeRelation c => .routeRelation (refineCarrier c)
  | .compact c => .compact (refineCarrier c)
  | .compactFamily c => .compactFamily (refineCarrier c)
  | .path c => .path (refineCarrier c)
  | .route c => .route (refineCarrier c)
  | .pathClass c => .pathClass (refineCarrier c)
  | .foliation c => .foliation (refineCarrier c)
  | .harmonicRectangle c => .harmonicRectangle (refineCarrier c)
  | .rectangle c => .rectangle (refineCarrier c)
  | .rectangleFamily c => .rectangleFamily (refineCarrier c)
  | .metric c => .metric (refineCarrier c)
  | .measure c => .measure (refineCarrier c)
  | .wad c => .wad (refineCarrier c)
  | .parameterizedLift a b => .parameterizedLift (refineCarrier a) (refineCarrier b)
  | .geometricRestriction a b => .geometricRestriction (refineCarrier a) (refineCarrier b)
  | t => t

def signaturePair (p : Package) (a b : String) (refine : Ty → Ty) : Bool :=
  match signatureFor p a, signatureFor p b with
  | some s, some t =>
    t.formals == s.formals.map (fun f => { f with ty := refine f.ty }) &&
    t.hypotheses == s.hypotheses
  | _, _ => false

theorem internal_calls_use_declared_signatures :
    signaturePair wandererPackage "work_backwards_statement" "work_backwards" id = true ∧
    signaturePair wandererPackage "theorem_statement" "galois_case_reuse" refineTy = true := by
  decide +kernel

/-- Same-sort substitutions that must not be conflated: the actual degree
budget of the refined cover, the factorial enlargement, and the final
budget are different constructor applications. -/
theorem exact_budget_substitutions :
    (callFor wandererPackage "galois_case_reuse").map
      (fun c => (c.actuals[13]?, c.actuals[15]?, c.actuals[30]?)) =
        some (some "constDz", some "boundDz", some "galoisErrorFunction") ∧
    (wandererDerivations.find? (fun d => d.key == "constDz")).map
      (·.inputs) = some ["galoisErrorFunction", "absChiY", "numB", "Dz"] ∧
    (wandererDerivations.find? (fun d => d.key == "constZ")).map
      (·.inputs) = some ["galoisErrorFunction", "absChiY", "numB", "factD"] ∧
    (wandererDerivations.find? (fun d => d.key == "constD")).map
      (·.inputs) = some ["errorFunction", "absChiY", "numB", "D"] := by
  decide +kernel

def SectionMap (s : Section) (p : Package) : Prop :=
  ∀ o ∈ sectionOccurrences s, validAtomic p o = true

/-- A checked section package combines actual manifest coverage with
the finite call and substitution checks. Prose inventory is a source-audit
input, not inferred from the absence of unassigned lexical references. -/
def CheckedSection (s : Section) (p : Package) : Prop :=
  SectionMap s p ∧ validPackage p = true ∧
    p.atoms.map (·.id) = (sectionOccurrences s).map (·.id)

theorem wanderers_checked_section : CheckedSection .wanderers wandererPackage := by
  exact ⟨List.all_eq_true.mp wanderer_atomic_total.1,
    wanderer_table_typed.1, wanderer_atomic_total.2⟩

def FullAtomicMap (p : Section → Package) : Prop :=
  ∀ o ∈ occurrences, ∃ s, owners o.site = [s] ∧ validAtomic (p s) o = true

def withWanderers (p : Section → Package) (s : Section) : Package :=
  if s = .wanderers then wandererPackage else p s

theorem wanderer_section_map : SectionMap .wanderers wandererPackage := by
  exact List.all_eq_true.mp wanderer_atomic_total.1

theorem section_owner (o : Occurrence) (ho : o ∈ occurrences) :
    ∃ s, owners o.site = [s] := by
  have h := List.all_eq_true.mp partition_exact.2.1 o ho
  cases he : owners o.site with
  | nil => simp [he] at h
  | cons s rest =>
    cases rest with
    | nil => exact ⟨s, rfl⟩
    | cons a tail => simp [he] at h

/-- Actual-manifest assembly, with the D occurrence case discharged and
the other eight section occurrence cases explicit. This does not assert
that the remaining packages have been constructed. -/
theorem assemble_atomic_map (p : Section → Package)
    (hv : SectionMap .value (p .value))
    (ho : SectionMap .optimism (p .optimism))
    (hd : SectionMap .dichotomy (p .dichotomy))
    (ht : SectionMap .tame (p .tame))
    (hw : SectionMap .wave (p .wave))
    (hm : SectionMap .markings (p .markings))
    (htr : SectionMap .translation (p .translation))
    (hc : SectionMap .cloning (p .cloning)) :
    FullAtomicMap (withWanderers p) := by
  intro o hmem
  obtain ⟨s, hs⟩ := section_owner o hmem
  have hin : o ∈ sectionOccurrences s := by
    apply List.mem_filter.mpr
    exact ⟨hmem, by simp [hs]⟩
  refine ⟨s, hs, ?_⟩
  cases s with
  | value => exact hv o hin
  | optimism => exact ho o hin
  | dichotomy => exact hd o hin
  | tame => exact ht o hin
  | wave => exact hw o hin
  | markings => exact hm o hin
  | translation => exact htr o hin
  | cloning => exact hc o hin
  | wanderers => exact wanderer_section_map o hin

/-- Assembly of the checked finite section tables, without asserting
that the semantic source audit or remaining eight tables are finished. -/
theorem assemble_checked_sections (p : Section → Package)
    (hv : CheckedSection .value (p .value))
    (ho : CheckedSection .optimism (p .optimism))
    (hd : CheckedSection .dichotomy (p .dichotomy))
    (ht : CheckedSection .tame (p .tame))
    (hw : CheckedSection .wave (p .wave))
    (hm : CheckedSection .markings (p .markings))
    (htr : CheckedSection .translation (p .translation))
    (hc : CheckedSection .cloning (p .cloning)) :
    FullAtomicMap (withWanderers p) ∧
      ∀ s, CheckedSection s (withWanderers p s) := by
  refine ⟨assemble_atomic_map p hv.1 ho.1 hd.1 ht.1 hw.1 hm.1 htr.1 hc.1, ?_⟩
  intro s
  cases s with
  | value => exact hv
  | optimism => exact ho
  | dichotomy => exact hd
  | tame => exact ht
  | wave => exact hw
  | markings => exact hm
  | translation => exact htr
  | cloning => exact hc
  | wanderers => exact wanderers_checked_section

/-- The prose inventory is independently source-audited. The remaining
sections must supply their own complete inventories, not infer them from
their proposed calls. -/
abbrev ProseInventory := List (String × String)

structure SourceInventory where
  prose : ProseInventory
  symbols : List SymbolSite

def wanderersInventory : SourceInventory :=
  ⟨wanderersProseInventory, wandererSymbolSites⟩

def CompleteSourceSection (s : Section) (audit : SourceInventory)
    (p : Package) : Prop :=
  CheckedSection s p ∧ p.prose.map (fun a => (a.origin, a.span)) = audit.prose ∧
    p.symbols = audit.symbols

def ValueSectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .value audit p

def OptimismSectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .optimism audit p

def DichotomySectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .dichotomy audit p

def TameSectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .tame audit p

def WaveSectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .wave audit p

def MarkingsSectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .markings audit p

def TranslationSectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .translation audit p

def CloningSectionMap (audit : SourceInventory) : Prop :=
  ∃ p, CompleteSourceSection .cloning audit p

def WanderersSectionMap : Prop :=
  ∃ p, CompleteSourceSection .wanderers wanderersInventory p

theorem wanderers_source_section : WanderersSectionMap := by
  exact ⟨wandererPackage, wanderers_checked_section, wanderer_prose_total.1, rfl⟩

def auditedInventory (audit : Section → SourceInventory) (s : Section) : SourceInventory :=
  if s = .wanderers then wanderersInventory else audit s

/-- The finite source-boundary map over the actual locked atomic manifest
and independently supplied prose inventories. The section-indexed
packages retain local binders, typed operands, exact call-site substitutions,
and definition anchors; there is no display-row factorization. -/
def NativeSourceBoundaryMap (audit : Section → SourceInventory) : Prop :=
  ∃ p : Section → Package, FullAtomicMap p ∧
    ∀ s, CompleteSourceSection s (auditedInventory audit s) (p s)

/-- Each of the nine numbered-section classes is nonempty and strictly
smaller than the archived whole. -/
theorem every_section_strict :
    sourceSections.all (fun s =>
      decide (0 < (sectionOccurrences s).length) &&
      decide ((sectionOccurrences s).length < occurrences.length)) = true := by
  decide +kernel

/-- Eight named residual source-section cases suffice for the finite
native boundary map; the ninth case is a concrete checked package.
This theorem does not assert the truth of the analytic demands. -/
theorem assemble_native_source_boundary_map (audit : Section → SourceInventory)
    (hv : ValueSectionMap (audit .value))
    (ho : OptimismSectionMap (audit .optimism))
    (hd : DichotomySectionMap (audit .dichotomy))
    (ht : TameSectionMap (audit .tame))
    (hw : WaveSectionMap (audit .wave))
    (hm : MarkingsSectionMap (audit .markings))
    (htr : TranslationSectionMap (audit .translation))
    (hc : CloningSectionMap (audit .cloning)) :
    NativeSourceBoundaryMap audit := by
  obtain ⟨pv, hv⟩ := hv
  obtain ⟨po, ho⟩ := ho
  obtain ⟨pd, hd⟩ := hd
  obtain ⟨pt, ht⟩ := ht
  obtain ⟨pw, hw⟩ := hw
  obtain ⟨pm, hm⟩ := hm
  obtain ⟨ptr, htr⟩ := htr
  obtain ⟨pc, hc⟩ := hc
  let p : Section → Package := fun s =>
    match s with
    | .value => pv
    | .optimism => po
    | .dichotomy => pd
    | .tame => pt
    | .wave => pw
    | .markings => pm
    | .translation => ptr
    | .cloning => pc
    | .wanderers => wandererPackage
  refine ⟨withWanderers p, ?_, ?_⟩
  · exact assemble_atomic_map p hv.1.1 ho.1.1 hd.1.1 ht.1.1 hw.1.1 hm.1.1 htr.1.1 hc.1.1
  · intro s
    cases s with
    | value => exact hv
    | optimism => exact ho
    | dichotomy => exact hd
    | tame => exact ht
    | wave => exact hw
    | markings => exact hm
    | translation => exact htr
    | cloning => exact hc
    | wanderers => exact ⟨wanderers_checked_section, wanderer_prose_total.1, rfl⟩

/-! The independent lexical transcript is checked against the SHA-locked TeX
by verify_locked_wanderers.py. A row is a contiguous source-event interval,
not a display bucket. Math islands have separate, scoped operand bindings.
The kernel checks the link to the existing typed semantic package. -/
structure RawMathBinding where
  site : String
  actual : String
  ty : Ty

structure RawMathUse where
  formula : String
  bindings : List RawMathBinding

structure RawSourceClause where
  name : String
  events : Nat
  digest : String
  prose : List String
  atoms : List String
  mathUses : List RawMathUse

-- BEGIN LOCKED LEXICAL TRANSCRIPT
def lockedWanderersTranscript : List RawSourceClause := [
  ⟨"context", 43, "4145e474418e5e3a83a18a6fd8c84870547409863431b3e018eb7fb7167ee947", [], ["occ:BA9E5AF2C41990FE249A7FB7"], []⟩,
  ⟨"D1_inputs", 59, "967e9360e9fcb2879f57237278a774e0ef9f4fb8c2aed6abab9104ae2cceced6", ["prose:theorem_statement"], [], [⟨"X", [⟨"D1.map:01", "X", (.surface .x)⟩]⟩, ⟨"Y", [⟨"D1.map:02", "Y", (.surface .y)⟩]⟩, ⟨"g\\colon X\\to Y", [⟨"D1.map:03", "g", (.map .x .y)⟩, ⟨"D1.map:01", "X", (.surface .x)⟩, ⟨"D1.map:02", "Y", (.surface .y)⟩]⟩, ⟨"D", [⟨"D1.map:06", "D", .nat⟩]⟩, ⟨"\\mathcal{B}", [⟨"D1.compacts:01", "B", (.compactFamily .y)⟩]⟩, ⟨"Y", [⟨"D1.map:02", "Y", (.surface .y)⟩]⟩, ⟨"g", [⟨"D1.map:03", "g", (.map .x .y)⟩]⟩, ⟨"\\mathcal{A}", [⟨"D1.compacts:06", "A", (.compactFamily .x)⟩]⟩, ⟨"g^{-1}(\\bigcup\\mathcal{B})", [⟨"D1.compacts:07", "preB", (.pointSet .x)⟩, ⟨"D1.map:03", "g", (.map .x .y)⟩, ⟨"D1.compacts:03", "unionB", (.pointSet .y)⟩, ⟨"D1.compacts:01", "B", (.compactFamily .y)⟩]⟩, ⟨"\\hat{\\mathcal{A}}\\subset\\mathcal{A}", [⟨"D1.compacts:10", "Ah", (.compactFamily .x)⟩, ⟨"D1.compacts:06", "A", (.compactFamily .x)⟩]⟩, ⟨"g\\colon\\bigcup\\hat{\\mathcal{A}}\\to\\bigcup\\mathcal{B}", [⟨"D1.compacts:12", "selectedMap", (.restrictedMap .x .y)⟩, ⟨"D1.compacts:13", "unionAh", (.pointSet .x)⟩, ⟨"D1.compacts:10", "Ah", (.compactFamily .x)⟩, ⟨"D1.compacts:03", "unionB", (.pointSet .y)⟩, ⟨"D1.compacts:01", "B", (.compactFamily .y)⟩]⟩, ⟨"d", [⟨"D1.compacts:17", "d", .nat⟩]⟩]⟩,
  ⟨"D1_leaves", 48, "8d18face05ce967bf75b0b9d2c4900e79b7bb290c4ffcc6494a3383a01eb0b54", ["prose:leaf_binders"], [], [⟨"\\mathcal{F}", [⟨"D1.foliation:01", "F", (.foliation .x)⟩]⟩, ⟨"X", [⟨"D1.foliation:02", "X", (.surface .x)⟩]⟩, ⟨"\\mathcal{F}", [⟨"D1.foliation:01", "F", (.foliation .x)⟩]⟩, ⟨"\\hat{\\mathcal{A}}", [⟨"D1.foliation:05", "Ah", (.compactFamily .x)⟩]⟩, ⟨"\\mathcal{A}", [⟨"D1.foliation:07", "A", (.compactFamily .x)⟩]⟩, ⟨"n-1", [⟨"D1.foliation:08", "minVisits", .nat⟩, ⟨"D1.foliation:09", "n", .nat⟩]⟩, ⟨"\\mathcal{A}", [⟨"D1.foliation:07", "A", (.compactFamily .x)⟩]⟩, ⟨"\\hat{\\mathcal{A}}", [⟨"D1.foliation:05", "Ah", (.compactFamily .x)⟩]⟩]⟩,
  ⟨"D2_bound", 2, "985500e77e403ea015231bf103469156341372757efaf3e2c08561563ecf64d6", [], [], [⟨"\\left\\|\\mathcal{W}(\\mathcal{F})\\right\\|\\leq\\frac{2d}{n}\\left\\|W_{\\operatorname{can}}^{h+v}(Y\\setminus\\bigcup\\mathcal{B})\\right\\|+C(|\\chi(Y)|,|\\mathcal{B}|,D)", [⟨"D2.inequality:01", "widthF", .scalar⟩, ⟨"D2.inequality:02", "F", (.foliation .x)⟩, ⟨"D2.inequality:03", "twoD", .nat⟩, ⟨"D2.inequality:04", "d", .nat⟩, ⟨"D2.inequality:05", "n", .nat⟩, ⟨"D2.inequality:06", "wadNorm", .scalar⟩, ⟨"D2.inequality:07", "Wcan", (.wad .yc)⟩, ⟨"D2.inequality:08", "Yc", (.surface .yc)⟩, ⟨"D2.inequality:09", "Y", (.surface .y)⟩, ⟨"D2.inequality:10", "unionB", (.pointSet .y)⟩, ⟨"D2.inequality:11", "B", (.compactFamily .y)⟩, ⟨"D2.inequality:12", "errorFunction", .errorFunction⟩, ⟨"D2.inequality:13", "constD", .scalar⟩, ⟨"D2.inequality:14", "absChiY", .nat⟩, ⟨"D2.inequality:15", "chiY", .integer⟩, ⟨"D2.inequality:09", "Y", (.surface .y)⟩, ⟨"D2.inequality:17", "numB", .nat⟩, ⟨"D2.inequality:11", "B", (.compactFamily .y)⟩, ⟨"D2.inequality:19", "D", .nat⟩, ⟨"D2.inequality:20", "boundD", .scalar⟩]⟩]⟩,
  ⟨"route_reference", 30, "08a82ef154501d078e8171a2c856cba5aa473f50c1ef72844669ab9cf6e47063", ["prose:route_prefix"], ["occ:537AA405009C55FE0B1B3DBE"], []⟩,
  ⟨"D3_statement", 19, "f75b340e6a3a58551000a96a85b25bdabb32ee2c7a38a97ecd54ba07922ef358", ["prose:work_backwards_statement"], [], [⟨"C", [⟨"D3.paths:01", "C", (.path .x)⟩]⟩, ⟨"C_{1}", [⟨"D3.paths:02", "C1", (.path .x)⟩]⟩, ⟨"C_{2}", [⟨"D3.paths:03", "C2", (.path .x)⟩]⟩, ⟨"X", [⟨"D3.paths:04", "X", (.surface .x)⟩]⟩, ⟨"\\mathcal{A}", [⟨"D3.paths:05", "A", (.compactFamily .x)⟩]⟩, ⟨"\\operatorname{rt}(C_{1})=\\operatorname{rt}(C_{2})", [⟨"D3.routes:01", "rtC1", (.route .x)⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩, ⟨"D3.routes:03", "rtC2", (.route .x)⟩, ⟨"D3.paths:03", "C2", (.path .x)⟩]⟩, ⟨"|\\operatorname{rt}(C)|=|\\operatorname{rt}(C_{1})|", [⟨"D3.routes:05", "rtC", (.route .x)⟩, ⟨"D3.paths:01", "C", (.path .x)⟩, ⟨"D3.routes:01", "rtC1", (.route .x)⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩]⟩, ⟨"\\delta_{k}(C)\\subset Q_{k}(C_{1},C_{2})", [⟨"D3.routes:09", "delta", (.path .xc)⟩, ⟨"D3.routes:10", "kLemma", .nat⟩, ⟨"D3.paths:01", "C", (.path .x)⟩, ⟨"D3.routes:12", "Q12", (.rectangle .xc)⟩, ⟨"D3.routes:10", "kLemma", .nat⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩, ⟨"D3.paths:03", "C2", (.path .x)⟩]⟩, ⟨"\\operatorname{rt}(C)=\\operatorname{rt}(C_{1})", [⟨"D3.routes:05", "rtC", (.route .x)⟩, ⟨"D3.paths:01", "C", (.path .x)⟩, ⟨"D3.routes:01", "rtC1", (.route .x)⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩]⟩]⟩,
  ⟨"trim", 59, "12afbccf6564f7d6048e9c85f457e4e7c2483163a71ae76659a7f11325df989b", ["prose:trim"], ["occ:808461F2B90A43B35EAB1FE2"], [⟨"g", [⟨"Galois.trim:01", "g", (.map .x .y)⟩]⟩, ⟨"\\mathcal{F}", [⟨"Galois.trim:02", "F", (.foliation .x)⟩]⟩, ⟨"n", [⟨"Galois.trim:05", "n", .nat⟩]⟩, ⟨"\\mathcal{F}", [⟨"Galois.trim:06", "Ft", (.foliation .x)⟩]⟩, ⟨"\\mathcal{F}", [⟨"Galois.trim:02", "F", (.foliation .x)⟩]⟩]⟩,
  ⟨"route_partition", 51, "c7ef53814668daa7971b36edb61ad196775a7d3d98a45f95fb12e2675a12865f", ["prose:route_partition"], [], [⟨"\\mathcal{F}", [⟨"Galois.fibers:03", "Ft", (.foliation .x)⟩]⟩, ⟨"p", [⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"\\mathcal{F}", [⟨"Galois.fibers:03", "Ft", (.foliation .x)⟩]⟩, ⟨"\\mathcal{F}_{p}", [⟨"Galois.fibers:02", "Fp", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"\\mathcal{F}_{p}", [⟨"Galois.fibers:02", "Fp", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"\\mathcal{F}", [⟨"Galois.fibers:03", "Ft", (.foliation .x)⟩]⟩]⟩,
  ⟨"buffers", 34, "dbd85e9555346ce2a888819cba70091500e1138aeec1a8fdae693f764162ac46", ["prose:buffer_loss"], ["occ:085B42F69F56264E37BDB8F1"], [⟨"\\tilde{\\mathcal{F}}_{p}", [⟨"Galois.fibers:10", "FtP", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"\\mathcal{F}_{p}", [⟨"Galois.fibers:02", "Fp", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"\\tilde{Q}_{k}(\\mathcal{F}_{p})", [⟨"Galois.fibers:11", "QtP", (.rectangle .xc)⟩, ⟨"Galois.fibers:12", "k", .nat⟩, ⟨"Galois.fibers:02", "Fp", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩]⟩,
  ⟨"deck_overlap", 20, "e85438d385c10c4a3fb2a9f7212f947c5198fe766b289017a461bb46b3e076d1", ["prose:deck_overlap"], [], [⟨"p", [⟨"Galois.overlap:01", "p", (.route .x)⟩]⟩, ⟨"q", [⟨"Galois.overlap:02", "q", (.route .x)⟩]⟩, ⟨"\\sigma\\in\\Deck(X/Y)", [⟨"Galois.overlap:03", "sigma", (.map .x .x)⟩, ⟨"Galois.overlap:04", "deck", (.deckGroup .x .y)⟩, ⟨"Galois.overlap:05", "X", (.surface .x)⟩, ⟨"Galois.overlap:06", "Y", (.surface .y)⟩]⟩, ⟨"\\sigma Q_{k}(\\mathcal{F}_{p})\\cap Q_{k}(\\mathcal{F}_{q})\\neq\\emptyset", [⟨"Galois.overlap:07", "sigmaQp", (.rectangle .xc)⟩, ⟨"Galois.overlap:03", "sigma", (.map .x .x)⟩, ⟨"Galois.overlap:09", "Qp", (.rectangle .xc)⟩, ⟨"Galois.overlap:10", "k", .nat⟩, ⟨"Galois.overlap:11", "Fp", (.foliation .x)⟩, ⟨"Galois.overlap:01", "p", (.route .x)⟩, ⟨"Galois.overlap:12", "Qq", (.rectangle .xc)⟩, ⟨"Galois.overlap:10", "k", .nat⟩, ⟨"Galois.overlap:14", "Fq", (.foliation .x)⟩, ⟨"Galois.overlap:02", "q", (.route .x)⟩, ⟨"Galois.overlap:15", "classSigma", (.pathClass .xc)⟩, ⟨"Galois.overlap:16", "classQ", (.pathClass .xc)⟩]⟩, ⟨"X\\setminus\\bigcup\\mathcal{A}", [⟨"Galois.overlap:17", "Xc", (.surface .xc)⟩, ⟨"Galois.overlap:05", "X", (.surface .x)⟩, ⟨"Galois.overlap:19", "unionA", (.pointSet .x)⟩, ⟨"Galois.overlap:20", "A", (.compactFamily .x)⟩]⟩]⟩,
  ⟨"choose_triple", 59, "c7943f9b2b2d81d309a36b726a0e09826e46dc5d86237ce1006f649b56173000", ["prose:choose_triple"], ["occ:81A05C29BFB24C0E0D9FD994", "occ:3B8BF01C5ABC756D943CD048"], [⟨"\\sigma\\mathcal{F}_{p}", [⟨"Galois.buffers_and_call:01", "sigmaFp", (.foliation .x)⟩, ⟨"Galois.buffers_and_call:02", "sigma", (.map .x .x)⟩, ⟨"Galois.buffers_and_call:03", "Fp", (.foliation .x)⟩, ⟨"Galois.buffers_and_call:23", "p", (.route .x)⟩]⟩, ⟨"\\mathcal{F}_{q}", [⟨"Galois.buffers_and_call:04", "Fq", (.foliation .x)⟩, ⟨"Galois.buffers_and_call:24", "q", (.route .x)⟩]⟩, ⟨"C", [⟨"Galois.buffers_and_call:13", "callC", (.path .x)⟩]⟩, ⟨"C_{1}", [⟨"Galois.buffers_and_call:14", "callC1", (.path .x)⟩]⟩, ⟨"C_{2}", [⟨"Galois.buffers_and_call:15", "callC2", (.path .x)⟩]⟩, ⟨"\\sigma p=q", [⟨"Galois.buffers_and_call:21", "sigmaP", (.route .x)⟩, ⟨"Galois.buffers_and_call:02", "sigma", (.map .x .x)⟩, ⟨"Galois.buffers_and_call:23", "p", (.route .x)⟩, ⟨"Galois.buffers_and_call:24", "q", (.route .x)⟩]⟩]⟩,
  ⟨"inject_canonical", 21, "16ee0dcccf730c2116ff2c06f6ab6a0b30bc12c3bf711e92d1d35e8a5474766a", ["prose:inject_canonical"], [], [⟨"\\tilde{Q}_{k}(\\mathcal{F}_{p})", [⟨"Galois.inject_length:01", "QtP", (.rectangle .xc)⟩, ⟨"Galois.inject_length:02", "k", .nat⟩, ⟨"Galois.inject_length:03", "Fp", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"g", [⟨"Galois.inject_length:04", "g0", (.map .xc .yc)⟩]⟩, ⟨"Y\\setminus\\bigcup\\mathcal{B}", [⟨"Galois.inject_length:06", "Yc", (.surface .yc)⟩, ⟨"Galois.inject_length:07", "Y", (.surface .y)⟩, ⟨"D1.compacts:03", "unionB", (.pointSet .y)⟩, ⟨"Galois.inject_length:08", "B", (.compactFamily .y)⟩]⟩]⟩,
  ⟨"metric_length", 23, "cf211a608e44e81a0f7f1eb2b30d73d5c1d290c6b3a1a52a40cdaddd9e42b7f6", ["prose:metric_length"], [], [⟨"Q_{k}(\\mathcal{F}_{p})", [⟨"Galois.inject_length:10", "Qp", (.rectangle .xc)⟩, ⟨"Galois.inject_length:02", "k", .nat⟩, ⟨"Galois.inject_length:03", "Fp", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"\\tilde{\\mathcal{F}}_{p}", [⟨"Galois.inject_length:15", "FtP", (.foliation .x)⟩, ⟨"Galois.fibers:01", "p", (.route .x)⟩]⟩, ⟨"n", [⟨"Galois.inject_length:17", "n", .nat⟩]⟩]⟩,
  ⟨"same_orientation", 29, "9ad81a3fea68f0dd3b78f05b99b6d99e9f7cc4ec984744803b861dbacff9f881", ["prose:same_orientation"], [], [⟨"\\tilde{Q}_{k}", [⟨"Galois.inject_length:01", "QtP", (.rectangle .xc)⟩, ⟨"Galois.inject_length:19", "QtQ", (.rectangle .xc)⟩, ⟨"Galois.inject_length:02", "k", .nat⟩]⟩, ⟨"g", [⟨"Galois.inject_length:04", "g0", (.map .xc .yc)⟩]⟩, ⟨"\\sigma", [⟨"Galois.inject_length:22", "sigma", (.map .x .x)⟩]⟩]⟩,
  ⟨"deck_count", 37, "123e5f32c02761eec8a78bf72b2a9aa944274226ad14714caa10593d73082aa2", ["prose:deck_count"], [], [⟨"d", [⟨"Galois.count_area:02", "d", .nat⟩]⟩, ⟨"\\mathcal{F}", [⟨"Galois.count_area:03", "Ft", (.foliation .x)⟩]⟩, ⟨"\\hat{\\mathcal{A}}", [⟨"Galois.count_area:04", "Ah", (.compactFamily .x)⟩]⟩, ⟨"g", [⟨"Galois.count_area:05", "g0", (.map .xc .yc)⟩]⟩, ⟨"2d", [⟨"Galois.count_area:06", "twoD", .nat⟩, ⟨"Galois.count_area:02", "d", .nat⟩]⟩, ⟨"\\bigcup_{p}\\tilde{Q}_{k}(\\mathcal{F}_{p})", [⟨"Galois.count_area:08", "rectSupport", (.pointSet .xc)⟩, ⟨"Galois.count_area:09", "rectUnion", (.rectangleFamily .xc)⟩, ⟨"Galois.count_area:10", "p", (.route .x)⟩, ⟨"Galois.count_area:11", "QtP", (.rectangle .xc)⟩, ⟨"Galois.count_area:12", "k", .nat⟩, ⟨"Galois.count_area:13", "Fp", (.foliation .x)⟩, ⟨"Galois.count_area:10", "p", (.route .x)⟩]⟩]⟩,
  ⟨"area", 9, "c1e7a3b9bce8c050b974479514fa60091016e5b761eb80b5d1777ab75aa6a641", ["prose:area"], [], [⟨"2d\\left\\|W_{\\operatorname{can}}(Y\\setminus\\bigcup\\mathcal{B}\\right\\|", [⟨"Galois.count_area:06", "twoD", .nat⟩, ⟨"Galois.count_area:02", "d", .nat⟩, ⟨"Galois.count_area:18", "wadAllNorm", .scalar⟩, ⟨"Galois.count_area:19", "WcanAll", (.wad .yc)⟩, ⟨"Galois.count_area:20", "Yc", (.surface .yc)⟩, ⟨"Galois.count_area:21", "Y", (.surface .y)⟩, ⟨"D1.compacts:03", "unionB", (.pointSet .y)⟩, ⟨"Galois.count_area:22", "B", (.compactFamily .y)⟩]⟩]⟩,
  ⟨"length_area", 4, "3492205fd365e230ca384258b66a78380d8078a8fe2afb4b7f4cebedfb493c1b", ["prose:length_area"], [], []⟩,
  ⟨"lift_compacts", 34, "8aae3ee3291bd90fb8fca2abde0eae720d44c1aff955d5139b60c4ae91dbb0c1", ["prose:lift_compacts"], ["occ:6C5E85B8826816D94488D11D"], [⟨"g", [⟨"NonGalois.refinement:01", "g", (.map .x .y)⟩]⟩, ⟨"h\\colon\\breve{X}\\to X", [⟨"NonGalois.refinement:02", "h", (.map .z .x)⟩, ⟨"NonGalois.refinement:03", "Z", (.surface .z)⟩, ⟨"NonGalois.refinement:04", "X", (.surface .x)⟩]⟩, ⟨"\\breve{g}:=g\\circ h", [⟨"NonGalois.refinement:05", "gz", (.map .z .y)⟩, ⟨"NonGalois.refinement:01", "g", (.map .x .y)⟩, ⟨"NonGalois.refinement:02", "h", (.map .z .x)⟩]⟩, ⟨"D!", [⟨"NonGalois.refinement:09", "factD", .nat⟩, ⟨"NonGalois.refinement:10", "D", .nat⟩]⟩, ⟨"\\breve{A}=h^{-1}(A)", [⟨"NonGalois.inverse_families:01", "Az", (.compactFamily .z)⟩, ⟨"NonGalois.refinement:02", "h", (.map .z .x)⟩, ⟨"NonGalois.inverse_families:03", "A", (.compactFamily .x)⟩]⟩, ⟨"\\breve{\\hat{A}}=h^{-1}\\hat{A}", [⟨"NonGalois.inverse_families:04", "Ahz", (.compactFamily .z)⟩, ⟨"NonGalois.refinement:02", "h", (.map .z .x)⟩, ⟨"NonGalois.inverse_families:06", "Ah", (.compactFamily .x)⟩]⟩]⟩,
  ⟨"lift_foliation", 2, "2aefc11e96961d7a633ad049eda82934372574f34890a2bef4cd5796615ea997", ["prose:lift_foliation"], [], [⟨"\\breve{\\mathcal{F}}=h^{-1}\\hat{\\mathcal{F}}", [⟨"NonGalois.inverse_families:07", "Fz", (.foliation .z)⟩, ⟨"NonGalois.inverse_families:02", "h", (.map .z .x)⟩, ⟨"NonGalois.inverse_families:09", "FhatPrinted", (.foliation .x)⟩, ⟨"NonGalois.inverse_families:12", "lift", (.parameterizedLift .z .x)⟩, ⟨"NonGalois.inverse_families:13", "restriction", (.geometricRestriction .z .x)⟩]⟩]⟩,
  ⟨"lift_degree_width", 10, "868b5df38e313cebfd2c2c71b6f3d54f789b7e4c879cfd62d2fce9dc552890d0", ["prose:lift_degree_width"], [], [⟨"W(\\breve{\\mathcal{F}})=(\\deg h)W(\\mathcal{F})", [⟨"NonGalois.scale:01", "widthFz", .scalar⟩, ⟨"NonGalois.scale:02", "Fz", (.foliation .z)⟩, ⟨"NonGalois.scale:03", "m", .nat⟩, ⟨"NonGalois.scale:04", "h", (.map .z .x)⟩, ⟨"NonGalois.scale:05", "widthF", .scalar⟩, ⟨"NonGalois.scale:06", "F", (.foliation .x)⟩]⟩, ⟨"\\breve{g}\\colon\\breve{\\hat{A}}\\to\\mathcal{B}", [⟨"NonGalois.scale:07", "selectedMapZ", (.restrictedMap .z .y)⟩, ⟨"NonGalois.scale:16", "gz", (.map .z .y)⟩, ⟨"NonGalois.scale:08", "Ahz", (.compactFamily .z)⟩, ⟨"NonGalois.scale:09", "unionAhz", (.pointSet .z)⟩, ⟨"NonGalois.scale:10", "B", (.compactFamily .y)⟩, ⟨"NonGalois.scale:11", "unionB", (.pointSet .y)⟩]⟩, ⟨"d(\\deg h)", [⟨"NonGalois.scale:12", "dz", .nat⟩, ⟨"NonGalois.scale:13", "d", .nat⟩, ⟨"NonGalois.scale:03", "m", .nat⟩, ⟨"NonGalois.scale:04", "h", (.map .z .x)⟩]⟩]⟩,
  ⟨"divide", 10, "0888af779783e91f1ee756d7a61c8270f5dbe0c9eb0c7f562b2e923c8db556d0", ["prose:divide"], ["occ:3041C913B2545087741E7814"], [⟨"\\breve{g}", [⟨"NonGalois.refinement:05", "gz", (.map .z .y)⟩]⟩, ⟨"\\left\\|\\mathcal{W}(\\breve{\\mathcal{F}})\\right\\|\\leq\\frac{2d(\\deg h)}{n}\\left\\|W_{\\operatorname{can}}^{h+v}(Y\\setminus\\bigcup\\mathcal{B})\\right\\|+C(|\\chi(Y)|,|\\mathcal{B}|,D!)", [⟨"NonGalois.inequality:01", "widthFz", .scalar⟩, ⟨"NonGalois.inequality:02", "Fz", (.foliation .z)⟩, ⟨"NonGalois.inequality:03", "d", .nat⟩, ⟨"NonGalois.inequality:04", "m", .nat⟩, ⟨"NonGalois.inequality:05", "h", (.map .z .x)⟩, ⟨"NonGalois.inequality:06", "n", .nat⟩, ⟨"NonGalois.inequality:07", "wadNorm", .scalar⟩, ⟨"NonGalois.inequality:08", "Wcan", (.wad .yc)⟩, ⟨"NonGalois.inequality:09", "Yc", (.surface .yc)⟩, ⟨"NonGalois.inequality:10", "Y", (.surface .y)⟩, ⟨"NonGalois.inequality:11", "unionB", (.pointSet .y)⟩, ⟨"NonGalois.inequality:12", "B", (.compactFamily .y)⟩, ⟨"NonGalois.inequality:13", "galoisErrorFunction", .errorFunction⟩, ⟨"NonGalois.inequality:14", "constZ", .scalar⟩, ⟨"NonGalois.inequality:15", "absChiY", .nat⟩, ⟨"NonGalois.inequality:16", "chiY", .integer⟩, ⟨"NonGalois.inequality:10", "Y", (.surface .y)⟩, ⟨"NonGalois.inequality:18", "numB", .nat⟩, ⟨"NonGalois.inequality:12", "B", (.compactFamily .y)⟩, ⟨"NonGalois.inequality:20", "factD", .nat⟩, ⟨"NonGalois.inequality:21", "D", .nat⟩, ⟨"NonGalois.inequality:22", "boundZ", .scalar⟩]⟩]⟩
]
-- END LOCKED LEXICAL TRANSCRIPT

def validRawMathBinding (p : Package) (b : RawMathBinding) : Bool :=
  p.symbols.any (fun s => s.id == b.site && s.expected == b.ty) &&
  p.symbolBindings.any (fun s => s.id == b.site && s.actual == b.actual) &&
  binderType p b.actual == some b.ty

def validLockedTranscript (p : Package) (cs : List RawSourceClause) : Bool :=
  unique (cs.map (·.name)) &&
  (cs.flatMap (·.prose) == p.prose.map (·.origin)) &&
  (cs.flatMap (·.atoms) == p.atoms.map (·.id)) &&
  cs.all (fun c => decide (0 < c.events) && c.digest.length == 64 &&
    c.mathUses.all (fun m => !m.formula.isEmpty && !m.bindings.isEmpty &&
      m.bindings.all (validRawMathBinding p)))

theorem locked_wanderers_transcript_typed :
    validLockedTranscript wandererPackage lockedWanderersTranscript = true := by
  decide +kernel

theorem wanderers_source_section_with_transcript :
    WanderersSectionMap ∧
      validLockedTranscript wandererPackage lockedWanderersTranscript = true :=
  ⟨wanderers_source_section, locked_wanderers_transcript_typed⟩

end KKLSectionBoundaryMap
