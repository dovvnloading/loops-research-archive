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
  | x | y | z | xc | yc | zc | cut
  deriving DecidableEq, BEq

inductive Ty where
  | surface (c : Carrier)
  | map (a b : Carrier)
  | compact (c : Carrier)
  | compactFamily (c : Carrier)
  | path (c : Carrier)
  | route (c : Carrier)
  | pathClass (c : Carrier)
  | foliation (c : Carrier)
  | rectangle (c : Carrier)
  | rectangleFamily (c : Carrier)
  | metric (c : Carrier)
  | measure (c : Carrier)
  | wad (c : Carrier)
  | parameterizedLift (source target : Carrier)
  | geometricRestriction (source target : Carrier)
  | nat | integer | scalar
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

structure Package where
  binders : List Binder
  signatures : List Signature
  calls : List Call
  atoms : List AtomicRow
  prose : List ProseRow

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

def validPackage (p : Package) : Bool :=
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
  ⟨"C1cut", (.path .cut), "D.3 universal triple", "C1 in S1"⟩,
  ⟨"C2cut", (.path .cut), "D.3 universal triple", "C2 in S2"⟩,
  ⟨"rtC", (.route .x), "D.3", "KL route of C with its initial boundary component retained"⟩,
  ⟨"rtC1", (.route .x), "D.3", "KL route of C1 with its initial boundary component retained"⟩,
  ⟨"rtC2", (.route .x), "D.3", "KL route of C2 with its initial boundary component retained"⟩,
  ⟨"k", .nat, "D.3 and Galois proof", "route index 1≤k≤height (the source leaves k implicit)"⟩,
  ⟨"prefix", (.path .cut), "KL09 §2.3 / D.3", "initial segment of Ccut up to first entry into kth distinct visited compactum"⟩,
  ⟨"later", (.compactFamily .cut), "KL09 §2.3 / D.3", "Λ_k: kth and still-unvisited compacts"⟩,
  ⟨"earlier", (.compactFamily .cut), "KL09 §2.3 / D.3", "Ω_k: compacts visited before k"⟩,
  ⟨"parallelClass", (.pathClass .cut), "KL09 §2.2–2.3 / D.3", "proper homotopy class of prefix in S minus Λ_k with initial/terminal segment classes and compatible endpoint motions relative to Ω_k"⟩,
  ⟨"delta", (.path .xc), "D.3", "terminal segment δ_k(C) of the kth first-hit prefix, from last previous-compaction exit (or initial base) to first kth entry"⟩,
  ⟨"Q12", (.rectangle .xc), "D.3", "little rectangle Q_k(C1,C2) between the corresponding terminal segments with their common roof"⟩,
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
  ⟨"rhoX", (.metric .xc), "D.1 Galois proof", "g0-pullback metric restricted to relevant little rectangles"⟩,
  ⟨"rhoLength", .scalar, "D.1 Galois proof", "sum of rhoX lengths of retained leaf's little-rectangle segments"⟩,
  ⟨"rectUnion", (.rectangleFamily .xc), "D.1 Galois proof", "union family of all retained Q̃_k(Fp), over p and k"⟩,
  ⟨"mult", .nat, "D.1 Galois proof", "pointwise sheet multiplicity on rectUnion"⟩,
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
  ⟨"Fz", (.foliation .z), "D.1 non-Galois proof", "candidate lift of F; printed h⁻¹ F-hat uses undeclared F-hat"⟩,
  ⟨"lift", (.parameterizedLift .z .x), "D.1 non-Galois proof ∀ γ in F", "parameterized fiber product {(t,z):h(z)=γ(t)} with its leaf lifts"⟩,
  ⟨"restriction", (.geometricRestriction .z .x), "D.1 non-Galois proof ∀ γ in F", "all proper oriented paths on Z whose traces lie in h⁻¹(trace γ), not identified with parameterized fiber product"⟩,
  ⟨"dz", .nat, "D.1 non-Galois proof", "d*degree(h)"⟩,
  ⟨"widthFz", .scalar, "D.1 non-Galois proof", "norm of width of Fz"⟩,
  ⟨"constZ", .scalar, "D.1 non-Galois proof", "C(|χ(Y)|,|B|,D!)"⟩,
  ⟨"boundZ", .scalar, "D.1 non-Galois proof", "2*dz/n * norm(Wcan) + constZ"⟩,
  ⟨"S1", (.surface .cut), "D.3 C1", "base-cut surface for C1's initial component"⟩,
  ⟨"S2", (.surface .cut), "D.3 C2", "base-cut surface for C2's initial component"⟩,
  ⟨"R1", (.compactFamily .cut), "D.3 C1", "remaining archipelago in S1"⟩,
  ⟨"R2", (.compactFamily .cut), "D.3 C2", "remaining archipelago in S2"⟩,
  ⟨"trimS", (.surface .cut), "D.1 Galois proof ∀ leaf", "base-cut surface for trimmed leaf's initial component"⟩,
  ⟨"trimR", (.compactFamily .cut), "D.1 Galois proof ∀ leaf", "remaining archipelago in trimS"⟩,
  ⟨"trimCut", (.path .cut), "D.1 Galois proof ∀ leaf", "trimLeaf in trimS"⟩,
  ⟨"Fret", (.foliation .x), "D.1 Galois proof", "union of retained route fibers after buffer removal"⟩,
  ⟨"widthRet", .scalar, "D.1 Galois proof", "width norm of Fret"⟩
]

def wandererSignatures : List Signature := [
  ⟨"qa_context", "cite:DED9A6F81117B70548D2AF87", [],
    [],
    "bibliographic comparison only: KL09 QA law and Covering Lemma; no theorem is applied here"⟩,
  ⟨"route_def_C", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cut)⟩, ⟨"A_j", (.compactFamily .cut)⟩, ⟨"C", (.path .cut)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "KL09 §2.2–2.3 pp.568–573: first-visit route with parallel classes, terminal segments and associated rectangles"⟩,
  ⟨"route_def_C1", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cut)⟩, ⟨"A_j", (.compactFamily .cut)⟩, ⟨"C", (.path .cut)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "same formal route constructor at C1"⟩,
  ⟨"route_def_C2", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cut)⟩, ⟨"A_j", (.compactFamily .cut)⟩, ⟨"C", (.path .cut)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "same formal route constructor at C2"⟩,
  ⟨"good_trim", "cite:DED9A6F81117B70548D2AF87", [⟨"S", (.surface .cut)⟩, ⟨"A_j", (.compactFamily .cut)⟩, ⟨"C", (.path .cut)⟩],
    [⟨"S is a suitable bordered finite-type surface; A_j are archipelagos with disjoint closures and required boundary regularity", [0, 1], "adaptation required"⟩, ⟨"C starts on the base boundary, ends at first contact with its terminal archipelago, interior avoids base boundary and terminal archipelago", [0, 1, 2], "demand"⟩],
    "KL09 good-path definition for arbitrary trimmed leaf in its own cut surface"⟩,
  ⟨"little_rectangles", "cite:DED9A6F81117B70548D2AF87", [⟨"route", (.route .x)⟩, ⟨"family", (.foliation .x)⟩, ⟨"truncated", (.foliation .x)⟩, ⟨"k", .nat⟩, ⟨"Q", (.rectangle .xc)⟩, ⟨"Qtilde", (.rectangle .xc)⟩, ⟨"A", (.compactFamily .x)⟩],
    [⟨"same-route leaves parallel, disjoint, suitable rectangle and 1≤k≤route height", [0, 1, 3, 6], "demand"⟩, ⟨"two side buffers removed and surviving family determines nested little rectangle", [1, 2, 4, 5], "adaptation required"⟩],
    "KL09 §2.3, §2.6 and Lemma 2.11: Q_k and truncated Q_k"⟩,
  ⟨"four_buffers", "cite:DED9A6F81117B70548D2AF87", [⟨"P", (.foliation .x)⟩, ⟨"Q", (.foliation .x)⟩, ⟨"B1L", (.foliation .x)⟩, ⟨"B1R", (.foliation .x)⟩, ⟨"B2L", (.foliation .x)⟩, ⟨"B2R", (.foliation .x)⟩, ⟨"leaf1", (.path .x)⟩, ⟨"leaf2", (.path .x)⟩, ⟨"leaf3", (.path .x)⟩, ⟨"leaf4", (.path .x)⟩],
    [⟨"KL09 Lemma 2.14 requires harmonic rectangles of width > M > 8; buffers width M/2", [0, 1, 2, 3, 4, 5], "adaptation required"⟩, ⟨"one leaf from each indicated buffer, all four pairwise disjoint", [2, 3, 4, 5, 6, 7, 8, 9], "demand"⟩],
    "KL09 Lemma 2.14 pp.579–580; exact-width-4/arbitrary-partial-foliation version is a separate required justification"⟩,
  ⟨"work_backwards", "def:280043528B9DE1A853DF62F8", [⟨"X", (.surface .x)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"C", (.path .x)⟩, ⟨"C1", (.path .x)⟩, ⟨"C2", (.path .x)⟩, ⟨"rt(C)", (.route .x)⟩, ⟨"rt(C1)", (.route .x)⟩, ⟨"rt(C2)", (.route .x)⟩, ⟨"k", .nat⟩, ⟨"delta_k(C)", (.path .xc)⟩, ⟨"Q_k(C1,C2)", (.rectangle .xc)⟩],
    [⟨"three good paths relative to A", [0, 1, 2, 3, 4], "demand"⟩, ⟨"rt(C1)=rt(C2)", [6, 7], "demand"⟩, ⟨"height(rt(C))=height(rt(C1))", [5, 6], "demand"⟩, ⟨"k in valid range and δ_k(C) contained in Q_k(C1,C2)", [8, 9, 10], "demand"⟩, ⟨"Q_k defined: disjoint parallel bounding paths with common compatible base and roof", [1, 3, 4, 6, 8, 10], "definition precondition"⟩],
    "D.3 conclusion rt(C)=rt(C1); proof of D.3 not supplied here"⟩,
  ⟨"galois_refinement", "cite:DED9A6F81117B70548D2AF87", [⟨"U", (.surface .x)⟩, ⟨"V", (.surface .y)⟩, ⟨"f", (.map .x .y)⟩, ⟨"N", .nat⟩, ⟨"S", (.surface .z)⟩, ⟨"h", (.map .z .x)⟩, ⟨"g", (.map .z .y)⟩, ⟨"degree(g)", .nat⟩],
    [⟨"f branched cover of degree N", [0, 1, 2, 3], "source hypothesis"⟩, ⟨"refinement ramifies only over critical values of f", [2, 6], "demand"⟩],
    "KL09 Proposition 3.1 p.584: factorization g=f∘h, Galois degree ≤N!"⟩,
  ⟨"galois_case_reuse", "def:B92BADD6C886D983E289A5DC", [⟨"X", (.surface .z)⟩, ⟨"Y", (.surface .y)⟩, ⟨"g", (.map .z .y)⟩, ⟨"D", .nat⟩, ⟨"B", (.compactFamily .y)⟩, ⟨"A", (.compactFamily .z)⟩, ⟨"Ahat", (.compactFamily .z)⟩, ⟨"d", .nat⟩, ⟨"n", .nat⟩, ⟨"F", (.foliation .z)⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"error", .scalar⟩],
    [⟨"proper holomorphic degree-D map; finite disjoint connected compact B contains critical values", [0, 1, 2, 3, 4], "demand"⟩, ⟨"A=components(g⁻¹(union B)); Ahat⊂A; g at most d-to-1 on union Ahat", [2, 4, 5, 6, 7], "demand"⟩, ⟨"n positive; oriented partial foliation; every leaf starts on Ahat, ends on A, visits ≥n−1 intermediate A components, does not cross its start", [5, 6, 8, 9], "demand"⟩, ⟨"target canonical WAD and finite topology error with indicated degree bound", [1, 3, 4, 10, 11], "demand"⟩],
    "D.2 for Galois case with d'=d·degree(h); replace error degree Dz by D! with uniform/monotone choice"⟩,
  ⟨"theorem_statement", "", [⟨"X", (.surface .x)⟩, ⟨"Y", (.surface .y)⟩, ⟨"g", (.map .x .y)⟩, ⟨"D", .nat⟩, ⟨"B", (.compactFamily .y)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"d", .nat⟩, ⟨"n", .nat⟩, ⟨"F", (.foliation .x)⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"chi", .integer⟩, ⟨"card", .nat⟩, ⟨"C", .scalar⟩, ⟨"width", .scalar⟩, ⟨"bound", .scalar⟩],
    [⟨"g proper holomorphic degree D, B finite disjoint compact connected contains all critical values", [0, 1, 2, 3, 4], "source hypothesis"⟩, ⟨"A components of preimage; Ahat subfamily; restricted fiber cardinality ≤d", [2, 4, 5, 6, 7], "source hypothesis"⟩, ⟨"F oriented partial foliation and leaf conditions (start, end, intermediate visits, no crossing of start)", [5, 6, 8, 9], "source hypothesis"⟩, ⟨"n>0; finite topology for finite error", [8, 11, 12], "implicit domain requirement"⟩],
    "width(F) ≤ boundD; statement, not established analytic truth"⟩,
  ⟨"leaf_binders", "", [⟨"F", (.foliation .x)⟩, ⟨"γ", (.path .x)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"start", (.compact .x)⟩, ⟨"end", (.compact .x)⟩, ⟨"n", .nat⟩],
    [⟨"for every γ in F, start∈Ahat and end∈A; ≥n−1 intermediate components; γ does not cross start", [0, 1, 2, 3, 4, 5, 6], "source hypothesis"⟩],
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
  ⟨"buffer_loss", "", [⟨"F_p", (.foliation .x)⟩, ⟨"B_L", (.foliation .x)⟩, ⟨"B_R", (.foliation .x)⟩, ⟨"Ftilde_p", (.foliation .x)⟩, ⟨"N", .nat⟩, ⟨"loss", .scalar⟩, ⟨"C", .scalar⟩],
    [⟨"buffers of width four at each side, or discard narrow fiber; width additive", [0, 1, 2, 3], "demand"⟩, ⟨"route count controlled, loss ≤8N and absorbed by topology/degree error", [4, 5, 6], "demand"⟩],
    "retained foliation and additive width-loss budget"⟩,
  ⟨"deck_overlap", "", [⟨"g", (.map .x .y)⟩, ⟨"σ", (.map .x .x)⟩, ⟨"σ0", (.map .xc .xc)⟩, ⟨"p", (.route .x)⟩, ⟨"q", (.route .x)⟩, ⟨"σp", (.route .x)⟩, ⟨"Qp", (.rectangle .xc)⟩, ⟨"Qq", (.rectangle .xc)⟩, ⟨"σQp", (.rectangle .xc)⟩, ⟨"class1", (.pathClass .xc)⟩, ⟨"class2", (.pathClass .xc)⟩],
    [⟨"g Galois; σ deck automorphism preserving compact family and orientation", [0, 1, 2], "demand"⟩, ⟨"oriented homotopy classes of σQp and Qq overlap/match in complement; literal phrase distinguished from point-set intersection", [6, 7, 8, 9, 10], "demand"⟩, ⟨"route equivariant under deck action", [1, 3, 5], "demand"⟩],
    "typed precondition for four-buffer choice"⟩,
  ⟨"choose_triple", "", [⟨"l1", (.path .x)⟩, ⟨"l2", (.path .x)⟩, ⟨"l3", (.path .x)⟩, ⟨"l4", (.path .x)⟩, ⟨"C", (.path .x)⟩, ⟨"C1", (.path .x)⟩, ⟨"C2", (.path .x)⟩, ⟨"δ", (.path .xc)⟩, ⟨"Q", (.rectangle .xc)⟩, ⟨"σp", (.route .x)⟩, ⟨"q", (.route .x)⟩],
    [⟨"four leaves pairwise disjoint, C1/C2 from one route pair and C from the other", [0, 1, 2, 3, 4, 5, 6, 9, 10], "demand"⟩, ⟨"choose triple with δ_k(C)⊂Q_k(C1,C2); not implied by type or mere trace intersection", [4, 5, 6, 7, 8], "demand"⟩],
    "explicit existential substitution for D.3 and hence σp=q, conditional on selection"⟩,
  ⟨"inject_canonical", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"Qtilde", (.rectangle .xc)⟩, ⟨"Pcan", (.rectangle .yc)⟩, ⟨"Wcan", (.wad .yc)⟩],
    [⟨"g0 unbranched covering on complements", [0], "source hypothesis consequence"⟩, ⟨"truncated rectangle maps injectively into corresponding canonical rectangle; canonical collar comparison after buffers", [0, 1, 2, 3], "demand"⟩],
    "injective restricted covering of retained little rectangle"⟩,
  ⟨"metric_length", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"ρY", (.metric .yc)⟩, ⟨"ρX", (.metric .xc)⟩, ⟨"Q", (.rectangle .xc)⟩, ⟨"n", .nat⟩, ⟨"length", .scalar⟩],
    [⟨"ρX is g0*ρY restricted to little rectangles; every retained leaf vertically crosses its n ordered segments", [0, 1, 2, 3, 4], "demand"⟩, ⟨"each segment has length ≥1 and counted intervals have disjoint interiors", [2, 3, 4, 5], "demand"⟩],
    "length≥n on retained leaves; metric pullback is not an immersion inverse-path restriction"⟩,
  ⟨"same_orientation", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"QtP", (.rectangle .xc)⟩, ⟨"QtQ", (.rectangle .xc)⟩, ⟨"σ", (.map .x .x)⟩, ⟨"p", (.route .x)⟩, ⟨"q", (.route .x)⟩, ⟨"σp", (.route .x)⟩],
    [⟨"Galois deck correspondence lifts overlapping same-orientation images; route implication from four-buffer selection and D.3", [0, 1, 2, 3, 4, 5, 6], "demand"⟩],
    "σp=q"⟩,
  ⟨"deck_count", "", [⟨"g", (.map .x .y)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"d", .nat⟩, ⟨"p", (.route .x)⟩, ⟨"q", (.route .x)⟩, ⟨"rectangles", (.rectangleFamily .xc)⟩, ⟨"m", .nat⟩],
    [⟨"deck-related route equality is equivalence; initial point in union Ahat; count stabilizers/sheets and at most one relevant rectangle per oriented lift", [0, 1, 2, 3, 4, 5], "demand"⟩, ⟨"at most d same-orientation sheets and two orientations", [2, 5, 6], "demand"⟩],
    "multiplicity ≤2d on retained rectangle union"⟩,
  ⟨"area", "", [⟨"g0", (.map .xc .yc)⟩, ⟨"rectangles", (.rectangleFamily .xc)⟩, ⟨"ρX", (.metric .xc)⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"m", .nat⟩, ⟨"area", .scalar⟩, ⟨"d", .nat⟩],
    [⟨"area formula on unbranched restriction; multiplicity bound ≤2d; canonical metric area equals norm of canonical WAD", [0, 1, 2, 3, 4, 6], "demand"⟩],
    "areaX ≤2d·norm(Wcan)"⟩,
  ⟨"length_area", "", [⟨"F", (.foliation .x)⟩, ⟨"ρ", (.metric .xc)⟩, ⟨"length", .scalar⟩, ⟨"area", .scalar⟩, ⟨"n", .nat⟩, ⟨"Wcan", (.wad .yc)⟩, ⟨"d", .nat⟩, ⟨"loss", .scalar⟩, ⟨"C", .scalar⟩, ⟨"bound", .scalar⟩, ⟨"originalF", (.foliation .x)⟩, ⟨"widthRet", .scalar⟩, ⟨"widthF", .scalar⟩, ⟨"trimWidth", .scalar⟩],
    [⟨"metric is admissible on retained family after normalization; length and area bounds apply to same leaf family", [0, 1, 2, 3, 4], "demand"⟩, ⟨"width discarded ≤C; if n≥1 a 1/n² bound implies 1/n bound", [4, 5, 6, 7, 8], "demand"⟩, ⟨"widthRet is the width of the union of retained route fibers; widthF≤trimWidth≤widthRet+loss", [0, 7, 10, 11, 12, 13], "demand"⟩],
    "width of original F ≤2d/n·norm(Wcan)+C; actual length-area derivation is a demand"⟩,
  ⟨"lift_compacts", "", [⟨"h", (.map .z .x)⟩, ⟨"g", (.map .x .y)⟩, ⟨"gz", (.map .z .y)⟩, ⟨"B", (.compactFamily .y)⟩, ⟨"A", (.compactFamily .x)⟩, ⟨"Ahat", (.compactFamily .x)⟩, ⟨"Az", (.compactFamily .z)⟩, ⟨"Ahz", (.compactFamily .z)⟩],
    [⟨"gz=g∘h, branch values of gz in union B; component refinement of inverse images, selection preserved", [0, 1, 2, 3, 4, 5, 6, 7], "demand"⟩],
    "Az, Ahz are families of components, not raw inverse-image point sets"⟩,
  ⟨"lift_foliation", "", [⟨"h", (.map .z .x)⟩, ⟨"F", (.foliation .x)⟩, ⟨"Fz", (.foliation .z)⟩, ⟨"fiberProduct", (.parameterizedLift .z .x)⟩, ⟨"allTracePaths", (.geometricRestriction .z .x)⟩, ⟨"A", (.compactFamily .z)⟩, ⟨"Ahat", (.compactFamily .z)⟩, ⟨"n", .nat⟩],
    [⟨"printed F-hat is undefined; explicit candidate is F (original or appropriate trimmed representative)", [1, 2], "repair reading"⟩, ⟨"parameterized leaf lifts under h preserve orientation and define simultaneous foliation; do not identify with all trace-contained paths", [0, 1, 2, 3, 4], "demand"⟩, ⟨"lifted start, end, number of intermediate distinct visits and no-crossing hypotheses", [2, 5, 6, 7], "demand"⟩],
    "candidate lifted Fz; all-trace restriction is separate intensional binder"⟩,
  ⟨"lift_degree_width", "", [⟨"h", (.map .z .x)⟩, ⟨"g", (.map .x .y)⟩, ⟨"gz", (.map .z .y)⟩, ⟨"m", .nat⟩, ⟨"d", .nat⟩, ⟨"dz", .nat⟩, ⟨"Ah", (.compactFamily .x)⟩, ⟨"Ahz", (.compactFamily .z)⟩, ⟨"F", (.foliation .x)⟩, ⟨"Fz", (.foliation .z)⟩, ⟨"w", .scalar⟩, ⟨"wz", .scalar⟩],
    [⟨"m=deg h positive; gz=g∘h; count fibers on selected inverse-image union", [0, 1, 2, 3, 4, 5, 6, 7], "demand"⟩, ⟨"unbranched leaf-lift width multiplicativity, branch locus handled at compact components", [0, 3, 8, 9, 10, 11], "demand"⟩],
    "width(Fz)=m·width(F); dz=d·m bounds selected multiplicity"⟩,
  ⟨"divide", "", [⟨"widthZ", .scalar⟩, ⟨"width", .scalar⟩, ⟨"m", .nat⟩, ⟨"n", .nat⟩, ⟨"d", .nat⟩, ⟨"dz", .nat⟩, ⟨"D", .nat⟩, ⟨"Dz", .nat⟩, ⟨"D!", .nat⟩, ⟨"errorZ", .scalar⟩, ⟨"error", .scalar⟩, ⟨"boundZ", .scalar⟩, ⟨"bound", .scalar⟩],
    [⟨"Galois case bound on widthZ; widthZ=m·width, dz=d·m, m≥1", [0, 1, 2, 3, 4, 5, 11], "demand"⟩, ⟨"Dz≤D!, nonnegative error and redefine C depending on D to dominate C(D!)/m", [2, 6, 7, 8, 9, 10], "demand"⟩],
    "width≤bound; final division and additive topology/degree budget are separate required steps"⟩
]

def wandererCalls : List Call := [
  ⟨"qa_context", "occ:BA9E5AF2C41990FE249A7FB7", "qa_context", [], []⟩,
  ⟨"route_def_C", "occ:537AA405009C55FE0B1B3DBE", "route_def_C", ["S", "R", "Ccut"], [["S", "R"], ["S", "R", "Ccut"]]⟩,
  ⟨"route_def_C1", "occ:537AA405009C55FE0B1B3DBE", "route_def_C1", ["S1", "R1", "C1cut"], [["S1", "R1"], ["S1", "R1", "C1cut"]]⟩,
  ⟨"route_def_C2", "occ:537AA405009C55FE0B1B3DBE", "route_def_C2", ["S2", "R2", "C2cut"], [["S2", "R2"], ["S2", "R2", "C2cut"]]⟩,
  ⟨"good_trim", "occ:808461F2B90A43B35EAB1FE2", "good_trim", ["trimS", "trimR", "trimCut"], [["trimS", "trimR"], ["trimS", "trimR", "trimCut"]]⟩,
  ⟨"little_rectangles", "occ:085B42F69F56264E37BDB8F1", "little_rectangles", ["p", "Fp", "FtP", "k", "Qp", "QtP", "A"], [["p", "Fp", "k", "A"], ["Fp", "FtP", "Qp", "QtP"]]⟩,
  ⟨"four_buffers", "occ:81A05C29BFB24C0E0D9FD994", "four_buffers", ["sigmaFp", "Fq", "sigmaLeft", "sigmaRight", "leftQ", "rightQ", "l1", "l2", "l3", "l4"], [["sigmaFp", "Fq", "sigmaLeft", "sigmaRight", "leftQ", "rightQ"], ["sigmaLeft", "sigmaRight", "leftQ", "rightQ", "l1", "l2", "l3", "l4"]]⟩,
  ⟨"work_backwards", "occ:3B8BF01C5ABC756D943CD048", "work_backwards", ["X", "A", "callC", "callC1", "callC2", "callRt", "callRt1", "callRt2", "k", "callDelta", "callRect"], [["X", "A", "callC", "callC1", "callC2"], ["callRt1", "callRt2"], ["callRt", "callRt1"], ["k", "callDelta", "callRect"], ["A", "callC1", "callC2", "callRt1", "k", "callRect"]]⟩,
  ⟨"galois_refinement", "occ:6C5E85B8826816D94488D11D", "galois_refinement", ["X", "Y", "g", "D", "Z", "h", "gz", "Dz"], [["X", "Y", "g", "D"], ["g", "gz"]]⟩,
  ⟨"galois_case_reuse", "occ:3041C913B2545087741E7814", "galois_case_reuse", ["Z", "Y", "gz", "Dz", "B", "Az", "Ahz", "dz", "n", "Fz", "Wcan", "constZ"], [["Z", "Y", "gz", "Dz", "B"], ["gz", "B", "Az", "Ahz", "dz"], ["Az", "Ahz", "n", "Fz"], ["Y", "Dz", "B", "Wcan", "constZ"]]⟩,
  ⟨"theorem_statement", "prose:theorem_statement", "theorem_statement", ["X", "Y", "g", "D", "B", "A", "Ah", "d", "n", "F", "Wcan", "chiY", "numB", "constD", "widthF", "boundD"], [["X", "Y", "g", "D", "B"], ["g", "B", "A", "Ah", "d"], ["A", "Ah", "n", "F"], ["n", "chiY", "numB"]]⟩,
  ⟨"leaf_binders", "prose:leaf_binders", "leaf_binders", ["F", "leaf", "Ah", "A", "start", "finish", "n"], [["F", "leaf", "Ah", "A", "start", "finish", "n"]]⟩,
  ⟨"route_prefix", "prose:route_prefix", "route_prefix", ["S", "R", "Ccut", "k", "prefix", "later", "earlier", "parallelClass", "delta", "rtC"], [["S", "R", "Ccut", "k", "prefix", "later", "earlier"], ["prefix", "later", "earlier", "parallelClass", "delta"]]⟩,
  ⟨"work_backwards_statement", "prose:work_backwards_statement", "work_backwards_statement", ["X", "A", "C", "C1", "C2", "rtC", "rtC1", "rtC2", "k", "delta", "Q12"], [["X", "A", "C", "C1", "C2"], ["rtC1", "rtC2"], ["rtC", "rtC1"], ["k", "delta", "Q12"], ["A", "C1", "C2", "rtC1", "k", "Q12"]]⟩,
  ⟨"trim", "prose:trim", "trim", ["F", "A", "Ah", "leaf", "trimLeaf", "n", "Ft", "widthF", "trimWidth"], [["F", "A", "Ah", "leaf", "n"], ["F", "leaf", "trimLeaf", "Ft"], ["F", "Ft", "widthF", "trimWidth"]]⟩,
  ⟨"route_partition", "prose:route_partition", "route_partition", ["Ft", "p", "Fp", "muP", "A", "numRoutes"], [["Ft", "p", "Fp", "A"], ["Fp", "muP"], ["Ft", "A", "numRoutes"]]⟩,
  ⟨"buffer_loss", "prose:buffer_loss", "buffer_loss", ["Fp", "leftP", "rightP", "FtP", "numRoutes", "loss", "constD"], [["Fp", "leftP", "rightP", "FtP"], ["numRoutes", "loss", "constD"]]⟩,
  ⟨"deck_overlap", "prose:deck_overlap", "deck_overlap", ["g", "sigma", "sigma0", "p", "q", "sigmaP", "Qp", "Qq", "sigmaQp", "classSigma", "classQ"], [["g", "sigma", "sigma0"], ["Qp", "Qq", "sigmaQp", "classSigma", "classQ"], ["sigma", "p", "sigmaP"]]⟩,
  ⟨"choose_triple", "prose:choose_triple", "choose_triple", ["l1", "l2", "l3", "l4", "callC", "callC1", "callC2", "callDelta", "callRect", "sigmaP", "q"], [["l1", "l2", "l3", "l4", "callC", "callC1", "callC2", "sigmaP", "q"], ["callC", "callC1", "callC2", "callDelta", "callRect"]]⟩,
  ⟨"inject_canonical", "prose:inject_canonical", "inject_canonical", ["g0", "QtP", "canonicalRect", "Wcan"], [["g0"], ["g0", "QtP", "canonicalRect", "Wcan"]]⟩,
  ⟨"metric_length", "prose:metric_length", "metric_length", ["g0", "rhoY", "rhoX", "QtP", "n", "rhoLength"], [["g0", "rhoY", "rhoX", "QtP", "n"], ["rhoX", "QtP", "n", "rhoLength"]]⟩,
  ⟨"same_orientation", "prose:same_orientation", "same_orientation", ["g0", "QtP", "QtQ", "sigma", "p", "q", "sigmaP"], [["g0", "QtP", "QtQ", "sigma", "p", "q", "sigmaP"]]⟩,
  ⟨"deck_count", "prose:deck_count", "deck_count", ["g", "Ah", "d", "p", "q", "rectUnion", "mult"], [["g", "Ah", "d", "p", "q", "rectUnion"], ["d", "rectUnion", "mult"]]⟩,
  ⟨"area", "prose:area", "area", ["g0", "rectUnion", "rhoX", "Wcan", "mult", "areaX", "d"], [["g0", "rectUnion", "rhoX", "Wcan", "mult", "d"]]⟩,
  ⟨"length_area", "prose:length_area", "length_area", ["Fret", "rhoX", "rhoLength", "areaX", "n", "Wcan", "d", "loss", "constD", "boundD", "F", "widthRet", "widthF", "trimWidth"], [["Fret", "rhoX", "rhoLength", "areaX", "n"], ["n", "Wcan", "d", "loss", "constD"], ["Fret", "loss", "F", "widthRet", "widthF", "trimWidth"]]⟩,
  ⟨"lift_compacts", "prose:lift_compacts", "lift_compacts", ["h", "g", "gz", "B", "A", "Ah", "Az", "Ahz"], [["h", "g", "gz", "B", "A", "Ah", "Az", "Ahz"]]⟩,
  ⟨"lift_foliation", "prose:lift_foliation", "lift_foliation", ["h", "F", "Fz", "lift", "restriction", "Az", "Ahz", "n"], [["F", "Fz"], ["h", "F", "Fz", "lift", "restriction"], ["Fz", "Az", "Ahz", "n"]]⟩,
  ⟨"lift_degree_width", "prose:lift_degree_width", "lift_degree_width", ["h", "g", "gz", "m", "d", "dz", "Ah", "Ahz", "F", "Fz", "widthF", "widthFz"], [["h", "g", "gz", "m", "d", "dz", "Ah", "Ahz"], ["h", "m", "F", "Fz", "widthF", "widthFz"]]⟩,
  ⟨"divide", "prose:divide", "divide", ["widthFz", "widthF", "m", "n", "d", "dz", "D", "Dz", "factD", "constZ", "constD", "boundZ", "boundD"], [["widthFz", "widthF", "m", "n", "d", "dz", "boundZ"], ["m", "D", "Dz", "factD", "constZ", "constD"]]⟩
]

def wandererAtoms : List AtomicRow := [
  ⟨"occ:BA9E5AF2C41990FE249A7FB7", 0, 2344, 2344, 84, ["cite:DED9A6F81117B70548D2AF87"], ["qa_context"]⟩,
  ⟨"occ:537AA405009C55FE0B1B3DBE", 0, 2370, 2370, 80, ["cite:DED9A6F81117B70548D2AF87"], ["route_def_C", "route_def_C1", "route_def_C2"]⟩,
  ⟨"occ:808461F2B90A43B35EAB1FE2", 0, 2390, 2390, 110, ["cite:DED9A6F81117B70548D2AF87"], ["good_trim"]⟩,
  ⟨"occ:085B42F69F56264E37BDB8F1", 0, 2391, 2391, 471, ["cite:DED9A6F81117B70548D2AF87"], ["little_rectangles"]⟩,
  ⟨"occ:81A05C29BFB24C0E0D9FD994", 0, 2393, 2393, 196, ["cite:DED9A6F81117B70548D2AF87"], ["four_buffers"]⟩,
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
-- END WANDERERS SOURCE TABLE

def wandererPackage : Package :=
  ⟨wandererBinders, wandererSignatures, wandererCalls, wandererAtoms, wandererProse⟩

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
    wandererBinders.length = 111 ∧ wandererCalls.length = 29 ∧
    wandererProse.length = 19 := by
  decide +kernel

theorem distinct_lift_and_restriction :
    binderType wandererPackage "lift" = some (.parameterizedLift .z .x) ∧
    binderType wandererPackage "restriction" = some (.geometricRestriction .z .x) ∧
    Ty.parameterizedLift .z .x ≠ Ty.geometricRestriction .z .x := by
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

end KKLSectionBoundaryMap
