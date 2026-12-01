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
  | graphBase | graphClone | gate | gate0 | gateK | gateLast | gateNext | active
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
  | digraph (c : Carrier) | vertexSet (c : Carrier)
  | graphVertex (c : Carrier) | directedPath (c : Carrier) | directedEdge (c : Carrier)
  | vectorSpace (c : Carrier) | eigenweight (c : Carrier)
  | columnOperator (source target : Carrier) | rowSourceOperator (rows columns : Carrier)
  | vertexSetFamily | eigenweightFamily | realFunction | realPairFunction
  | returnMatrixFamily | rowOperatorFamily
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

/-! The fast branch is a certificate of distinct numeric fingerprints.
    A collision or an incompletely sorted list falls back to the exact
    equality check. The specification below proves that no duplicate can
    pass either branch. All recursion for the fast sort is on explicit
    natural-number fuel; there is no runtime-only string comparison. -/
private def keyCode (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun n b => 257 * n + b.toNat + 1) 1

private def mergeCodes : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeCodes fuel xs (y :: ys)
    else y :: mergeCodes fuel (x :: xs) ys

private theorem mergeCodes_perm (fuel : Nat) (xs ys : List Nat) :
    (mergeCodes fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ fuel ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => simpa [mergeCodes] using (List.Perm.refl (x :: xs))
      | cons y ys =>
        simp only [mergeCodes]
        split
        · exact List.Perm.cons x (ih xs (y :: ys))
        · exact (List.Perm.cons y (ih (x :: xs) ys)).trans
            (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm

private def sortCodes : Nat → List Nat → List Nat
  | 0, xs => xs
  | fuel + 1, xs =>
    if xs.length ≤ 1 then xs else
      let k := xs.length / 2
      mergeCodes xs.length (sortCodes fuel (xs.take k)) (sortCodes fuel (xs.drop k))

private theorem sortCodes_perm (fuel : Nat) (xs : List Nat) :
    (sortCodes fuel xs).Perm xs := by
  induction fuel generalizing xs with
  | zero => exact List.Perm.refl _
  | succ fuel ih =>
    simp only [sortCodes]
    split
    · exact List.Perm.refl _
    · let k := xs.length / 2
      have hp := (mergeCodes_perm xs.length
          (sortCodes fuel (xs.take k)) (sortCodes fuel (xs.drop k))).trans
        ((ih (xs.take k)).append (ih (xs.drop k)))
      simpa [k] using hp

private def strictCodes : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && strictCodes (y :: rest)

private theorem strictCodes_pairwise (xs : List Nat)
    (h : strictCodes xs = true) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hh : x < y ∧ strictCodes (y :: ys) = true := by
        simpa [strictCodes] using h
      have ht := ih hh.2
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hh.1
      · exact Nat.lt_trans hh.1 ((List.pairwise_cons.mp ht).1 z hz)

private def exactUnique {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && exactUnique xs

private theorem exactUnique_spec {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) : exactUnique xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [exactUnique]
  | cons x xs ih => simp [exactUnique, List.nodup_cons, ih]

def unique (xs : List String) : Bool :=
  strictCodes (sortCodes xs.length (xs.map keyCode)) || exactUnique xs

private theorem unique_spec (xs : List String) : unique xs = true ↔ xs.Nodup := by
  rw [unique, Bool.or_eq_true_iff]
  constructor
  · intro h
    rcases h with hc | he
    · have hp : (sortCodes xs.length (xs.map keyCode)).Nodup :=
        (strictCodes_pairwise _ hc).imp (fun hlt => Nat.ne_of_lt hlt)
      have hm : (xs.map keyCode).Nodup := (sortCodes_perm _ _).nodup hp
      exact List.Pairwise.of_map keyCode
        (fun a b hn hab => hn (congrArg keyCode hab)) hm
    · exact (exactUnique_spec _).mp he
  · intro h
    exact Or.inr ((exactUnique_spec _).mpr h)

example : keyCode "z" = 380 := by decide +kernel
example : strictCodes (sortCodes 3 (["z", "a", "b"].map keyCode)) = true := by
  decide +kernel
example : strictCodes (sortCodes 3 (["z", "a", "z"].map keyCode)) = false := by
  decide +kernel

example : unique ["z", "a", "z"] = false := by decide +kernel
example : unique ["z", "a", "b"] = true := by decide +kernel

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

/-- The original table requires identical ordered site-ID lists and unique
    IDs. Thus the binding of a site is precisely the corresponding entry,
    and a lockstep traversal avoids a fresh linear search at every site. -/
private def validSymbolPairs (p : Package) :
    List SymbolSite → List SymbolBinding → Bool
  | [], [] => true
  | s :: ss, b :: bs =>
    s.id == b.id && binderType p b.actual == some s.expected &&
    validSymbolPairs p ss bs
  | _, _ => false

def validSymbolTable (p : Package) : Bool :=
  unique (p.symbols.map (·.id)) &&
  validSymbolPairs p p.symbols p.symbolBindings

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
  ⟨"D1_inputs", 59, "967e9360e9fcb2879f57237278a774e0ef9f4fb8c2aed6abab9104ae2cceced6", ["prose:theorem_statement"], [], [⟨"X", [⟨"D1.map:01", "X", (.surface .x)⟩]⟩, ⟨"Y", [⟨"D1.map:02", "Y", (.surface .y)⟩]⟩, ⟨"g\\colon X\\to Y", [⟨"D1.map:03", "g", (.map .x .y)⟩, ⟨"D1.map:01", "X", (.surface .x)⟩, ⟨"D1.map:02", "Y", (.surface .y)⟩]⟩, ⟨"D", [⟨"D1.map:06", "D", .nat⟩]⟩, ⟨"\\mathcal{B}", [⟨"D1.compacts:01", "B", (.compactFamily .y)⟩]⟩, ⟨"Y", [⟨"D1.map:02", "Y", (.surface .y)⟩]⟩, ⟨"g", [⟨"D1.map:03", "g", (.map .x .y)⟩]⟩, ⟨"\\mathcal{A}", [⟨"D1.compacts:06", "A", (.compactFamily .x)⟩]⟩, ⟨"g\\invp\\bigcup\\mathcal{B}", [⟨"D1.compacts:07", "preB", (.pointSet .x)⟩, ⟨"D1.map:03", "g", (.map .x .y)⟩, ⟨"D1.compacts:03", "unionB", (.pointSet .y)⟩, ⟨"D1.compacts:01", "B", (.compactFamily .y)⟩]⟩, ⟨"\\hat{\\mathcal{A}}\\subset\\mathcal{A}", [⟨"D1.compacts:10", "Ah", (.compactFamily .x)⟩, ⟨"D1.compacts:06", "A", (.compactFamily .x)⟩]⟩, ⟨"g\\colon\\bigcup\\hat{\\mathcal{A}}\\to\\bigcup\\mathcal{B}", [⟨"D1.compacts:12", "selectedMap", (.restrictedMap .x .y)⟩, ⟨"D1.compacts:13", "unionAh", (.pointSet .x)⟩, ⟨"D1.compacts:10", "Ah", (.compactFamily .x)⟩, ⟨"D1.compacts:03", "unionB", (.pointSet .y)⟩, ⟨"D1.compacts:01", "B", (.compactFamily .y)⟩]⟩, ⟨"d", [⟨"D1.compacts:17", "d", .nat⟩]⟩]⟩,
  ⟨"D1_leaves", 48, "8d18face05ce967bf75b0b9d2c4900e79b7bb290c4ffcc6494a3383a01eb0b54", ["prose:leaf_binders"], [], [⟨"\\mathcal{F}", [⟨"D1.foliation:01", "F", (.foliation .x)⟩]⟩, ⟨"X", [⟨"D1.foliation:02", "X", (.surface .x)⟩]⟩, ⟨"\\mathcal{F}", [⟨"D1.foliation:01", "F", (.foliation .x)⟩]⟩, ⟨"\\hat{\\mathcal{A}}", [⟨"D1.foliation:05", "Ah", (.compactFamily .x)⟩]⟩, ⟨"\\mathcal{A}", [⟨"D1.foliation:07", "A", (.compactFamily .x)⟩]⟩, ⟨"n-1", [⟨"D1.foliation:08", "minVisits", .nat⟩, ⟨"D1.foliation:09", "n", .nat⟩]⟩, ⟨"\\mathcal{A}", [⟨"D1.foliation:07", "A", (.compactFamily .x)⟩]⟩, ⟨"\\hat{\\mathcal{A}}", [⟨"D1.foliation:05", "Ah", (.compactFamily .x)⟩]⟩]⟩,
  ⟨"D2_bound", 2, "985500e77e403ea015231bf103469156341372757efaf3e2c08561563ecf64d6", [], [], [⟨"\\left\\|\\mathcal{W}(\\mathcal{F})\\right\\|\\leq\\frac{2d}{n}\\left\\|W_{\\operatorname{can}}^{h+v}(Y\\setminus\\bigcup\\mathcal{B})\\right\\|+C(|\\chi(Y)|,|\\mathcal{B}|,D)", [⟨"D2.inequality:01", "widthF", .scalar⟩, ⟨"D2.inequality:02", "F", (.foliation .x)⟩, ⟨"D2.inequality:03", "twoD", .nat⟩, ⟨"D2.inequality:04", "d", .nat⟩, ⟨"D2.inequality:05", "n", .nat⟩, ⟨"D2.inequality:06", "wadNorm", .scalar⟩, ⟨"D2.inequality:07", "Wcan", (.wad .yc)⟩, ⟨"D2.inequality:08", "Yc", (.surface .yc)⟩, ⟨"D2.inequality:09", "Y", (.surface .y)⟩, ⟨"D2.inequality:10", "unionB", (.pointSet .y)⟩, ⟨"D2.inequality:11", "B", (.compactFamily .y)⟩, ⟨"D2.inequality:12", "errorFunction", .errorFunction⟩, ⟨"D2.inequality:13", "constD", .scalar⟩, ⟨"D2.inequality:14", "absChiY", .nat⟩, ⟨"D2.inequality:15", "chiY", .integer⟩, ⟨"D2.inequality:09", "Y", (.surface .y)⟩, ⟨"D2.inequality:17", "numB", .nat⟩, ⟨"D2.inequality:11", "B", (.compactFamily .y)⟩, ⟨"D2.inequality:19", "D", .nat⟩, ⟨"D2.inequality:20", "boundD", .scalar⟩]⟩]⟩,
  ⟨"route_reference", 30, "08a82ef154501d078e8171a2c856cba5aa473f50c1ef72844669ab9cf6e47063", ["prose:route_prefix"], ["occ:537AA405009C55FE0B1B3DBE"], []⟩,
  ⟨"D3_statement", 19, "f75b340e6a3a58551000a96a85b25bdabb32ee2c7a38a97ecd54ba07922ef358", ["prose:work_backwards_statement"], [], [⟨"C", [⟨"D3.paths:01", "C", (.path .x)⟩]⟩, ⟨"C_{1}", [⟨"D3.paths:02", "C1", (.path .x)⟩]⟩, ⟨"C_{2}", [⟨"D3.paths:03", "C2", (.path .x)⟩]⟩, ⟨"X", [⟨"D3.paths:04", "X", (.surface .x)⟩]⟩, ⟨"\\mathcal{A}", [⟨"D3.paths:05", "A", (.compactFamily .x)⟩]⟩, ⟨"\\operatorname{rt} C_{1}=\\operatorname{rt} C_{2}", [⟨"D3.routes:01", "rtC1", (.route .x)⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩, ⟨"D3.routes:03", "rtC2", (.route .x)⟩, ⟨"D3.paths:03", "C2", (.path .x)⟩]⟩, ⟨"|\\operatorname{rt} C|=|\\operatorname{rt} C_{1}|", [⟨"D3.routes:05", "rtC", (.route .x)⟩, ⟨"D3.paths:01", "C", (.path .x)⟩, ⟨"D3.routes:01", "rtC1", (.route .x)⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩]⟩, ⟨"\\delta_{k}(C)\\subset Q_{k}(C_{1},C_{2})", [⟨"D3.routes:09", "delta", (.path .xc)⟩, ⟨"D3.routes:10", "kLemma", .nat⟩, ⟨"D3.paths:01", "C", (.path .x)⟩, ⟨"D3.routes:12", "Q12", (.rectangle .xc)⟩, ⟨"D3.routes:10", "kLemma", .nat⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩, ⟨"D3.paths:03", "C2", (.path .x)⟩]⟩, ⟨"\\operatorname{rt} C=\\operatorname{rt} C_{1}", [⟨"D3.routes:05", "rtC", (.route .x)⟩, ⟨"D3.paths:01", "C", (.path .x)⟩, ⟨"D3.routes:01", "rtC1", (.route .x)⟩, ⟨"D3.paths:02", "C1", (.path .x)⟩]⟩]⟩,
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

/-- Some packages enumerate printed sites first, followed by implicit call
    operands. In that case all three raw binding tests can be checked in a
    single traversal of the actual prefix. The older lookup test remains
    available for transcripts that reuse a previously bound site. -/
private def validRawMathPrefix (p : Package) :
    List RawMathBinding → List SymbolSite → List SymbolBinding → Bool
  | [], _, _ => true
  | b :: bs, s :: ss, t :: ts =>
    b.site == s.id && b.ty == s.expected &&
    b.site == t.id && b.actual == t.actual &&
    binderType p b.actual == some b.ty && validRawMathPrefix p bs ss ts
  | _, _, _ => false

def validLockedTranscript (p : Package) (cs : List RawSourceClause) : Bool :=
  unique (cs.map (·.name)) &&
  (cs.flatMap (·.prose) == p.prose.map (·.origin)) &&
  (cs.flatMap (·.atoms) == p.atoms.map (·.id)) &&
  cs.all (fun c => decide (0 < c.events) && c.digest.length == 64 &&
    c.mathUses.all (fun m => !m.formula.isEmpty && !m.bindings.isEmpty)) &&
  (validRawMathPrefix p (cs.flatMap (fun c => c.mathUses.flatMap (·.bindings)))
      p.symbols p.symbolBindings ||
    cs.all (fun c => c.mathUses.all (fun m => m.bindings.all (validRawMathBinding p))))

theorem locked_wanderers_transcript_typed :
    validLockedTranscript wandererPackage lockedWanderersTranscript = true := by
  decide +kernel

theorem wanderers_source_section_with_transcript :
    WanderersSectionMap ∧
      validLockedTranscript wandererPackage lockedWanderersTranscript = true :=
  ⟨wanderers_source_section, locked_wanderers_transcript_typed⟩


/-! Appendix C: literal graph/clone, printed positive-weight demands,
    and the separately archived negative-weight correction. -/
-- BEGIN CLONING SOURCE TABLE
def cloneBinders : List Binder := [
  ⟨"A", (.digraph .graphBase), "C graph", "fixed finite directed multigraph; source A"⟩,
  ⟨"V", (.vertexSet .graphBase), "C graph", "vertex set of A"⟩,
  ⟨"E", (.vertexSet .gate), "C cross section", "fixed subset of V; gate marking"⟩,
  ⟨"N", .nat, "C cross section", "fixed crossing bound N"⟩,
  ⟨"Nminus1", .nat, "C cross section", "N−1 (natural path length)"⟩,
  ⟨"basePath", (.directedPath .graphBase), "C cross section ∀ path", "arbitrary directed edge-occurrence path in A of length N−1"⟩,
  ⟨"baseEdge", (.directedEdge .graphBase), "C cross section ∀ edge", "arbitrary edge occurrence in A"⟩,
  ⟨"n", .nat, "C clone ∀ n", "arbitrary clone delay"⟩,
  ⟨"nPlus1", .nat, "C clone", "n+1 layer count"⟩,
  ⟨"An", (.digraph .graphClone), "C clone", "literal graph replacing E by n+1 tagged copies, retaining all outside edges"⟩,
  ⟨"Vn", (.vertexSet .graphClone), "C clone", "vertex set of An"⟩,
  ⟨"layers", .vertexSetFamily, "C clone", "ordered family (E_i)_{0≤i≤n}, distinct tagged copies of E"⟩,
  ⟨"E0", (.vertexSet .gate0), "C clone", "initial gate copy"⟩,
  ⟨"En", (.vertexSet .gateLast), "C clone", "last gate copy"⟩,
  ⟨"k", .nat, "C clone ∀ k", "layer index subject to displayed bound"⟩,
  ⟨"Ek", (.vertexSet .gateK), "C clone", "k-th tagged gate"⟩,
  ⟨"kPlus1", .nat, "C clone", "successor of k"⟩,
  ⟨"EkNext", (.vertexSet .gateNext), "C clone", "(k+1)-st gate"⟩,
  ⟨"A0", (.digraph .graphBase), "C clone", "delay-zero clone identified with A"⟩,
  ⟨"gateVertex", (.graphVertex .gate), "C clone ∀ gate vertex", "arbitrary original gate vertex"⟩,
  ⟨"chainVertex", (.graphVertex .gateK), "C clone ∀ k<n", "k-th copy of gateVertex"⟩,
  ⟨"chainNext", (.graphVertex .gateNext), "C clone", "next copy of same gate vertex"⟩,
  ⟨"RV", (.vectorSpace .graphBase), "C pushforward", "real column vectors indexed by V"⟩,
  ⟨"T", (.columnOperator .graphBase .graphBase), "C pushforward", "pushforward incidence on RV; target row / source column"⟩,
  ⟨"Tn", (.columnOperator .graphClone .graphClone), "C pushforward", "pushforward incidence on clone vertex basis"⟩,
  ⟨"T0", (.columnOperator .graphBase .graphBase), "C pushforward", "delay-zero incidence"⟩,
  ⟨"RVn", (.vectorSpace .graphClone), "C Perron", "real column vector space indexed by Vn"⟩,
  ⟨"lambdaN", .scalar, "C Perron", "positive Perron root of Tn"⟩,
  ⟨"vn", (.eigenweight .graphClone), "C Perron", "positive normalized pushforward right eigenvector on Vn; source leaves normalization unspecified"⟩,
  ⟨"x0", (.graphVertex .gate0), "C chain ∀ x", "arbitrary x∈E0"⟩,
  ⟨"yk", (.graphVertex .gateK), "C chain", "copy of x0 in Ek"⟩,
  ⟨"weightY", .scalar, "C chain", "vn(yk), printed at both sides of equality"⟩,
  ⟨"weightX", .scalar, "C chain", "vn(x0), not the second printed y"⟩,
  ⟨"lambdaPrinted", .scalar, "C chain notation defect", "unsubscripted lambda in printed recurrence; candidate lambdaN"⟩,
  ⟨"powerPrinted", .scalar, "C chain", "lambdaPrinted^k"⟩,
  ⟨"printedProduct", .scalar, "C chain", "lambdaPrinted^k * vn(yk)"⟩,
  ⟨"longPath", (.directedPath .graphClone), "C n-step ∀ path", "arbitrary length-n clone path ending in E0"⟩,
  ⟨"kStart", .nat, "C n-step", "start layer of longPath, bound 0≤k≤N"⟩,
  ⟨"EkStart", (.vertexSet .gateK), "C n-step", "E_{kStart}"⟩,
  ⟨"xStart", (.graphVertex .gateK), "C reduced edge", "start x of longPath, in EkStart"⟩,
  ⟨"yEnd", (.graphVertex .gate0), "C reduced edge", "endpoint y of longPath in E0"⟩,
  ⟨"xPrime", (.graphVertex .gate0), "C reduced edge", "initial gate vertex x' corresponding to xStart"⟩,
  ⟨"edgeHat", (.directedEdge .gate0), "C reduced edge", "one edge occurrence x'→y indexed by longPath, label kStart"⟩,
  ⟨"hatAn", (.digraph .gate0), "C reduced graph", "labelled n-step return graph on E0; preserve path multiplicity"⟩,
  ⟨"hatA", (.digraph .gate0), "C reduced graph", "identified stable labelled graph for n>N"⟩,
  ⟨"lambda", .scalar, "C reduced weights ∀ lambda>0", "arbitrary positive trial spectral parameter"⟩,
  ⟨"weightPlus", .scalar, "C reduced weights", "positive lambda^k label weight"⟩,
  ⟨"hatTplus", (.columnOperator .gate0 .gate0), "C reduced weights", "printed positive-power pushforward on stable graph"⟩,
  ⟨"vn0", (.eigenweight .gate0), "C restriction", "vn restricted to E0, not yet gate-normalized"⟩,
  ⟨"lambdaNpow", .scalar, "C eigen equation", "actual clone root lambdaN^n"⟩,
  ⟨"hatTplusAtRoot", (.columnOperator .gate0 .gate0), "C printed eigen equation", "hatTplus evaluated at lambdaN"⟩,
  ⟨"hPlus", .realFunction, "C printed eigen equation", "lambda ↦ Perron root of positive-weight reduced operator"⟩,
  ⟨"hatVplus", .eigenweightFamily, "C printed eigen equation", "lambda ↦ normalized Perron vector of positive-weight reduced operator on E0, if defined"⟩,
  ⟨"hAtRoot", .scalar, "C printed eigen equation", "hPlus(lambdaN)"⟩,
  ⟨"hatVAtRoot", (.eigenweight .gate0), "C printed eigen equation", "hatVplus(lambdaN)"⟩,
  ⟨"hAtOne", .scalar, "C C.5", "hPlus(1)"⟩,
  ⟨"hatVOne", (.eigenweight .gate0), "C C.1", "hatVplus(1)"⟩,
  ⟨"hatTOne", (.columnOperator .gate0 .gate0), "C C.3–C.5", "unweighted reduced matrix hatTplus(1)"⟩,
  ⟨"lambdaPowN", .scalar, "C C.3–C.4", "trial lambda^N"⟩,
  ⟨"lambdaPowNn", .scalar, "C abstract root proof", "trial lambda^n"⟩,
  ⟨"scaledTOne", (.columnOperator .gate0 .gate0), "C C.3–C.4", "lambda^N times unweighted matrix"⟩,
  ⟨"hTrial", .scalar, "C abstract root proof", "hPlus(lambda)"⟩,
  ⟨"hOneTimesPow", .scalar, "C upper bound", "hPlus(1) lambda^N"⟩,
  ⟨"derPow", .scalar, "C derivative comparison", "derivative d/dlambda(lambda^n)"⟩,
  ⟨"derH", .scalar, "C derivative comparison", "hPlus'(lambda)"⟩,
  ⟨"largeN", .nat, "C abstract root proof", "threshold for unique positive root of abstract plus equation; requires strict return entropy"⟩,
  ⟨"abstractRoot", .scalar, "C abstract root proof", "unique root of hPlus(t)=t^n, NOT identified with lambdaN"⟩,
  ⟨"lambdaLog", .scalar, "C logarithmic reformulation", "positive trial parameter in logarithmic equation; independent from actual root"⟩,
  ⟨"alphaN", .scalar, "C logarithmic reformulation", "1/n for positive n"⟩,
  ⟨"hLog", .scalar, "C logarithmic reformulation", "hPlus(lambdaLog)"⟩,
  ⟨"logH", .scalar, "C logarithmic reformulation", "log(hPlus(lambdaLog))"⟩,
  ⟨"logLambda", .scalar, "C logarithmic reformulation", "log(lambdaLog)"⟩,
  ⟨"alphaLogH", .scalar, "C logarithmic reformulation", "alphaN * logH"⟩,
  ⟨"alpha", .scalar, "C IFT ∀ alpha near 0", "independent real coordinate alpha, not restricted to reciprocals"⟩,
  ⟨"g", .realPairFunction, "C IFT", "(alpha,t) ↦ alpha log hPlus(t)−log t"⟩,
  ⟨"g01", .scalar, "C IFT", "g(0,1)"⟩,
  ⟨"dAlphaG", .scalar, "C IFT", "partial_alpha g(0,1)"⟩,
  ⟨"dLambdaG", .scalar, "C IFT", "partial_lambda g(0,1)"⟩,
  ⟨"logH1", .scalar, "C IFT", "log hPlus(1)"⟩,
  ⟨"lambdaBranch", .realFunction, "C IFT", "local solution function of alpha through (0,1) for abstract positive-weight equation"⟩,
  ⟨"lambdaBranchVal", .scalar, "C IFT", "lambdaBranch(alpha)"⟩,
  ⟨"lambdaBranchZero", .scalar, "C IFT", "lambdaBranch(0)"⟩,
  ⟨"lambdaBranchDer", .scalar, "C IFT", "lambdaBranch'(0)"⟩,
  ⟨"actualRootMinus1", .scalar, "C printed asymptotic", "lambdaN−1; actual clone root"⟩,
  ⟨"abstractRootMinus1", .scalar, "C abstract asymptotic", "abstractRoot−1"⟩,
  ⟨"asymptoticRhs", .scalar, "C asymptotic", "log hPlus(1)/n, n>0"⟩,
  ⟨"outside", (.vertexSet .active), "C correction", "complement V\\E"⟩,
  ⟨"rowN", (.rowSourceOperator .graphBase .graphBase), "C correction", "row-source incidence transpose of T"⟩,
  ⟨"Q", (.rowSourceOperator .active .active), "C correction", "outside-to-outside incidence block Q"⟩,
  ⟨"C", (.rowSourceOperator .active .gate), "C correction", "outside-to-gate incidence block C"⟩,
  ⟨"D", (.rowSourceOperator .gate .active), "C correction", "gate-to-outside incidence block D"⟩,
  ⟨"returnK", .nat, "C correction", "maximum first-return length bounded by crossing bound"⟩,
  ⟨"returnBlocks", .returnMatrixFamily, "C correction", "R_j=D Q^(j−2) C, j≥2; counts edge-occurrence returns"⟩,
  ⟨"H", .rowOperatorFamily, "C correction", "t ↦ Σ_j t^(−j) R_j, row-source negative powers"⟩,
  ⟨"HAtRoot", (.rowSourceOperator .gate .gate), "C correction", "H(lambdaN)"⟩,
  ⟨"HOne", (.rowSourceOperator .gate .gate), "C correction", "H(1)"⟩,
  ⟨"rhoR", .scalar, "C correction", "spectral radius of H(1)"⟩,
  ⟨"rhoHAtRoot", .scalar, "C correction", "spectral radius of H(lambdaN)"⟩,
  ⟨"HColAtRoot", (.columnOperator .gate .gate), "C correction", "transpose H(lambdaN)"⟩,
  ⟨"rowClone", (.rowSourceOperator .graphClone .graphClone), "C correction", "row-source incidence of actual An"⟩,
  ⟨"p", (.eigenweight .graphClone), "C correction", "positive right Perron vector for rowClone (future weights)"⟩,
  ⟨"q", (.eigenweight .graphClone), "C correction", "positive right Perron vector for Tn (incoming weights)"⟩,
  ⟨"p0", (.eigenweight .gate0), "C correction", "restriction of p normalized on E0"⟩,
  ⟨"q0", (.eigenweight .gate0), "C correction", "restriction of q normalized on E0"⟩,
  ⟨"pGate", (.eigenweight .gate), "C correction", "p0 transported along tagged copy bijection E0→E"⟩,
  ⟨"qGate", (.eigenweight .gate), "C correction", "q0 transported along tagged copy bijection E0→E"⟩,
  ⟨"pLimit", (.eigenweight .gate), "C correction", "positive gate-normalized Perron vector of HOne"⟩,
  ⟨"qLimit", (.eigenweight .gate), "C correction", "positive gate-normalized Perron vector of transpose HOne"⟩,
  ⟨"negPower", .scalar, "C correction", "lambdaN^(−kStart)"⟩,
  ⟨"counterGraph", (.digraph .graphBase), "C archived counterexample", "three-vertex graph with edge occurrences e→a,a→e,a→b,b→e"⟩,
  ⟨"counterE", (.vertexSet .gate), "C archived counterexample", "singleton {e}"⟩,
  ⟨"counterClone", (.digraph .graphClone), "C archived counterexample", "literal delay-n clone of counterGraph"⟩,
  ⟨"counterRoot", .scalar, "C archived counterexample", "positive Perron root of counterClone"⟩,
  ⟨"counterPlus", .scalar, "C archived counterexample", "counterRoot²+counterRoot³"⟩,
  ⟨"counterPow", .scalar, "C archived counterexample", "counterRoot^n"⟩
]

def cloneSignatures : List Signature := [
  ⟨"cross_section", "", [⟨"A", (.digraph .graphBase)⟩, ⟨"V", (.vertexSet .graphBase)⟩, ⟨"E", (.vertexSet .gate)⟩, ⟨"N", .nat⟩, ⟨"basePath", (.directedPath .graphBase)⟩, ⟨"baseEdge", (.directedEdge .graphBase)⟩], [⟨"finite directed graph on V; parallel edges retained", [0, 1], "demand"⟩, ⟨"E subset V; E nonempty for a cross-section reduction", [2, 1], "demand"⟩, ⟨"every directed path of length N−1 meets E", [0, 3, 2, 4], "demand"⟩, ⟨"no edge has both endpoints in E", [5, 2], "demand"⟩], "cross section E with a fixed length bound N"⟩,
  ⟨"clone", "", [⟨"A", (.digraph .graphBase)⟩, ⟨"E", (.vertexSet .gate)⟩, ⟨"n", .nat⟩, ⟨"nPlus1", .nat⟩, ⟨"An", (.digraph .graphClone)⟩, ⟨"Vn", (.vertexSet .graphClone)⟩, ⟨"layers", .vertexSetFamily⟩, ⟨"E0", (.vertexSet .gate0)⟩, ⟨"En", (.vertexSet .gateLast)⟩, ⟨"Ek", (.vertexSet .gateK)⟩, ⟨"EkNext", (.vertexSet .gateNext)⟩, ⟨"k", .nat⟩, ⟨"gateVertex", (.graphVertex .gate)⟩, ⟨"chainVertex", (.graphVertex .gateK)⟩, ⟨"chainNext", (.graphVertex .gateNext)⟩, ⟨"A0", (.digraph .graphBase)⟩], [⟨"literal cross section: incoming edges redirected to first gate; outgoing from last gate", [0, 1, 4, 7, 8], "demand"⟩, ⟨"one label-preserving edge for every gate and k<n", [11, 2, 12, 13, 14, 9, 10], "demand"⟩, ⟨"n=0 recovers A", [2, 15, 0], "demand"⟩], "literal cloned graph with tagged layer copies"⟩,
  ⟨"perron", "", [⟨"A", (.digraph .graphBase)⟩, ⟨"An", (.digraph .graphClone)⟩, ⟨"V", (.vertexSet .graphBase)⟩, ⟨"Vn", (.vertexSet .graphClone)⟩, ⟨"RV", (.vectorSpace .graphBase)⟩, ⟨"RVn", (.vectorSpace .graphClone)⟩, ⟨"T", (.columnOperator .graphBase .graphBase)⟩, ⟨"Tn", (.columnOperator .graphClone .graphClone)⟩, ⟨"T0", (.columnOperator .graphBase .graphBase)⟩, ⟨"n", .nat⟩, ⟨"lambdaN", .scalar⟩, ⟨"vn", (.eigenweight .graphClone)⟩], [⟨"T is pushforward incidence on RV and Tn on RVn", [6, 7, 4, 5, 0, 1], "demand"⟩, ⟨"base T=T0 primitive", [6, 8], "demand"⟩, ⟨"each Tn primitive (separate assumption)", [7, 9], "demand"⟩, ⟨"positive normalized Perron eigenvector of Tn; normalization not fixed in print", [7, 10, 11], "demand"⟩], "positive leading eigenvalue and associated normalized vector"⟩,
  ⟨"chain_printed", "", [⟨"vn", (.eigenweight .graphClone)⟩, ⟨"x0", (.graphVertex .gate0)⟩, ⟨"yk", (.graphVertex .gateK)⟩, ⟨"Ek", (.vertexSet .gateK)⟩, ⟨"E0", (.vertexSet .gate0)⟩, ⟨"n", .nat⟩, ⟨"k", .nat⟩, ⟨"lambdaPrinted", .scalar⟩, ⟨"weightY", .scalar⟩, ⟨"printedProduct", .scalar⟩], [⟨"x in E0 and y its copy in Ek; 0≤k≤n", [1, 2, 3, 4, 6, 5], "demand"⟩, ⟨"printed lambda unindexed; RHS repeats y", [7, 8, 9], "notation repair required; not an imported equality"⟩], "printed vn(y)=lambda^k vn(y), not a valid general chain recurrence"⟩,
  ⟨"chain_correction", "", [⟨"Tn", (.columnOperator .graphClone .graphClone)⟩, ⟨"lambdaN", .scalar⟩, ⟨"vn", (.eigenweight .graphClone)⟩, ⟨"x0", (.graphVertex .gate0)⟩, ⟨"yk", (.graphVertex .gateK)⟩, ⟨"k", .nat⟩, ⟨"weightY", .scalar⟩, ⟨"weightX", .scalar⟩], [⟨"target-row/source-column pushforward right eigenvector and literal unit corridor", [0, 2, 3, 4, 5, 1], "demand"⟩], "incoming weight recurrence vn(yk)=lambdaN^(−k) vn(x0); row-source right eigenvector has +k instead"⟩,
  ⟨"start_layer", "", [⟨"An", (.digraph .graphClone)⟩, ⟨"E0", (.vertexSet .gate0)⟩, ⟨"n", .nat⟩, ⟨"N", .nat⟩, ⟨"longPath", (.directedPath .graphClone)⟩, ⟨"kStart", .nat⟩, ⟨"EkStart", (.vertexSet .gateK)⟩, ⟨"xStart", (.graphVertex .gateK)⟩], [⟨"n>N and arbitrary n-edge path terminates at a vertex in E0", [2, 3, 4, 0, 1], "demand"⟩, ⟨"fixed crossing bound for the un-cloned outside path", [3, 0], "demand"⟩], "start lies in E_k for 0≤k≤N; all path occurrences, not just endpoints"⟩,
  ⟨"reduced_graph", "", [⟨"An", (.digraph .graphClone)⟩, ⟨"E0", (.vertexSet .gate0)⟩, ⟨"n", .nat⟩, ⟨"longPath", (.directedPath .graphClone)⟩, ⟨"xStart", (.graphVertex .gateK)⟩, ⟨"yEnd", (.graphVertex .gate0)⟩, ⟨"xPrime", (.graphVertex .gate0)⟩, ⟨"EkStart", (.vertexSet .gateK)⟩, ⟨"kStart", .nat⟩, ⟨"edgeHat", (.directedEdge .gate0)⟩, ⟨"hatAn", (.digraph .gate0)⟩], [⟨"every length-n directed path from x in Ek to y in E0 produces its own edge", [3, 2, 4, 7, 5, 1, 6, 9], "demand"⟩, ⟨"retain edge label k and distinct parallel edge occurrences", [9, 8, 10], "demand"⟩], "labelled reduced multigraph on E0"⟩,
  ⟨"stable_reduced", "", [⟨"A", (.digraph .graphBase)⟩, ⟨"E", (.vertexSet .gate)⟩, ⟨"N", .nat⟩, ⟨"n", .nat⟩, ⟨"E0", (.vertexSet .gate0)⟩, ⟨"hatAn", (.digraph .gate0)⟩, ⟨"hatA", (.digraph .gate0)⟩], [⟨"literal fixed base and cross section; n>N", [0, 1, 2, 3], "demand"⟩, ⟨"identify E0 copies by fixed vertex labels and retain path multiplicities", [4, 5, 6], "demand"⟩], "stable labelled first-return multigraph for delays above N"⟩,
  ⟨"plus_operator", "", [⟨"hatA", (.digraph .gate0)⟩, ⟨"lambda", .scalar⟩, ⟨"kStart", .nat⟩, ⟨"weightPlus", .scalar⟩, ⟨"hatTplus", (.columnOperator .gate0 .gate0)⟩], [⟨"lambda>0; each label k contributes lambda^k", [1, 2, 3], "demand"⟩], "printed plus-weight matrix, independent of validity as clone reduction"⟩,
  ⟨"printed_eigen", "", [⟨"hatA", (.digraph .gate0)⟩, ⟨"hatTplusAtRoot", (.columnOperator .gate0 .gate0)⟩, ⟨"vn0", (.eigenweight .gate0)⟩, ⟨"lambdaN", .scalar⟩, ⟨"lambdaNpow", .scalar⟩, ⟨"n", .nat⟩], [⟨"vn0 is restriction of Perron vector of Tn", [2, 3, 5], "demand"⟩, ⟨"asserted positive-power eigenproblem on literal clone", [1, 2, 4], "refuted as general assertion by KKL_PRINTED_CLONE_EQUATION_NO_GO"⟩], "printed assertion: hatTplus(lambdaN) vn0 = lambdaN^n vn0; not available as hypothesis"⟩,
  ⟨"reduced_primitive", "", [⟨"hatA", (.digraph .gate0)⟩, ⟨"hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"lambda", .scalar⟩], [⟨"lambda>0; printed conclusion reduced matrix primitive", [1, 2], "refuted in archived clone_spectral_referee_note.md: primitive clones with bipartite return support"⟩], "only irreducibility follows under the fixed strongly connected cross-section hypotheses"⟩,
  ⟨"perron_reduced", "", [⟨"hatA", (.digraph .gate0)⟩, ⟨"lambda", .scalar⟩, ⟨"hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"hPlus", .realFunction⟩, ⟨"hatVplus", .eigenweightFamily⟩], [⟨"positive trial parameter; fixed irreducible nonnegative support", [1, 2, 0], "demand"⟩, ⟨"positive Perron vector normalized on fixed gate", [4, 3], "demand"⟩], "positive simple eigenvalue hPlus and associated vector family; reduced primitivity unnecessary"⟩,
  ⟨"C1_statement", "", [⟨"A", (.digraph .graphBase)⟩, ⟨"E", (.vertexSet .gate)⟩, ⟨"N", .nat⟩, ⟨"An", (.digraph .graphClone)⟩, ⟨"n", .nat⟩, ⟨"lambdaN", .scalar⟩, ⟨"vn0", (.eigenweight .gate0)⟩, ⟨"hPlus", .realFunction⟩, ⟨"hatVplus", .eigenweightFamily⟩, ⟨"hAtRoot", .scalar⟩, ⟨"lambdaNpow", .scalar⟩, ⟨"hatVAtRoot", (.eigenweight .gate0)⟩, ⟨"hAtOne", .scalar⟩, ⟨"hatVOne", (.eigenweight .gate0)⟩], [⟨"fixed literal cross-section graph and clone primitivity assumptions", [0, 1, 2, 3, 4], "demand"⟩, ⟨"printed positive-weight finite-delay root identification", [9, 10, 5], "refuted by KKL_PRINTED_CLONE_EQUATION_NO_GO"⟩, ⟨"printed identification of restricted eigenvectors; gate normalization not specified", [6, 11], "requires correction and gate normalization"⟩], "printed C.1 combines false finite equation/identification with limiting statements; limits require corrected theorem"⟩,
  ⟨"eq_upper", "def:A098C78BD8F4887B7F6B760E", [⟨"matrix", (.columnOperator .gate0 .gate0)⟩, ⟨"oneMatrix", (.columnOperator .gate0 .gate0)⟩, ⟨"scaled", (.columnOperator .gate0 .gate0)⟩, ⟨"t", .scalar⟩, ⟨"bound", .nat⟩, ⟨"power", .scalar⟩], [⟨"t≥1", [3], "demand"⟩, ⟨"all labels 0≤k≤N and nonnegative coefficients", [0, 1, 4], "demand"⟩, ⟨"scaled=t^N oneMatrix", [2, 5, 1, 3, 4], "demand"⟩], "matrix ≤ scaled entrywise (printed positive weights)"⟩,
  ⟨"eq_lower", "def:1EFE62BF639F55C8EB4D3CD0", [⟨"matrix", (.columnOperator .gate0 .gate0)⟩, ⟨"oneMatrix", (.columnOperator .gate0 .gate0)⟩, ⟨"scaled", (.columnOperator .gate0 .gate0)⟩, ⟨"t", .scalar⟩, ⟨"bound", .nat⟩, ⟨"power", .scalar⟩], [⟨"0<t≤1", [3], "demand"⟩, ⟨"all labels 0≤k≤N and nonnegative coefficients", [0, 1, 4], "demand"⟩, ⟨"scaled=t^N oneMatrix", [2, 5, 1, 3, 4], "demand"⟩], "matrix ≥ scaled entrywise (printed positive weights)"⟩,
  ⟨"eq_entropy", "def:3CDDA656201D61E5B91BD245", [⟨"graph", (.digraph .graphBase)⟩, ⟨"gate", (.vertexSet .gate)⟩, ⟨"oneMatrix", (.columnOperator .gate0 .gate0)⟩, ⟨"h", .realFunction⟩, ⟨"oneValue", .scalar⟩], [⟨"base graph primitive, literal nonempty cross section without gate-to-gate edges", [0, 1], "demand"⟩, ⟨"return matrix nonpermutational and irreducible, not merely primitive integral", [2], "archived corrected_clone_theorem_derivation.md Lemmas 4.1–4.2"⟩], "h(1)>1"⟩,
  ⟨"bounds_declared", "", [⟨"hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"hatTOne", (.columnOperator .gate0 .gate0)⟩, ⟨"scaledTOne", (.columnOperator .gate0 .gate0)⟩, ⟨"lambda", .scalar⟩, ⟨"N", .nat⟩, ⟨"lambdaPowN", .scalar⟩], [⟨"positive parameter and label length bound", [3, 4], "demand"⟩, ⟨"positive-weight definition, not corrected H", [0, 1], "demand"⟩], "printed upper and lower matrix inequalities, C.3/C.4"⟩,
  ⟨"entropy_declared", "", [⟨"A", (.digraph .graphBase)⟩, ⟨"E", (.vertexSet .gate)⟩, ⟨"hatTOne", (.columnOperator .gate0 .gate0)⟩, ⟨"hPlus", .realFunction⟩, ⟨"hAtOne", .scalar⟩], [⟨"printed justification claims primitive integral reduced matrix; primitivity alone does not imply root>1", [2], "defective reason"⟩, ⟨"base primitive and genuine nonempty cross section give nonpermutational irreducible return operator", [0, 1, 2], "archived corrected clone theorem"⟩], "hPlus(1)>1 for source base hypotheses"⟩,
  ⟨"exclude_small_large", "", [⟨"hPlus", .realFunction⟩, ⟨"hTrial", .scalar⟩, ⟨"hAtOne", .scalar⟩, ⟨"lambda", .scalar⟩, ⟨"N", .nat⟩, ⟨"n", .nat⟩, ⟨"lambdaPowN", .scalar⟩, ⟨"lambdaPowNn", .scalar⟩, ⟨"hOneTimesPow", .scalar⟩, ⟨"largeN", .nat⟩], [⟨"0<t≤1 and n>N; spectral-radius monotonicity in C.4 and strict entropy", [3, 5, 4, 2, 6, 7], "demand"⟩, ⟨"t≥2 and n sufficiently large; C.3 and fixed h(1)", [3, 9, 2, 8, 7], "demand"⟩], "hPlus(t)>t^n for 0<t≤1 and hPlus(t)<t^n for t≥2 and large n"⟩,
  ⟨"eq_plus_root", "def:57F4C7BF4A6D8EA516C3C18E", [⟨"h", .realFunction⟩, ⟨"t", .scalar⟩, ⟨"n", .nat⟩], [⟨"h is printed positive-power spectral-radius function", [0], "demand"⟩, ⟨"t>0 and sufficiently large n", [1, 2], "demand"⟩], "equation h(t)=t^n considered as an equation in t; no identification with clone Perron root"⟩,
  ⟨"unique_abstract_root", "", [⟨"hPlus", .realFunction⟩, ⟨"lambda", .scalar⟩, ⟨"n", .nat⟩, ⟨"derPow", .scalar⟩, ⟨"derH", .scalar⟩, ⟨"largeN", .nat⟩, ⟨"abstractRoot", .scalar⟩], [⟨"hPlus differentiable on [1,2] with bounded derivative (simple Perron root under fixed irreducible support)", [0, 4, 1], "demand"⟩, ⟨"n large, derivative n t^(n−1) dominates hPlus' uniformly on [1,2]", [3, 4, 2, 5], "demand"⟩, ⟨"opposite endpoint signs and exclusion outside [1,2]", [0, 5, 2], "demand"⟩], "unique positive abstract plus-equation root in (1,2), not lambdaN"⟩,
  ⟨"log_recast", "", [⟨"hPlus", .realFunction⟩, ⟨"lambdaLog", .scalar⟩, ⟨"n", .nat⟩, ⟨"alphaN", .scalar⟩, ⟨"hLog", .scalar⟩, ⟨"logH", .scalar⟩, ⟨"logLambda", .scalar⟩, ⟨"alphaLogH", .scalar⟩], [⟨"n>0, lambdaLog>0 and hPlus(lambdaLog)>0", [2, 1, 4], "demand"⟩, ⟨"alphaN=1/n", [3, 2], "demand"⟩, ⟨"log both sides of abstract C.2", [0, 1, 2, 5, 6], "demand"⟩], "alphaN log hPlus(lambdaLog)=log lambdaLog"⟩,
  ⟨"eq_log_relation", "def:7377D2D97F643F59F3B10477", [⟨"h", .realFunction⟩, ⟨"a", .scalar⟩, ⟨"t", .scalar⟩], [⟨"t>0 and h(t)>0", [0, 2], "demand"⟩, ⟨"a is real (at the discrete sequence a=1/n)", [1], "demand"⟩], "a log h(t)=log t"⟩,
  ⟨"ift", "", [⟨"hPlus", .realFunction⟩, ⟨"alpha", .scalar⟩, ⟨"lambdaLog", .scalar⟩, ⟨"g", .realPairFunction⟩, ⟨"g01", .scalar⟩, ⟨"dAlphaG", .scalar⟩, ⟨"dLambdaG", .scalar⟩, ⟨"logH1", .scalar⟩, ⟨"lambdaBranch", .realFunction⟩, ⟨"lambdaBranchVal", .scalar⟩, ⟨"lambdaBranchZero", .scalar⟩, ⟨"lambdaBranchDer", .scalar⟩], [⟨"g(a,t)=a log hPlus(t)−log t, smooth near (0,1)", [3, 0, 1, 2], "demand"⟩, ⟨"g(0,1)=0, partial_t g(0,1)=−1≠0, partial_a g(0,1)=log hPlus(1)", [4, 6, 5, 7], "demand"⟩, ⟨"implicit function theorem with real independent a near zero", [3, 1, 8, 9], "demand"⟩], "local branch lambda(0)=1 and lambda'(0)=log hPlus(1) for abstract equation"⟩,
  ⟨"asymptotic_abstract", "", [⟨"lambdaBranch", .realFunction⟩, ⟨"abstractRoot", .scalar⟩, ⟨"alphaN", .scalar⟩, ⟨"n", .nat⟩, ⟨"abstractRootMinus1", .scalar⟩, ⟨"asymptoticRhs", .scalar⟩, ⟨"hPlus", .realFunction⟩, ⟨"hAtOne", .scalar⟩], [⟨"identify abstract unique root with local branch at 1/n", [0, 1, 2, 3], "demand"⟩, ⟨"hPlus(1)>1 and derivative log hPlus(1)", [6, 7, 5], "demand"⟩], "abstract root minus one asymptotic to log hPlus(1)/n"⟩,
  ⟨"asymptotic_printed", "", [⟨"lambdaN", .scalar⟩, ⟨"actualRootMinus1", .scalar⟩, ⟨"abstractRoot", .scalar⟩, ⟨"asymptoticRhs", .scalar⟩, ⟨"hPlus", .realFunction⟩, ⟨"n", .nat⟩], [⟨"would require abstract plus root equals actual clone Perron root", [0, 2], "refuted by KKL_PRINTED_CLONE_EQUATION_NO_GO"⟩], "printed conclusion about actual lambdaN cannot be derived via plus-weight proof"⟩,
  ⟨"archived_refutation", "", [⟨"counterGraph", (.digraph .graphBase)⟩, ⟨"counterE", (.vertexSet .gate)⟩, ⟨"counterClone", (.digraph .graphClone)⟩, ⟨"n", .nat⟩, ⟨"counterRoot", .scalar⟩, ⟨"counterPlus", .scalar⟩, ⟨"counterPow", .scalar⟩], [⟨"explicit primitive three-vertex base and consecutive clone cycle lengths; n exceeds crossing bound", [0, 1, 2, 3], "demand"⟩, ⟨"exact polynomial lambda^(n+3)=lambda+1 at actual Perron root >1", [2, 4, 3], "KKL_PRINTED_CLONE_EQUATION_NO_GO proved"⟩], "counterPlus≠counterPow, refutes literal positive-weight bridge"⟩,
  ⟨"archived_correction", "", [⟨"A", (.digraph .graphBase)⟩, ⟨"V", (.vertexSet .graphBase)⟩, ⟨"E", (.vertexSet .gate)⟩, ⟨"outside", (.vertexSet .active)⟩, ⟨"N", .nat⟩, ⟨"n", .nat⟩, ⟨"An", (.digraph .graphClone)⟩, ⟨"Tn", (.columnOperator .graphClone .graphClone)⟩, ⟨"rowClone", (.rowSourceOperator .graphClone .graphClone)⟩, ⟨"Q", (.rowSourceOperator .active .active)⟩, ⟨"C", (.rowSourceOperator .active .gate)⟩, ⟨"D", (.rowSourceOperator .gate .active)⟩, ⟨"returnK", .nat⟩, ⟨"returnBlocks", .returnMatrixFamily⟩, ⟨"H", .rowOperatorFamily⟩, ⟨"HAtRoot", (.rowSourceOperator .gate .gate)⟩, ⟨"HOne", (.rowSourceOperator .gate .gate)⟩, ⟨"rhoHAtRoot", .scalar⟩, ⟨"rhoR", .scalar⟩, ⟨"HColAtRoot", (.columnOperator .gate .gate)⟩, ⟨"lambdaN", .scalar⟩, ⟨"lambdaNpow", .scalar⟩, ⟨"p", (.eigenweight .graphClone)⟩, ⟨"q", (.eigenweight .graphClone)⟩, ⟨"p0", (.eigenweight .gate0)⟩, ⟨"q0", (.eigenweight .gate0)⟩, ⟨"pGate", (.eigenweight .gate)⟩, ⟨"qGate", (.eigenweight .gate)⟩, ⟨"pLimit", (.eigenweight .gate)⟩, ⟨"qLimit", (.eigenweight .gate)⟩], [⟨"fixed finite strongly connected graph with nonempty cross section and no gate-to-gate edges, finite path crossing bound", [0, 1, 2, 3, 4], "demand"⟩, ⟨"literal delay-n clone, multiplicities retained", [6, 5, 7, 8], "demand"⟩, ⟨"typed row-source blocks Q,C,D; Q nilpotent by crossing condition", [9, 10, 11, 3, 2], "demand"⟩, ⟨"R_j counts first-return path occurrences; max return length finite", [13, 12, 9, 10, 11], "demand"⟩, ⟨"H(t)=sum_j t^(−j) R_j; transpose for pushforward", [14, 15, 19, 16, 13, 20], "demand"⟩, ⟨"strict return entropy rho(H(1))>1", [18, 16], "base primitive implies by archived Lemmas 4.1–4.2"⟩, ⟨"positive Perron vectors in the two orientations, normalize on fixed gate and transport E0→E", [22, 23, 24, 25, 26, 27, 2, 20], "demand"⟩], "rho(H(lambdaN))=lambdaN^n; lambdaN→1; lambdaN^n→rho(H(1))>1; pGate→pLimit and qGate→qLimit"⟩
]

def cloneCalls : List Call := [
  ⟨"cross_section", "C.cross", "cross_section", ["A", "V", "E", "N", "basePath", "baseEdge"], [["A", "V"], ["E", "V"], ["A", "N", "E", "basePath"], ["baseEdge", "E"]]⟩,
  ⟨"clone", "C.clone", "clone", ["A", "E", "n", "nPlus1", "An", "Vn", "layers", "E0", "En", "Ek", "EkNext", "k", "gateVertex", "chainVertex", "chainNext", "A0"], [["A", "E", "An", "E0", "En"], ["k", "n", "gateVertex", "chainVertex", "chainNext", "Ek", "EkNext"], ["n", "A0", "A"]]⟩,
  ⟨"perron", "C.perron", "perron", ["A", "An", "V", "Vn", "RV", "RVn", "T", "Tn", "T0", "n", "lambdaN", "vn"], [["T", "Tn", "RV", "RVn", "A", "An"], ["T", "T0"], ["Tn", "n"], ["Tn", "lambdaN", "vn"]]⟩,
  ⟨"chain_printed", "C.chain", "chain_printed", ["vn", "x0", "yk", "Ek", "E0", "n", "k", "lambdaPrinted", "weightY", "printedProduct"], [["x0", "yk", "Ek", "E0", "k", "n"], ["lambdaPrinted", "weightY", "printedProduct"]]⟩,
  ⟨"chain_correction", "C.chain", "chain_correction", ["Tn", "lambdaN", "vn", "x0", "yk", "k", "weightY", "weightX"], [["Tn", "vn", "x0", "yk", "k", "lambdaN"]]⟩,
  ⟨"start_layer", "C.start_layer", "start_layer", ["An", "E0", "n", "N", "longPath", "kStart", "EkStart", "xStart"], [["n", "N", "longPath", "An", "E0"], ["N", "An"]]⟩,
  ⟨"reduced_graph", "C.reduced", "reduced_graph", ["An", "E0", "n", "longPath", "xStart", "yEnd", "xPrime", "EkStart", "kStart", "edgeHat", "hatAn"], [["longPath", "n", "xStart", "EkStart", "yEnd", "E0", "xPrime", "edgeHat"], ["edgeHat", "kStart", "hatAn"]]⟩,
  ⟨"stable_reduced", "C.stable", "stable_reduced", ["A", "E", "N", "n", "E0", "hatAn", "hatA"], [["A", "E", "N", "n"], ["E0", "hatAn", "hatA"]]⟩,
  ⟨"plus_operator", "C.positive_weight", "plus_operator", ["hatA", "lambda", "kStart", "weightPlus", "hatTplus"], [["lambda", "kStart", "weightPlus"]]⟩,
  ⟨"printed_eigen", "C.positive_weight", "printed_eigen", ["hatA", "hatTplusAtRoot", "vn0", "lambdaN", "lambdaNpow", "n"], [["vn0", "lambdaN", "n"], ["hatTplusAtRoot", "vn0", "lambdaNpow"]]⟩,
  ⟨"reduced_primitive", "C.reduced_perron", "reduced_primitive", ["hatA", "hatTplus", "lambda"], [["hatTplus", "lambda"]]⟩,
  ⟨"perron_reduced", "C.reduced_perron", "perron_reduced", ["hatA", "lambda", "hatTplus", "hPlus", "hatVplus"], [["lambda", "hatTplus", "hatA"], ["hatVplus", "hPlus"]]⟩,
  ⟨"C1_statement", "C.statement", "C1_statement", ["A", "E", "N", "An", "n", "lambdaN", "vn0", "hPlus", "hatVplus", "hAtRoot", "lambdaNpow", "hatVAtRoot", "hAtOne", "hatVOne"], [["A", "E", "N", "An", "n"], ["hAtRoot", "lambdaNpow", "lambdaN"], ["vn0", "hatVAtRoot"]]⟩,
  ⟨"bounds_declared", "C.bounds", "bounds_declared", ["hatTplus", "hatTOne", "scaledTOne", "lambda", "N", "lambdaPowN"], [["lambda", "N"], ["hatTplus", "hatTOne"]]⟩,
  ⟨"entropy_declared", "C.bounds", "entropy_declared", ["A", "E", "hatTOne", "hPlus", "hAtOne"], [["hatTOne"], ["A", "E", "hatTOne"]]⟩,
  ⟨"lower_at_small_t", "occ:04FB09599F251BD4FD8A26BF", "eq_lower", ["hatTplus", "hatTOne", "scaledTOne", "lambda", "N", "lambdaPowN"], [["lambda"], ["hatTplus", "hatTOne", "N"], ["scaledTOne", "lambdaPowN", "hatTOne", "lambda", "N"]]⟩,
  ⟨"entropy_at_small_t", "occ:3410A23740633B04AE0890C0", "eq_entropy", ["A", "E", "hatTOne", "hPlus", "hAtOne"], [["A", "E"], ["hatTOne"]]⟩,
  ⟨"upper_at_large_t", "occ:F5265A92A06A685FF7E6E7B7", "eq_upper", ["hatTplus", "hatTOne", "scaledTOne", "lambda", "N", "lambdaPowN"], [["lambda"], ["hatTplus", "hatTOne", "N"], ["scaledTOne", "lambdaPowN", "hatTOne", "lambda", "N"]]⟩,
  ⟨"exclude_small_large", "C.exclusion", "exclude_small_large", ["hPlus", "hTrial", "hAtOne", "lambda", "N", "n", "lambdaPowN", "lambdaPowNn", "hOneTimesPow", "largeN"], [["lambda", "n", "N", "hAtOne", "lambdaPowN", "lambdaPowNn"], ["lambda", "largeN", "hAtOne", "hOneTimesPow", "lambdaPowNn"]]⟩,
  ⟨"C2_unique_equation", "occ:1B36880E1D423F526CB8D748", "eq_plus_root", ["hPlus", "lambda", "n"], [["hPlus"], ["lambda", "n"]]⟩,
  ⟨"unique_abstract_root", "C.unique", "unique_abstract_root", ["hPlus", "lambda", "n", "derPow", "derH", "largeN", "abstractRoot"], [["hPlus", "derH", "lambda"], ["derPow", "derH", "n", "largeN"], ["hPlus", "largeN", "n"]]⟩,
  ⟨"C2_log_equation", "occ:A534359768514E4EF4644B1A", "eq_plus_root", ["hPlus", "lambdaLog", "n"], [["hPlus"], ["lambdaLog", "n"]]⟩,
  ⟨"log_recast", "C.log", "log_recast", ["hPlus", "lambdaLog", "n", "alphaN", "hLog", "logH", "logLambda", "alphaLogH"], [["n", "lambdaLog", "hLog"], ["alphaN", "n"], ["hPlus", "lambdaLog", "n", "logH", "logLambda"]]⟩,
  ⟨"C6_ift_relation", "occ:8CC0F3ECB988B813838937E2", "eq_log_relation", ["hPlus", "alpha", "lambdaBranchVal"], [["hPlus", "lambdaBranchVal"], ["alpha"]]⟩,
  ⟨"ift", "C.ift", "ift", ["hPlus", "alpha", "lambdaLog", "g", "g01", "dAlphaG", "dLambdaG", "logH1", "lambdaBranch", "lambdaBranchVal", "lambdaBranchZero", "lambdaBranchDer"], [["g", "hPlus", "alpha", "lambdaLog"], ["g01", "dLambdaG", "dAlphaG", "logH1"], ["g", "alpha", "lambdaBranch", "lambdaBranchVal"]]⟩,
  ⟨"asymptotic_abstract", "C.conclusion", "asymptotic_abstract", ["lambdaBranch", "abstractRoot", "alphaN", "n", "abstractRootMinus1", "asymptoticRhs", "hPlus", "hAtOne"], [["lambdaBranch", "abstractRoot", "alphaN", "n"], ["hPlus", "hAtOne", "asymptoticRhs"]]⟩,
  ⟨"asymptotic_printed", "C.conclusion", "asymptotic_printed", ["lambdaN", "actualRootMinus1", "abstractRoot", "asymptoticRhs", "hPlus", "n"], [["lambdaN", "abstractRoot"]]⟩,
  ⟨"archived_refutation", "C.conclusion", "archived_refutation", ["counterGraph", "counterE", "counterClone", "n", "counterRoot", "counterPlus", "counterPow"], [["counterGraph", "counterE", "counterClone", "n"], ["counterClone", "counterRoot", "n"]]⟩,
  ⟨"archived_correction", "C.conclusion", "archived_correction", ["A", "V", "E", "outside", "N", "n", "An", "Tn", "rowClone", "Q", "C", "D", "returnK", "returnBlocks", "H", "HAtRoot", "HOne", "rhoHAtRoot", "rhoR", "HColAtRoot", "lambdaN", "lambdaNpow", "p", "q", "p0", "q0", "pGate", "qGate", "pLimit", "qLimit"], [["A", "V", "E", "outside", "N"], ["An", "n", "Tn", "rowClone"], ["Q", "C", "D", "outside", "E"], ["returnBlocks", "returnK", "Q", "C", "D"], ["H", "HAtRoot", "HColAtRoot", "HOne", "returnBlocks", "lambdaN"], ["rhoR", "HOne"], ["p", "q", "p0", "q0", "pGate", "qGate", "E", "lambdaN"]]⟩
]

def cloneAtoms : List AtomicRow := [
  ⟨"occ:04FB09599F251BD4FD8A26BF", 0, 2294, 2294, 4, ["def:1EFE62BF639F55C8EB4D3CD0"], ["lower_at_small_t"]⟩,
  ⟨"occ:3410A23740633B04AE0890C0", 0, 2294, 2294, 31, ["def:3CDDA656201D61E5B91BD245"], ["entropy_at_small_t"]⟩,
  ⟨"occ:F5265A92A06A685FF7E6E7B7", 0, 2296, 2296, 4, ["def:A098C78BD8F4887B7F6B760E"], ["upper_at_large_t"]⟩,
  ⟨"occ:1B36880E1D423F526CB8D748", 0, 2301, 2301, 48, ["def:57F4C7BF4A6D8EA516C3C18E"], ["C2_unique_equation"]⟩,
  ⟨"occ:A534359768514E4EF4644B1A", 0, 2305, 2305, 15, ["def:57F4C7BF4A6D8EA516C3C18E"], ["C2_log_equation"]⟩,
  ⟨"occ:8CC0F3ECB988B813838937E2", 0, 2312, 2312, 14, ["def:7377D2D97F643F59F3B10477"], ["C6_ift_relation"]⟩
]

def cloneProse : List ProseRow := [
  ⟨"C.cross", "2238–2244", "Definition and universal path/edge conditions", ["cross_section"]⟩,
  ⟨"C.clone", "2245–2248", "Clone construction and retained incidences", ["clone"]⟩,
  ⟨"C.perron", "2249–2253", "Matrix orientation, base and clone primitivity, Perron operands", ["perron"]⟩,
  ⟨"C.chain", "2254", "Printed repeated-y recurrence and separately oriented repair", ["chain_printed", "chain_correction"]⟩,
  ⟨"C.start_layer", "2255–2256", "Universal start-layer bound", ["start_layer"]⟩,
  ⟨"C.reduced", "2257–2262", "Path-to-labelled-edge construction", ["reduced_graph"]⟩,
  ⟨"C.stable", "2262–2264", "Identification across delays", ["stable_reduced"]⟩,
  ⟨"C.positive_weight", "2262–2264", "Positive-weight definition and false finite-delay bridge", ["plus_operator", "printed_eigen"]⟩,
  ⟨"C.reduced_perron", "2265–2268", "False primitivity conclusion and valid irreducible Perron interface", ["reduced_primitive", "perron_reduced"]⟩,
  ⟨"C.statement", "2270–2277", "C.1 statement, separate finite bridge and limits", ["C1_statement"]⟩,
  ⟨"C.bounds", "2278–2293", "C.3, C.4 and strict entropy with corrected reason", ["bounds_declared", "entropy_declared"]⟩,
  ⟨"C.exclusion", "2294–2297", "Small/large positive trial parameter exclusions", ["exclude_small_large"]⟩,
  ⟨"C.unique", "2298–2303", "Derivative comparison and abstract root", ["unique_abstract_root"]⟩,
  ⟨"C.log", "2305–2307", "Logarithmic reformulation, not clone identification", ["log_recast"]⟩,
  ⟨"C.ift", "2309–2313", "Implicit function theorem and independent real parameter", ["ift"]⟩,
  ⟨"C.conclusion", "2314–2318", "Asymptotic argument, literal failure, and independently proved replacement", ["asymptotic_abstract", "asymptotic_printed", "archived_refutation", "archived_correction"]⟩
]

def cloneConstructors : List ConstructorSig := [
  ⟨"A", [], (.digraph .graphBase)⟩,
  ⟨"V", [(.digraph .graphBase)], (.vertexSet .graphBase)⟩,
  ⟨"E", [(.vertexSet .graphBase)], (.vertexSet .gate)⟩,
  ⟨"N", [(.digraph .graphBase), (.vertexSet .gate)], .nat⟩,
  ⟨"Nminus1", [.nat], .nat⟩,
  ⟨"basePath", [(.digraph .graphBase), .nat], (.directedPath .graphBase)⟩,
  ⟨"baseEdge", [(.digraph .graphBase)], (.directedEdge .graphBase)⟩,
  ⟨"n", [], .nat⟩,
  ⟨"nPlus1", [.nat], .nat⟩,
  ⟨"An", [(.digraph .graphBase), (.vertexSet .gate), .nat], (.digraph .graphClone)⟩,
  ⟨"Vn", [(.digraph .graphClone)], (.vertexSet .graphClone)⟩,
  ⟨"layers", [(.vertexSet .gate), (.digraph .graphClone), .nat], .vertexSetFamily⟩,
  ⟨"E0", [.vertexSetFamily], (.vertexSet .gate0)⟩,
  ⟨"En", [.vertexSetFamily, .nat], (.vertexSet .gateLast)⟩,
  ⟨"k", [.nat], .nat⟩,
  ⟨"Ek", [.vertexSetFamily, .nat], (.vertexSet .gateK)⟩,
  ⟨"kPlus1", [.nat], .nat⟩,
  ⟨"EkNext", [.vertexSetFamily, .nat], (.vertexSet .gateNext)⟩,
  ⟨"A0", [(.digraph .graphBase), (.vertexSet .gate)], (.digraph .graphBase)⟩,
  ⟨"gateVertex", [(.vertexSet .gate)], (.graphVertex .gate)⟩,
  ⟨"chainVertex", [(.graphVertex .gate), (.vertexSet .gateK)], (.graphVertex .gateK)⟩,
  ⟨"chainNext", [(.graphVertex .gate), (.vertexSet .gateNext)], (.graphVertex .gateNext)⟩,
  ⟨"RV", [(.vertexSet .graphBase)], (.vectorSpace .graphBase)⟩,
  ⟨"T", [(.digraph .graphBase), (.vectorSpace .graphBase)], (.columnOperator .graphBase .graphBase)⟩,
  ⟨"Tn", [(.digraph .graphClone), (.vertexSet .graphClone)], (.columnOperator .graphClone .graphClone)⟩,
  ⟨"T0", [(.digraph .graphBase)], (.columnOperator .graphBase .graphBase)⟩,
  ⟨"RVn", [(.vertexSet .graphClone)], (.vectorSpace .graphClone)⟩,
  ⟨"lambdaN", [(.columnOperator .graphClone .graphClone)], .scalar⟩,
  ⟨"vn", [(.columnOperator .graphClone .graphClone), .scalar, (.vectorSpace .graphClone)], (.eigenweight .graphClone)⟩,
  ⟨"x0", [(.vertexSet .gate0)], (.graphVertex .gate0)⟩,
  ⟨"yk", [(.graphVertex .gate0), (.vertexSet .gateK)], (.graphVertex .gateK)⟩,
  ⟨"weightY", [(.eigenweight .graphClone), (.graphVertex .gateK)], .scalar⟩,
  ⟨"weightX", [(.eigenweight .graphClone), (.graphVertex .gate0)], .scalar⟩,
  ⟨"lambdaPrinted", [.scalar], .scalar⟩,
  ⟨"powerPrinted", [.scalar, .nat], .scalar⟩,
  ⟨"printedProduct", [.scalar, .scalar], .scalar⟩,
  ⟨"longPath", [(.digraph .graphClone), .nat, (.vertexSet .gate0)], (.directedPath .graphClone)⟩,
  ⟨"kStart", [(.directedPath .graphClone), .vertexSetFamily], .nat⟩,
  ⟨"EkStart", [.vertexSetFamily, .nat], (.vertexSet .gateK)⟩,
  ⟨"xStart", [(.directedPath .graphClone), (.vertexSet .gateK)], (.graphVertex .gateK)⟩,
  ⟨"yEnd", [(.directedPath .graphClone), (.vertexSet .gate0)], (.graphVertex .gate0)⟩,
  ⟨"xPrime", [(.graphVertex .gateK), (.vertexSet .gate0)], (.graphVertex .gate0)⟩,
  ⟨"edgeHat", [(.graphVertex .gate0), (.graphVertex .gate0), (.directedPath .graphClone), .nat], (.directedEdge .gate0)⟩,
  ⟨"hatAn", [(.digraph .graphClone), (.vertexSet .gate0), .nat, (.directedEdge .gate0)], (.digraph .gate0)⟩,
  ⟨"hatA", [(.digraph .gate0), .nat], (.digraph .gate0)⟩,
  ⟨"lambda", [], .scalar⟩,
  ⟨"weightPlus", [.scalar, .nat], .scalar⟩,
  ⟨"hatTplus", [(.digraph .gate0), .scalar, .scalar], (.columnOperator .gate0 .gate0)⟩,
  ⟨"vn0", [(.eigenweight .graphClone), (.vertexSet .gate0)], (.eigenweight .gate0)⟩,
  ⟨"lambdaNpow", [.scalar, .nat], .scalar⟩,
  ⟨"hatTplusAtRoot", [(.digraph .gate0), .scalar, .nat], (.columnOperator .gate0 .gate0)⟩,
  ⟨"hPlus", [(.digraph .gate0)], .realFunction⟩,
  ⟨"hatVplus", [(.digraph .gate0)], .eigenweightFamily⟩,
  ⟨"hAtRoot", [.realFunction, .scalar], .scalar⟩,
  ⟨"hatVAtRoot", [.eigenweightFamily, .scalar], (.eigenweight .gate0)⟩,
  ⟨"hAtOne", [.realFunction], .scalar⟩,
  ⟨"hatVOne", [.eigenweightFamily], (.eigenweight .gate0)⟩,
  ⟨"hatTOne", [(.digraph .gate0)], (.columnOperator .gate0 .gate0)⟩,
  ⟨"lambdaPowN", [.scalar, .nat], .scalar⟩,
  ⟨"lambdaPowNn", [.scalar, .nat], .scalar⟩,
  ⟨"scaledTOne", [.scalar, (.columnOperator .gate0 .gate0)], (.columnOperator .gate0 .gate0)⟩,
  ⟨"hTrial", [.realFunction, .scalar], .scalar⟩,
  ⟨"hOneTimesPow", [.scalar, .scalar], .scalar⟩,
  ⟨"derPow", [.scalar, .nat], .scalar⟩,
  ⟨"derH", [.realFunction, .scalar], .scalar⟩,
  ⟨"largeN", [.nat, .scalar, .realFunction], .nat⟩,
  ⟨"abstractRoot", [.realFunction, .nat, .nat], .scalar⟩,
  ⟨"lambdaLog", [], .scalar⟩,
  ⟨"alphaN", [.nat], .scalar⟩,
  ⟨"hLog", [.realFunction, .scalar], .scalar⟩,
  ⟨"logH", [.scalar], .scalar⟩,
  ⟨"logLambda", [.scalar], .scalar⟩,
  ⟨"alphaLogH", [.scalar, .scalar], .scalar⟩,
  ⟨"alpha", [], .scalar⟩,
  ⟨"g", [.realFunction], .realPairFunction⟩,
  ⟨"g01", [.realPairFunction], .scalar⟩,
  ⟨"dAlphaG", [.realPairFunction], .scalar⟩,
  ⟨"dLambdaG", [.realPairFunction], .scalar⟩,
  ⟨"logH1", [.scalar], .scalar⟩,
  ⟨"lambdaBranch", [.realPairFunction], .realFunction⟩,
  ⟨"lambdaBranchVal", [.realFunction, .scalar], .scalar⟩,
  ⟨"lambdaBranchZero", [.realFunction], .scalar⟩,
  ⟨"lambdaBranchDer", [.realFunction], .scalar⟩,
  ⟨"actualRootMinus1", [.scalar], .scalar⟩,
  ⟨"abstractRootMinus1", [.scalar], .scalar⟩,
  ⟨"asymptoticRhs", [.scalar, .nat], .scalar⟩,
  ⟨"outside", [(.vertexSet .graphBase), (.vertexSet .gate)], (.vertexSet .active)⟩,
  ⟨"rowN", [(.columnOperator .graphBase .graphBase)], (.rowSourceOperator .graphBase .graphBase)⟩,
  ⟨"Q", [(.rowSourceOperator .graphBase .graphBase), (.vertexSet .active)], (.rowSourceOperator .active .active)⟩,
  ⟨"C", [(.rowSourceOperator .graphBase .graphBase), (.vertexSet .active), (.vertexSet .gate)], (.rowSourceOperator .active .gate)⟩,
  ⟨"D", [(.rowSourceOperator .graphBase .graphBase), (.vertexSet .active), (.vertexSet .gate)], (.rowSourceOperator .gate .active)⟩,
  ⟨"returnK", [(.digraph .graphBase), (.vertexSet .gate), .nat], .nat⟩,
  ⟨"returnBlocks", [(.rowSourceOperator .active .active), (.rowSourceOperator .active .gate), (.rowSourceOperator .gate .active), .nat], .returnMatrixFamily⟩,
  ⟨"H", [.returnMatrixFamily], .rowOperatorFamily⟩,
  ⟨"HAtRoot", [.rowOperatorFamily, .scalar], (.rowSourceOperator .gate .gate)⟩,
  ⟨"HOne", [.rowOperatorFamily], (.rowSourceOperator .gate .gate)⟩,
  ⟨"rhoR", [(.rowSourceOperator .gate .gate)], .scalar⟩,
  ⟨"rhoHAtRoot", [(.rowSourceOperator .gate .gate)], .scalar⟩,
  ⟨"HColAtRoot", [(.rowSourceOperator .gate .gate)], (.columnOperator .gate .gate)⟩,
  ⟨"rowClone", [(.columnOperator .graphClone .graphClone)], (.rowSourceOperator .graphClone .graphClone)⟩,
  ⟨"p", [(.rowSourceOperator .graphClone .graphClone), .scalar], (.eigenweight .graphClone)⟩,
  ⟨"q", [(.columnOperator .graphClone .graphClone), .scalar], (.eigenweight .graphClone)⟩,
  ⟨"p0", [(.eigenweight .graphClone), (.vertexSet .gate0)], (.eigenweight .gate0)⟩,
  ⟨"q0", [(.eigenweight .graphClone), (.vertexSet .gate0)], (.eigenweight .gate0)⟩,
  ⟨"pGate", [(.eigenweight .gate0), (.vertexSet .gate)], (.eigenweight .gate)⟩,
  ⟨"qGate", [(.eigenweight .gate0), (.vertexSet .gate)], (.eigenweight .gate)⟩,
  ⟨"pLimit", [(.rowSourceOperator .gate .gate), .scalar], (.eigenweight .gate)⟩,
  ⟨"qLimit", [(.rowSourceOperator .gate .gate), .scalar], (.eigenweight .gate)⟩,
  ⟨"negPower", [.scalar, .nat], .scalar⟩,
  ⟨"counterGraph", [], (.digraph .graphBase)⟩,
  ⟨"counterE", [(.digraph .graphBase)], (.vertexSet .gate)⟩,
  ⟨"counterClone", [(.digraph .graphBase), (.vertexSet .gate), .nat], (.digraph .graphClone)⟩,
  ⟨"counterRoot", [(.digraph .graphClone)], .scalar⟩,
  ⟨"counterPlus", [.scalar], .scalar⟩,
  ⟨"counterPow", [.scalar, .nat], .scalar⟩
]

def cloneDerivations : List Derivation := [
  ⟨"A", "A", "declared", []⟩,
  ⟨"V", "V", "definition", ["A"]⟩,
  ⟨"E", "E", "choice", ["V"]⟩,
  ⟨"N", "N", "choice", ["A", "E"]⟩,
  ⟨"Nminus1", "Nminus1", "definition", ["N"]⟩,
  ⟨"basePath", "basePath", "universal", ["A", "Nminus1"]⟩,
  ⟨"baseEdge", "baseEdge", "universal", ["A"]⟩,
  ⟨"n", "n", "universal", []⟩,
  ⟨"nPlus1", "nPlus1", "definition", ["n"]⟩,
  ⟨"An", "An", "definition", ["A", "E", "n"]⟩,
  ⟨"Vn", "Vn", "definition", ["An"]⟩,
  ⟨"layers", "layers", "definition", ["E", "An", "n"]⟩,
  ⟨"E0", "E0", "definition", ["layers"]⟩,
  ⟨"En", "En", "definition", ["layers", "n"]⟩,
  ⟨"k", "k", "universal", ["n"]⟩,
  ⟨"Ek", "Ek", "definition", ["layers", "k"]⟩,
  ⟨"kPlus1", "kPlus1", "definition", ["k"]⟩,
  ⟨"EkNext", "EkNext", "definition", ["layers", "kPlus1"]⟩,
  ⟨"A0", "A0", "definition", ["A", "E"]⟩,
  ⟨"gateVertex", "gateVertex", "universal", ["E"]⟩,
  ⟨"chainVertex", "chainVertex", "universal", ["gateVertex", "Ek"]⟩,
  ⟨"chainNext", "chainNext", "definition", ["gateVertex", "EkNext"]⟩,
  ⟨"RV", "RV", "definition", ["V"]⟩,
  ⟨"T", "T", "definition", ["A", "RV"]⟩,
  ⟨"Tn", "Tn", "definition", ["An", "Vn"]⟩,
  ⟨"T0", "T0", "definition", ["A0"]⟩,
  ⟨"RVn", "RVn", "definition", ["Vn"]⟩,
  ⟨"lambdaN", "lambdaN", "definition", ["Tn"]⟩,
  ⟨"vn", "vn", "choice", ["Tn", "lambdaN", "RVn"]⟩,
  ⟨"x0", "x0", "universal", ["E0"]⟩,
  ⟨"yk", "yk", "definition", ["x0", "Ek"]⟩,
  ⟨"weightY", "weightY", "definition", ["vn", "yk"]⟩,
  ⟨"weightX", "weightX", "definition", ["vn", "x0"]⟩,
  ⟨"lambdaPrinted", "lambdaPrinted", "repair", ["lambdaN"]⟩,
  ⟨"powerPrinted", "powerPrinted", "definition", ["lambdaPrinted", "k"]⟩,
  ⟨"printedProduct", "printedProduct", "definition", ["powerPrinted", "weightY"]⟩,
  ⟨"longPath", "longPath", "universal", ["An", "n", "E0"]⟩,
  ⟨"kStart", "kStart", "definition", ["longPath", "layers"]⟩,
  ⟨"EkStart", "EkStart", "definition", ["layers", "kStart"]⟩,
  ⟨"xStart", "xStart", "definition", ["longPath", "EkStart"]⟩,
  ⟨"yEnd", "yEnd", "definition", ["longPath", "E0"]⟩,
  ⟨"xPrime", "xPrime", "definition", ["xStart", "E0"]⟩,
  ⟨"edgeHat", "edgeHat", "definition", ["xPrime", "yEnd", "longPath", "kStart"]⟩,
  ⟨"hatAn", "hatAn", "definition", ["An", "E0", "n", "edgeHat"]⟩,
  ⟨"hatA", "hatA", "definition", ["hatAn", "N"]⟩,
  ⟨"lambda", "lambda", "universal", []⟩,
  ⟨"weightPlus", "weightPlus", "definition", ["lambda", "kStart"]⟩,
  ⟨"hatTplus", "hatTplus", "definition", ["hatA", "lambda", "weightPlus"]⟩,
  ⟨"vn0", "vn0", "definition", ["vn", "E0"]⟩,
  ⟨"lambdaNpow", "lambdaNpow", "definition", ["lambdaN", "n"]⟩,
  ⟨"hatTplusAtRoot", "hatTplusAtRoot", "definition", ["hatA", "lambdaN", "kStart"]⟩,
  ⟨"hPlus", "hPlus", "definition", ["hatA"]⟩,
  ⟨"hatVplus", "hatVplus", "definition", ["hatA"]⟩,
  ⟨"hAtRoot", "hAtRoot", "definition", ["hPlus", "lambdaN"]⟩,
  ⟨"hatVAtRoot", "hatVAtRoot", "definition", ["hatVplus", "lambdaN"]⟩,
  ⟨"hAtOne", "hAtOne", "definition", ["hPlus"]⟩,
  ⟨"hatVOne", "hatVOne", "definition", ["hatVplus"]⟩,
  ⟨"hatTOne", "hatTOne", "definition", ["hatA"]⟩,
  ⟨"lambdaPowN", "lambdaPowN", "definition", ["lambda", "N"]⟩,
  ⟨"lambdaPowNn", "lambdaPowNn", "definition", ["lambda", "n"]⟩,
  ⟨"scaledTOne", "scaledTOne", "definition", ["lambdaPowN", "hatTOne"]⟩,
  ⟨"hTrial", "hTrial", "definition", ["hPlus", "lambda"]⟩,
  ⟨"hOneTimesPow", "hOneTimesPow", "definition", ["hAtOne", "lambdaPowN"]⟩,
  ⟨"derPow", "derPow", "definition", ["lambda", "n"]⟩,
  ⟨"derH", "derH", "definition", ["hPlus", "lambda"]⟩,
  ⟨"largeN", "largeN", "choice", ["N", "hAtOne", "hPlus"]⟩,
  ⟨"abstractRoot", "abstractRoot", "choice", ["hPlus", "n", "largeN"]⟩,
  ⟨"lambdaLog", "lambdaLog", "universal", []⟩,
  ⟨"alphaN", "alphaN", "definition", ["n"]⟩,
  ⟨"hLog", "hLog", "definition", ["hPlus", "lambdaLog"]⟩,
  ⟨"logH", "logH", "definition", ["hLog"]⟩,
  ⟨"logLambda", "logLambda", "definition", ["lambdaLog"]⟩,
  ⟨"alphaLogH", "alphaLogH", "definition", ["alphaN", "logH"]⟩,
  ⟨"alpha", "alpha", "universal", []⟩,
  ⟨"g", "g", "definition", ["hPlus"]⟩,
  ⟨"g01", "g01", "definition", ["g"]⟩,
  ⟨"dAlphaG", "dAlphaG", "definition", ["g"]⟩,
  ⟨"dLambdaG", "dLambdaG", "definition", ["g"]⟩,
  ⟨"logH1", "logH1", "definition", ["hAtOne"]⟩,
  ⟨"lambdaBranch", "lambdaBranch", "choice", ["g"]⟩,
  ⟨"lambdaBranchVal", "lambdaBranchVal", "definition", ["lambdaBranch", "alpha"]⟩,
  ⟨"lambdaBranchZero", "lambdaBranchZero", "definition", ["lambdaBranch"]⟩,
  ⟨"lambdaBranchDer", "lambdaBranchDer", "definition", ["lambdaBranch"]⟩,
  ⟨"actualRootMinus1", "actualRootMinus1", "definition", ["lambdaN"]⟩,
  ⟨"abstractRootMinus1", "abstractRootMinus1", "definition", ["abstractRoot"]⟩,
  ⟨"asymptoticRhs", "asymptoticRhs", "definition", ["logH1", "n"]⟩,
  ⟨"outside", "outside", "definition", ["V", "E"]⟩,
  ⟨"rowN", "rowN", "definition", ["T"]⟩,
  ⟨"Q", "Q", "definition", ["rowN", "outside"]⟩,
  ⟨"C", "C", "definition", ["rowN", "outside", "E"]⟩,
  ⟨"D", "D", "definition", ["rowN", "outside", "E"]⟩,
  ⟨"returnK", "returnK", "definition", ["A", "E", "N"]⟩,
  ⟨"returnBlocks", "returnBlocks", "definition", ["Q", "C", "D", "returnK"]⟩,
  ⟨"H", "H", "definition", ["returnBlocks"]⟩,
  ⟨"HAtRoot", "HAtRoot", "definition", ["H", "lambdaN"]⟩,
  ⟨"HOne", "HOne", "definition", ["H"]⟩,
  ⟨"rhoR", "rhoR", "definition", ["HOne"]⟩,
  ⟨"rhoHAtRoot", "rhoHAtRoot", "definition", ["HAtRoot"]⟩,
  ⟨"HColAtRoot", "HColAtRoot", "definition", ["HAtRoot"]⟩,
  ⟨"rowClone", "rowClone", "definition", ["Tn"]⟩,
  ⟨"p", "p", "choice", ["rowClone", "lambdaN"]⟩,
  ⟨"q", "q", "choice", ["Tn", "lambdaN"]⟩,
  ⟨"p0", "p0", "definition", ["p", "E0"]⟩,
  ⟨"q0", "q0", "definition", ["q", "E0"]⟩,
  ⟨"pGate", "pGate", "definition", ["p0", "E"]⟩,
  ⟨"qGate", "qGate", "definition", ["q0", "E"]⟩,
  ⟨"pLimit", "pLimit", "choice", ["HOne", "rhoR"]⟩,
  ⟨"qLimit", "qLimit", "choice", ["HOne", "rhoR"]⟩,
  ⟨"negPower", "negPower", "definition", ["lambdaN", "kStart"]⟩,
  ⟨"counterGraph", "counterGraph", "choice", []⟩,
  ⟨"counterE", "counterE", "definition", ["counterGraph"]⟩,
  ⟨"counterClone", "counterClone", "definition", ["counterGraph", "counterE", "n"]⟩,
  ⟨"counterRoot", "counterRoot", "definition", ["counterClone"]⟩,
  ⟨"counterPlus", "counterPlus", "definition", ["counterRoot"]⟩,
  ⟨"counterPow", "counterPow", "definition", ["counterRoot", "n"]⟩
]

def cloneDefinitionNodes : List DefinitionNode := [
  ⟨"def:B873F7A7198A1577F3F5F56C", "native", "app:clones", 0, 2236⟩,
  ⟨"def:AF8A07B16FFC6C3E5F43E964", "native", "thm:clone-eigen", 0, 2270⟩,
  ⟨"def:57F4C7BF4A6D8EA516C3C18E", "native", "eq:h-lambda", 0, 2273⟩,
  ⟨"def:A098C78BD8F4887B7F6B760E", "native", "eq:lambda-ge-1", 0, 2282⟩,
  ⟨"def:1EFE62BF639F55C8EB4D3CD0", "native", "eq:lambda-le-1", 0, 2286⟩,
  ⟨"def:3CDDA656201D61E5B91BD245", "native", "eq:h-1", 0, 2290⟩,
  ⟨"def:7377D2D97F643F59F3B10477", "native", "eq:h-alpha", 0, 2306⟩
]

def cloneCallees : List DemandCallee := [
  ⟨"cross_section", .definition, [⟨"", "main 2238–2244"⟩]⟩,
  ⟨"clone", .construction, [⟨"", "main 2245–2248"⟩]⟩,
  ⟨"perron", .statement, [⟨"", "main 2249–2253"⟩]⟩,
  ⟨"chain_printed", .analyticDemand, [⟨"", "main 2254"⟩]⟩,
  ⟨"chain_correction", .analyticDemand, [⟨"", "corrected_clone_theorem_derivation.md §§3,5; KKL_CLONE_EIGEN"⟩]⟩,
  ⟨"start_layer", .analyticDemand, [⟨"", "main 2255–2256"⟩]⟩,
  ⟨"reduced_graph", .construction, [⟨"", "main 2257–2262"⟩]⟩,
  ⟨"stable_reduced", .analyticDemand, [⟨"", "main 2262–2264, item (1)"⟩]⟩,
  ⟨"plus_operator", .definition, [⟨"", "main 2262–2264, item (2)"⟩]⟩,
  ⟨"printed_eigen", .analyticDemand, [⟨"", "main 2262–2264; KKL_PRINTED_CLONE_EQUATION_NO_GO"⟩]⟩,
  ⟨"reduced_primitive", .analyticDemand, [⟨"", "main 2265–2268, item (3); clone_spectral_referee_note.md addendum"⟩]⟩,
  ⟨"perron_reduced", .construction, [⟨"", "main 2265–2268"⟩]⟩,
  ⟨"C1_statement", .statement, [⟨"", "main 2270–2277"⟩]⟩,
  ⟨"eq_upper", .analyticDemand, [⟨"def:A098C78BD8F4887B7F6B760E", "main 2282, C.3"⟩]⟩,
  ⟨"eq_lower", .analyticDemand, [⟨"def:1EFE62BF639F55C8EB4D3CD0", "main 2286, C.4"⟩]⟩,
  ⟨"eq_entropy", .analyticDemand, [⟨"def:3CDDA656201D61E5B91BD245", "main 2290, C.5"⟩]⟩,
  ⟨"bounds_declared", .statement, [⟨"", "main 2278–2289"⟩]⟩,
  ⟨"entropy_declared", .analyticDemand, [⟨"", "main 2290–2293"⟩]⟩,
  ⟨"exclude_small_large", .analyticDemand, [⟨"", "main 2294–2297"⟩]⟩,
  ⟨"eq_plus_root", .analyticDemand, [⟨"def:57F4C7BF4A6D8EA516C3C18E", "main 2273, C.2"⟩]⟩,
  ⟨"unique_abstract_root", .analyticDemand, [⟨"", "main 2298–2303"⟩]⟩,
  ⟨"log_recast", .analyticDemand, [⟨"", "main 2305–2307"⟩]⟩,
  ⟨"eq_log_relation", .analyticDemand, [⟨"def:7377D2D97F643F59F3B10477", "main 2306, C.6"⟩]⟩,
  ⟨"ift", .analyticDemand, [⟨"", "main 2309–2313"⟩]⟩,
  ⟨"asymptotic_abstract", .analyticDemand, [⟨"", "main 2314–2318"⟩]⟩,
  ⟨"asymptotic_printed", .analyticDemand, [⟨"", "main 2314–2318"⟩]⟩,
  ⟨"archived_refutation", .analyticDemand, [⟨"", "KKL_PRINTED_CLONE_EQUATION_NO_GO; research/mlc_unified/kkl_transfer_orientation_audit.md §6.1"⟩]⟩,
  ⟨"archived_correction", .theoremCall, [⟨"", "KKL_CLONE_EIGEN; research/mlc_unified/corrected_clone_theorem_derivation.md Theorems 3.1, 5.1, 5.2"⟩]⟩
]

def cloneSymbolSites : List SymbolSite := [
  ⟨"C.cross:1.1", "main 2240:5; cross, math island 1, operand 1", "A", (.digraph .graphBase)⟩,
  ⟨"C.cross:2.1", "main 2240:52; cross, math island 2, operand 1", "V", (.vertexSet .graphBase)⟩,
  ⟨"C.cross:3.1", "main 2240:64; cross, math island 3, operand 1", "E \\subset V", (.vertexSet .gate)⟩,
  ⟨"C.cross:3.2", "main 2240:64; cross, math island 3, operand 2", "E \\subset V", (.vertexSet .graphBase)⟩,
  ⟨"C.cross:4.1", "main 2241:13; cross, math island 4, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.cross:5.1", "main 2241:46; cross, math island 5, operand 1", "A", (.digraph .graphBase)⟩,
  ⟨"C.cross:6.1", "main 2242:19; cross, math island 6, operand 1", "N \\in \\N", .nat⟩,
  ⟨"C.cross:7.1", "main 2242:63; cross, math island 7, operand 1", "A", (.digraph .graphBase)⟩,
  ⟨"C.cross:8.1", "main 2242:77; cross, math island 8, operand 1", "N-1", .nat⟩,
  ⟨"C.cross:8.2", "main 2242:77; cross, math island 8, operand 2", "N-1", .nat⟩,
  ⟨"C.cross:9.1", "main 2242:94; cross, math island 9, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.cross:10.1", "main 2243:24; cross, math island 10, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.cross:11.1", "main 2244:8; cross, math island 11, operand 1", "(A, E, N)", (.digraph .graphBase)⟩,
  ⟨"C.cross:11.2", "main 2244:8; cross, math island 11, operand 2", "(A, E, N)", (.vertexSet .gate)⟩,
  ⟨"C.cross:11.3", "main 2244:8; cross, math island 11, operand 3", "(A, E, N)", .nat⟩,
  ⟨"C.clone:1.1", "main 2245:15; clone, math island 1, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.clone:2.1", "main 2245:40; clone, math island 2, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.clone:3.1", "main 2245:57; clone, math island 3, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.clone:4.1", "main 2245:66; clone, math island 4, operand 1", "n+1", .nat⟩,
  ⟨"C.clone:4.2", "main 2245:66; clone, math island 4, operand 2", "n+1", .nat⟩,
  ⟨"C.clone:5.1", "main 2245:79; clone, math island 5, operand 1", "E_0, \\ldots, E_n", .vertexSetFamily⟩,
  ⟨"C.clone:5.2", "main 2245:79; clone, math island 5, operand 2", "E_0, \\ldots, E_n", (.vertexSet .gate0)⟩,
  ⟨"C.clone:5.3", "main 2245:79; clone, math island 5, operand 3", "E_0, \\ldots, E_n", (.vertexSet .gateLast)⟩,
  ⟨"C.clone:5.4", "main 2245:79; clone, math island 5, operand 4", "E_0, \\ldots, E_n", .nat⟩,
  ⟨"C.clone:6.1", "main 2245:101; clone, math island 6, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.clone:7.1", "main 2245:136; clone, math island 7, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.clone:8.1", "main 2245:161; clone, math island 8, operand 1", "E_0", (.vertexSet .gate0)⟩,
  ⟨"C.clone:9.1", "main 2245:208; clone, math island 9, operand 1", "E", (.vertexSet .gate)⟩,
  ⟨"C.clone:10.1", "main 2245:235; clone, math island 10, operand 1", "E_n", (.vertexSet .gateLast)⟩,
  ⟨"C.clone:10.2", "main 2245:235; clone, math island 10, operand 2", "E_n", .nat⟩,
  ⟨"C.clone:11.1", "main 2245:304; clone, math island 11, operand 1", "E_k", (.vertexSet .gateK)⟩,
  ⟨"C.clone:11.2", "main 2245:304; clone, math island 11, operand 2", "E_k", .nat⟩,
  ⟨"C.clone:12.1", "main 2245:315; clone, math island 12, operand 1", "k < n", .nat⟩,
  ⟨"C.clone:12.2", "main 2245:315; clone, math island 12, operand 2", "k < n", .nat⟩,
  ⟨"C.clone:13.1", "main 2245:338; clone, math island 13, operand 1", "E_{k+1}", (.vertexSet .gateNext)⟩,
  ⟨"C.clone:13.2", "main 2245:338; clone, math island 13, operand 2", "E_{k+1}", .nat⟩,
  ⟨"C.clone:13.3", "main 2245:338; clone, math island 13, operand 3", "E_{k+1}", .nat⟩,
  ⟨"C.clone:14.1", "main 2247:8; clone, math island 14, operand 1", "A_n", (.digraph .graphClone)⟩,
  ⟨"C.clone:14.2", "main 2247:8; clone, math island 14, operand 2", "A_n", .nat⟩,
  ⟨"C.clone:15.1", "main 2247:48; clone, math island 15, operand 1", "A_0 = A", (.digraph .graphBase)⟩,
  ⟨"C.clone:15.2", "main 2247:48; clone, math island 15, operand 2", "A_0 = A", (.digraph .graphBase)⟩,
  ⟨"C.clone:16.1", "main 2247:67; clone, math island 16, operand 1", "V_n", (.vertexSet .graphClone)⟩,
  ⟨"C.clone:16.2", "main 2247:67; clone, math island 16, operand 2", "V_n", .nat⟩,
  ⟨"C.clone:17.1", "main 2247:94; clone, math island 17, operand 1", "A_n", (.digraph .graphClone)⟩,
  ⟨"C.clone:17.2", "main 2247:94; clone, math island 17, operand 2", "A_n", .nat⟩,
  ⟨"C.perron:1.1", "main 2249:5; perron, math island 1, operand 1", "T\\from \\R^{V} \\to \\R^{V}", (.columnOperator .graphBase .graphBase)⟩,
  ⟨"C.perron:1.2", "main 2249:5; perron, math island 1, operand 2", "T\\from \\R^{V} \\to \\R^{V}", (.vectorSpace .graphBase)⟩,
  ⟨"C.perron:1.3", "main 2249:5; perron, math island 1, operand 3", "T\\from \\R^{V} \\to \\R^{V}", (.vertexSet .graphBase)⟩,
  ⟨"C.perron:1.4", "main 2249:5; perron, math island 1, operand 4", "T\\from \\R^{V} \\to \\R^{V}", (.vectorSpace .graphBase)⟩,
  ⟨"C.perron:1.5", "main 2249:5; perron, math island 1, operand 5", "T\\from \\R^{V} \\to \\R^{V}", (.vertexSet .graphBase)⟩,
  ⟨"C.perron:2.1", "main 2249:62; perron, math island 2, operand 1", "A", (.digraph .graphBase)⟩,
  ⟨"C.perron:3.1", "main 2250:5; perron, math island 3, operand 1", "T_n", (.columnOperator .graphClone .graphClone)⟩,
  ⟨"C.perron:3.2", "main 2250:5; perron, math island 3, operand 2", "T_n", .nat⟩,
  ⟨"C.perron:4.1", "main 2250:29; perron, math island 4, operand 1", "A_n", (.digraph .graphClone)⟩,
  ⟨"C.perron:4.2", "main 2250:29; perron, math island 4, operand 2", "A_n", .nat⟩,
  ⟨"C.perron:5.1", "main 2251:14; perron, math island 5, operand 1", "A", (.digraph .graphBase)⟩,
  ⟨"C.perron:6.1", "main 2251:37; perron, math island 6, operand 1", "T_0 = T", (.columnOperator .graphBase .graphBase)⟩,
  ⟨"C.perron:6.2", "main 2251:37; perron, math island 6, operand 2", "T_0 = T", (.columnOperator .graphBase .graphBase)⟩,
  ⟨"C.perron:7.1", "main 2251:86; perron, math island 7, operand 1", "T_n", (.columnOperator .graphClone .graphClone)⟩,
  ⟨"C.perron:7.2", "main 2251:86; perron, math island 7, operand 2", "T_n", .nat⟩,
  ⟨"C.perron:8.1", "main 2251:109; perron, math island 8, operand 1", "n \\in \\N", .nat⟩,
  ⟨"C.perron:9.1", "main 2252:5; perron, math island 9, operand 1", "\\lambda_n", .scalar⟩,
  ⟨"C.perron:9.2", "main 2252:5; perron, math island 9, operand 2", "\\lambda_n", .nat⟩,
  ⟨"C.perron:10.1", "main 2252:21; perron, math island 10, operand 1", "v_n", (.eigenweight .graphClone)⟩,
  ⟨"C.perron:10.2", "main 2252:21; perron, math island 10, operand 2", "v_n", .nat⟩,
  ⟨"C.perron:11.1", "main 2252:87; perron, math island 11, operand 1", "T_n", (.columnOperator .graphClone .graphClone)⟩,
  ⟨"C.perron:11.2", "main 2252:87; perron, math island 11, operand 2", "T_n", .nat⟩,
  ⟨"C.perron:12.1", "main 2253:4; perron, math island 12, operand 1", "v_n \\in \\R^{V_n}", (.eigenweight .graphClone)⟩,
  ⟨"C.perron:12.2", "main 2253:4; perron, math island 12, operand 2", "v_n \\in \\R^{V_n}", .nat⟩,
  ⟨"C.perron:12.3", "main 2253:4; perron, math island 12, operand 3", "v_n \\in \\R^{V_n}", (.vectorSpace .graphClone)⟩,
  ⟨"C.perron:12.4", "main 2253:4; perron, math island 12, operand 4", "v_n \\in \\R^{V_n}", (.vertexSet .graphClone)⟩,
  ⟨"C.perron:12.5", "main 2253:4; perron, math island 12, operand 5", "v_n \\in \\R^{V_n}", .nat⟩,
  ⟨"C.chain:1.1", "main 2254:23; chain, math island 1, operand 1", "x \\in E_0", (.graphVertex .gate0)⟩,
  ⟨"C.chain:1.2", "main 2254:23; chain, math island 1, operand 2", "x \\in E_0", (.vertexSet .gate0)⟩,
  ⟨"C.chain:2.1", "main 2254:40; chain, math island 2, operand 1", "y", (.graphVertex .gateK)⟩,
  ⟨"C.chain:3.1", "main 2254:60; chain, math island 3, operand 1", "x", (.graphVertex .gate0)⟩,
  ⟨"C.chain:4.1", "main 2254:67; chain, math island 4, operand 1", "E_k", (.vertexSet .gateK)⟩,
  ⟨"C.chain:4.2", "main 2254:67; chain, math island 4, operand 2", "E_k", .nat⟩,
  ⟨"C.chain:5.1", "main 2254:78; chain, math island 5, operand 1", "0 \\le k \\le n", .nat⟩,
  ⟨"C.chain:5.2", "main 2254:78; chain, math island 5, operand 2", "0 \\le k \\le n", .nat⟩,
  ⟨"C.chain:6.1", "main 2254:101; chain, math island 6, operand 1", "v_n(y) = \\lambda^k v_n(y)", .scalar⟩,
  ⟨"C.chain:6.2", "main 2254:101; chain, math island 6, operand 2", "v_n(y) = \\lambda^k v_n(y)", (.eigenweight .graphClone)⟩,
  ⟨"C.chain:6.3", "main 2254:101; chain, math island 6, operand 3", "v_n(y) = \\lambda^k v_n(y)", .nat⟩,
  ⟨"C.chain:6.4", "main 2254:101; chain, math island 6, operand 4", "v_n(y) = \\lambda^k v_n(y)", (.graphVertex .gateK)⟩,
  ⟨"C.chain:6.5", "main 2254:101; chain, math island 6, operand 5", "v_n(y) = \\lambda^k v_n(y)", .scalar⟩,
  ⟨"C.chain:6.6", "main 2254:101; chain, math island 6, operand 6", "v_n(y) = \\lambda^k v_n(y)", .scalar⟩,
  ⟨"C.chain:6.7", "main 2254:101; chain, math island 6, operand 7", "v_n(y) = \\lambda^k v_n(y)", .nat⟩,
  ⟨"C.chain:6.8", "main 2254:101; chain, math island 6, operand 8", "v_n(y) = \\lambda^k v_n(y)", .scalar⟩,
  ⟨"C.chain:6.9", "main 2254:101; chain, math island 6, operand 9", "v_n(y) = \\lambda^k v_n(y)", .scalar⟩,
  ⟨"C.chain:6.10", "main 2254:101; chain, math island 6, operand 10", "v_n(y) = \\lambda^k v_n(y)", (.eigenweight .graphClone)⟩,
  ⟨"C.chain:6.11", "main 2254:101; chain, math island 6, operand 11", "v_n(y) = \\lambda^k v_n(y)", .nat⟩,
  ⟨"C.chain:6.12", "main 2254:101; chain, math island 6, operand 12", "v_n(y) = \\lambda^k v_n(y)", (.graphVertex .gateK)⟩,
  ⟨"C.start_layer:1.1", "main 2255:28; start_layer, math island 1, operand 1", "n > N", .nat⟩,
  ⟨"C.start_layer:1.2", "main 2255:28; start_layer, math island 1, operand 2", "n > N", .nat⟩,
  ⟨"C.start_layer:2.1", "main 2255:67; start_layer, math island 2, operand 1", "n", .nat⟩,
  ⟨"C.start_layer:3.1", "main 2255:74; start_layer, math island 3, operand 1", "A_n", (.digraph .graphClone)⟩,
  ⟨"C.start_layer:3.2", "main 2255:74; start_layer, math island 3, operand 2", "A_n", .nat⟩,
  ⟨"C.start_layer:4.1", "main 2255:112; start_layer, math island 4, operand 1", "E_0", (.vertexSet .gate0)⟩,
  ⟨"C.start_layer:5.1", "main 2255:137; start_layer, math island 5, operand 1", "E_k", (.vertexSet .gateK)⟩,
  ⟨"C.start_layer:5.2", "main 2255:137; start_layer, math island 5, operand 2", "E_k", .nat⟩,
  ⟨"C.start_layer:6.1", "main 2255:149; start_layer, math island 6, operand 1", "0 \\le k \\le N", .nat⟩,
  ⟨"C.start_layer:6.2", "main 2255:149; start_layer, math island 6, operand 2", "0 \\le k \\le N", .nat⟩,
  ⟨"C.reduced:1.1", "main 2257:5; reduced, math island 1, operand 1", "\\hat A_n", (.digraph .gate0)⟩,
  ⟨"C.reduced:1.2", "main 2257:5; reduced, math island 1, operand 2", "\\hat A_n", .nat⟩,
  ⟨"C.reduced:2.1", "main 2257:50; reduced, math island 2, operand 1", "E_0 \\subset A_n", (.vertexSet .gate0)⟩,
  ⟨"C.reduced:2.2", "main 2257:50; reduced, math island 2, operand 2", "E_0 \\subset A_n", (.digraph .graphClone)⟩,
  ⟨"C.reduced:2.3", "main 2257:50; reduced, math island 2, operand 3", "E_0 \\subset A_n", .nat⟩,
  ⟨"C.reduced:3.1", "main 2257:99; reduced, math island 3, operand 1", "n", .nat⟩,
  ⟨"C.reduced:4.1", "main 2257:108; reduced, math island 4, operand 1", "x \\in E_k", (.graphVertex .gateK)⟩,
  ⟨"C.reduced:4.2", "main 2257:108; reduced, math island 4, operand 2", "x \\in E_k", (.vertexSet .gateK)⟩,
  ⟨"C.reduced:4.3", "main 2257:108; reduced, math island 4, operand 3", "x \\in E_k", .nat⟩,
  ⟨"C.reduced:5.1", "main 2257:123; reduced, math island 5, operand 1", "y \\in E_0", (.graphVertex .gate0)⟩,
  ⟨"C.reduced:5.2", "main 2257:123; reduced, math island 5, operand 2", "y \\in E_0", (.vertexSet .gate0)⟩,
  ⟨"C.reduced:6.1", "main 2257:138; reduced, math island 6, operand 1", "A_n", (.digraph .graphClone)⟩,
  ⟨"C.reduced:6.2", "main 2257:138; reduced, math island 6, operand 2", "A_n", .nat⟩,
  ⟨"C.reduced:7.1", "main 2257:165; reduced, math island 7, operand 1", "x'", (.graphVertex .gate0)⟩,
  ⟨"C.reduced:8.1", "main 2257:174; reduced, math island 8, operand 1", "y", (.graphVertex .gate0)⟩,
  ⟨"C.reduced:9.1", "main 2257:185; reduced, math island 9, operand 1", "x", (.graphVertex .gateK)⟩,
  ⟨"C.reduced:10.1", "main 2257:205; reduced, math island 10, operand 1", "x' \\in E_0", (.graphVertex .gate0)⟩,
  ⟨"C.reduced:10.2", "main 2257:205; reduced, math island 10, operand 2", "x' \\in E_0", (.vertexSet .gate0)⟩,
  ⟨"C.reduced:11.1", "main 2257:246; reduced, math island 11, operand 1", "k", .nat⟩,
  ⟨"C.reduced:12.1", "main 2257:254; reduced, math island 12, operand 1", "\\hat A_n", (.digraph .gate0)⟩,
  ⟨"C.reduced:12.2", "main 2257:254; reduced, math island 12, operand 2", "\\hat A_n", .nat⟩,
  ⟨"C.reduced:13.1", "main 2257:319; reduced, math island 13, operand 1", "E_0", (.vertexSet .gate0)⟩,
  ⟨"C.stable:1.1", "main 2260:11; stable, math island 1, operand 1", "\\hat A_n", (.digraph .gate0)⟩,
  ⟨"C.stable:1.2", "main 2260:11; stable, math island 1, operand 2", "\\hat A_n", .nat⟩,
  ⟨"C.stable:2.1", "main 2260:40; stable, math island 2, operand 1", "n", .nat⟩,
  ⟨"C.stable:3.1", "main 2260:49; stable, math island 3, operand 1", "n > N", .nat⟩,
  ⟨"C.stable:3.2", "main 2260:49; stable, math island 3, operand 2", "n > N", .nat⟩,
  ⟨"C.stable:4.1", "main 2260:88; stable, math island 4, operand 1", "E_0 \\subset A_n", (.vertexSet .gate0)⟩,
  ⟨"C.stable:4.2", "main 2260:88; stable, math island 4, operand 2", "E_0 \\subset A_n", (.digraph .graphClone)⟩,
  ⟨"C.stable:4.3", "main 2260:88; stable, math island 4, operand 3", "E_0 \\subset A_n", .nat⟩,
  ⟨"C.stable:5.1", "main 2260:122; stable, math island 5, operand 1", "\\hat A = \\hat A_n", (.digraph .gate0)⟩,
  ⟨"C.stable:5.2", "main 2260:122; stable, math island 5, operand 2", "\\hat A = \\hat A_n", (.digraph .gate0)⟩,
  ⟨"C.stable:5.3", "main 2260:122; stable, math island 5, operand 3", "\\hat A = \\hat A_n", .nat⟩,
  ⟨"C.stable:6.1", "main 2260:150; stable, math island 6, operand 1", "n > N", .nat⟩,
  ⟨"C.stable:6.2", "main 2260:150; stable, math island 6, operand 2", "n > N", .nat⟩,
  ⟨"C.positive_weight:1.1", "main 2262:5; positive_weight, math island 1, operand 1", "\\lambda>0", .scalar⟩,
  ⟨"C.positive_weight:2.1", "main 2262:25; positive_weight, math island 2, operand 1", "\\hat T_\\lambda", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.positive_weight:2.2", "main 2262:25; positive_weight, math island 2, operand 2", "\\hat T_\\lambda", .scalar⟩,
  ⟨"C.positive_weight:3.1", "main 2262:71; positive_weight, math island 3, operand 1", "\\hat A", (.digraph .gate0)⟩,
  ⟨"C.positive_weight:4.1", "main 2262:101; positive_weight, math island 4, operand 1", "\\lambda^k", .scalar⟩,
  ⟨"C.positive_weight:4.2", "main 2262:101; positive_weight, math island 4, operand 2", "\\lambda^k", .scalar⟩,
  ⟨"C.positive_weight:4.3", "main 2262:101; positive_weight, math island 4, operand 3", "\\lambda^k", .nat⟩,
  ⟨"C.positive_weight:5.1", "main 2262:159; positive_weight, math island 5, operand 1", "k", .nat⟩,
  ⟨"C.positive_weight:6.1", "main 2264:1; positive_weight, math island 6, operand 1", "v_n|_{E_0}", (.eigenweight .gate0)⟩,
  ⟨"C.positive_weight:6.2", "main 2264:1; positive_weight, math island 6, operand 2", "v_n|_{E_0}", (.eigenweight .graphClone)⟩,
  ⟨"C.positive_weight:6.3", "main 2264:1; positive_weight, math island 6, operand 3", "v_n|_{E_0}", .nat⟩,
  ⟨"C.positive_weight:6.4", "main 2264:1; positive_weight, math island 6, operand 4", "v_n|_{E_0}", (.vertexSet .gate0)⟩,
  ⟨"C.positive_weight:7.1", "main 2264:35; positive_weight, math island 7, operand 1", "\\hat T_{\\lambda_n}", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.positive_weight:7.2", "main 2264:35; positive_weight, math island 7, operand 2", "\\hat T_{\\lambda_n}", .scalar⟩,
  ⟨"C.positive_weight:7.3", "main 2264:35; positive_weight, math island 7, operand 3", "\\hat T_{\\lambda_n}", .nat⟩,
  ⟨"C.positive_weight:8.1", "main 2264:72; positive_weight, math island 8, operand 1", "\\lambda_n^n", .scalar⟩,
  ⟨"C.positive_weight:8.2", "main 2264:72; positive_weight, math island 8, operand 2", "\\lambda_n^n", .scalar⟩,
  ⟨"C.positive_weight:8.3", "main 2264:72; positive_weight, math island 8, operand 3", "\\lambda_n^n", .nat⟩,
  ⟨"C.positive_weight:8.4", "main 2264:72; positive_weight, math island 8, operand 4", "\\lambda_n^n", .nat⟩,
  ⟨"C.reduced_perron:1.1", "main 2266:5; reduced_perron, math island 1, operand 1", "\\lambda >0", .scalar⟩,
  ⟨"C.reduced_perron:2.1", "main 2266:30; reduced_perron, math island 2, operand 1", "\\hat T_\\lambda", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.reduced_perron:2.2", "main 2266:30; reduced_perron, math island 2, operand 2", "\\hat T_\\lambda", .scalar⟩,
  ⟨"C.reduced_perron:3.1", "main 2267:13; reduced_perron, math island 3, operand 1", "h(\\lambda)", .scalar⟩,
  ⟨"C.reduced_perron:3.2", "main 2267:13; reduced_perron, math island 3, operand 2", "h(\\lambda)", .realFunction⟩,
  ⟨"C.reduced_perron:3.3", "main 2267:13; reduced_perron, math island 3, operand 3", "h(\\lambda)", .scalar⟩,
  ⟨"C.reduced_perron:4.1", "main 2267:55; reduced_perron, math island 4, operand 1", "\\hat T_\\lambda", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.reduced_perron:4.2", "main 2267:55; reduced_perron, math island 4, operand 2", "\\hat T_\\lambda", .scalar⟩,
  ⟨"C.reduced_perron:5.1", "main 2267:77; reduced_perron, math island 5, operand 1", "\\hat v_\\lambda", .eigenweightFamily⟩,
  ⟨"C.reduced_perron:5.2", "main 2267:77; reduced_perron, math island 5, operand 2", "\\hat v_\\lambda", .scalar⟩,
  ⟨"C.statement:1.1", "main 2271:5; statement, math island 1, operand 1", "n", .nat⟩,
  ⟨"C.statement:2.1", "main 2272:1; statement, math island 2, operand 1", "\\lambda_n", .scalar⟩,
  ⟨"C.statement:2.2", "main 2272:1; statement, math island 2, operand 2", "\\lambda_n", .nat⟩,
  ⟨"C.statement:3.1", "main 2272:40; statement, math island 3, operand 1", "\\lambda \\in \\R^+", .scalar⟩,
  ⟨"C.statement:4.1", "main 2273:1; statement, math island 4, operand 1", "h(\\lambda) = \\lambda^n,", .scalar⟩,
  ⟨"C.statement:4.2", "main 2273:1; statement, math island 4, operand 2", "h(\\lambda) = \\lambda^n,", .realFunction⟩,
  ⟨"C.statement:4.3", "main 2273:1; statement, math island 4, operand 3", "h(\\lambda) = \\lambda^n,", .scalar⟩,
  ⟨"C.statement:4.4", "main 2273:1; statement, math island 4, operand 4", "h(\\lambda) = \\lambda^n,", .scalar⟩,
  ⟨"C.statement:4.5", "main 2273:1; statement, math island 4, operand 5", "h(\\lambda) = \\lambda^n,", .scalar⟩,
  ⟨"C.statement:4.6", "main 2273:1; statement, math island 4, operand 6", "h(\\lambda) = \\lambda^n,", .nat⟩,
  ⟨"C.statement:5.1", "main 2276:5; statement, math island 5, operand 1", "v_n|_{E_0} = \\hat v_{\\lambda_n}", (.eigenweight .gate0)⟩,
  ⟨"C.statement:5.2", "main 2276:5; statement, math island 5, operand 2", "v_n|_{E_0} = \\hat v_{\\lambda_n}", (.eigenweight .graphClone)⟩,
  ⟨"C.statement:5.3", "main 2276:5; statement, math island 5, operand 3", "v_n|_{E_0} = \\hat v_{\\lambda_n}", .nat⟩,
  ⟨"C.statement:5.4", "main 2276:5; statement, math island 5, operand 4", "v_n|_{E_0} = \\hat v_{\\lambda_n}", (.vertexSet .gate0)⟩,
  ⟨"C.statement:5.5", "main 2276:5; statement, math island 5, operand 5", "v_n|_{E_0} = \\hat v_{\\lambda_n}", (.eigenweight .gate0)⟩,
  ⟨"C.statement:5.6", "main 2276:5; statement, math island 5, operand 6", "v_n|_{E_0} = \\hat v_{\\lambda_n}", .eigenweightFamily⟩,
  ⟨"C.statement:5.7", "main 2276:5; statement, math island 5, operand 7", "v_n|_{E_0} = \\hat v_{\\lambda_n}", .scalar⟩,
  ⟨"C.statement:5.8", "main 2276:5; statement, math island 5, operand 8", "v_n|_{E_0} = \\hat v_{\\lambda_n}", .nat⟩,
  ⟨"C.statement:6.1", "main 2277:11; statement, math island 6, operand 1", "\\lambda_n \\to 1", .scalar⟩,
  ⟨"C.statement:6.2", "main 2277:11; statement, math island 6, operand 2", "\\lambda_n \\to 1", .nat⟩,
  ⟨"C.statement:7.1", "main 2277:33; statement, math island 7, operand 1", "\\lambda_n^n \\to h(1)", .scalar⟩,
  ⟨"C.statement:7.2", "main 2277:33; statement, math island 7, operand 2", "\\lambda_n^n \\to h(1)", .scalar⟩,
  ⟨"C.statement:7.3", "main 2277:33; statement, math island 7, operand 3", "\\lambda_n^n \\to h(1)", .nat⟩,
  ⟨"C.statement:7.4", "main 2277:33; statement, math island 7, operand 4", "\\lambda_n^n \\to h(1)", .nat⟩,
  ⟨"C.statement:7.5", "main 2277:33; statement, math island 7, operand 5", "\\lambda_n^n \\to h(1)", .scalar⟩,
  ⟨"C.statement:7.6", "main 2277:33; statement, math island 7, operand 6", "\\lambda_n^n \\to h(1)", .realFunction⟩,
  ⟨"C.statement:8.1", "main 2277:59; statement, math island 8, operand 1", "n\\to \\infty", .nat⟩,
  ⟨"C.statement:9.1", "main 2277:83; statement, math island 9, operand 1", "v_n|_{E_0} \\to \\hat v_1", (.eigenweight .gate0)⟩,
  ⟨"C.statement:9.2", "main 2277:83; statement, math island 9, operand 2", "v_n|_{E_0} \\to \\hat v_1", (.eigenweight .graphClone)⟩,
  ⟨"C.statement:9.3", "main 2277:83; statement, math island 9, operand 3", "v_n|_{E_0} \\to \\hat v_1", .nat⟩,
  ⟨"C.statement:9.4", "main 2277:83; statement, math island 9, operand 4", "v_n|_{E_0} \\to \\hat v_1", (.vertexSet .gate0)⟩,
  ⟨"C.statement:9.5", "main 2277:83; statement, math island 9, operand 5", "v_n|_{E_0} \\to \\hat v_1", (.eigenweight .gate0)⟩,
  ⟨"C.statement:9.6", "main 2277:83; statement, math island 9, operand 6", "v_n|_{E_0} \\to \\hat v_1", .eigenweightFamily⟩,
  ⟨"C.bounds:1.1", "main 2282:1; bounds, math island 1, operand 1", "\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.bounds:1.2", "main 2282:1; bounds, math island 1, operand 2", "\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", .scalar⟩,
  ⟨"C.bounds:1.3", "main 2282:1; bounds, math island 1, operand 3", "\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", .scalar⟩,
  ⟨"C.bounds:1.4", "main 2282:1; bounds, math island 1, operand 4", "\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", .scalar⟩,
  ⟨"C.bounds:1.5", "main 2282:1; bounds, math island 1, operand 5", "\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", .nat⟩,
  ⟨"C.bounds:1.6", "main 2282:1; bounds, math island 1, operand 6", "\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.bounds:2.1", "main 2282:1; bounds, math island 1, operand 7", "\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", .scalar⟩,
  ⟨"C.bounds:3.1", "main 2286:1; bounds, math island 2, operand 1", "\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.bounds:3.2", "main 2286:1; bounds, math island 2, operand 2", "\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", .scalar⟩,
  ⟨"C.bounds:3.3", "main 2286:1; bounds, math island 2, operand 3", "\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", .scalar⟩,
  ⟨"C.bounds:3.4", "main 2286:1; bounds, math island 2, operand 4", "\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", .scalar⟩,
  ⟨"C.bounds:3.5", "main 2286:1; bounds, math island 2, operand 5", "\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", .nat⟩,
  ⟨"C.bounds:3.6", "main 2286:1; bounds, math island 2, operand 6", "\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.bounds:4.1", "main 2286:1; bounds, math island 2, operand 7", "\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", .scalar⟩,
  ⟨"C.bounds:5.1", "main 2290:1; bounds, math island 3, operand 1", "h(1) > 1", .scalar⟩,
  ⟨"C.bounds:5.2", "main 2290:1; bounds, math island 3, operand 2", "h(1) > 1", .realFunction⟩,
  ⟨"C.bounds:6.1", "main 2293:9; bounds, math island 4, operand 1", "\\hat T_1", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.exclusion:1.1", "main 2295:1; exclusion, math island 1, operand 1", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:1.2", "main 2295:1; exclusion, math island 1, operand 2", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .realFunction⟩,
  ⟨"C.exclusion:1.3", "main 2295:1; exclusion, math island 1, operand 3", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:1.4", "main 2295:1; exclusion, math island 1, operand 4", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:1.5", "main 2295:1; exclusion, math island 1, operand 5", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:1.6", "main 2295:1; exclusion, math island 1, operand 6", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .nat⟩,
  ⟨"C.exclusion:1.7", "main 2295:1; exclusion, math island 1, operand 7", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:1.8", "main 2295:1; exclusion, math island 1, operand 8", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:1.9", "main 2295:1; exclusion, math island 1, operand 9", "h(\\lambda) > \\lambda^N \\ge \\lambda^n", .nat⟩,
  ⟨"C.exclusion:2.1", "main 2295:45; exclusion, math island 2, operand 1", "\\lambda \\in (0, 1]", .scalar⟩,
  ⟨"C.exclusion:3.1", "main 2295:70; exclusion, math island 3, operand 1", "n > N", .nat⟩,
  ⟨"C.exclusion:3.2", "main 2295:70; exclusion, math island 3, operand 2", "n > N", .nat⟩,
  ⟨"C.exclusion:4.1", "main 2297:1; exclusion, math island 4, operand 1", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.2", "main 2297:1; exclusion, math island 4, operand 2", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .realFunction⟩,
  ⟨"C.exclusion:4.3", "main 2297:1; exclusion, math island 4, operand 3", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.4", "main 2297:1; exclusion, math island 4, operand 4", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.5", "main 2297:1; exclusion, math island 4, operand 5", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.6", "main 2297:1; exclusion, math island 4, operand 6", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .realFunction⟩,
  ⟨"C.exclusion:4.7", "main 2297:1; exclusion, math island 4, operand 7", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.8", "main 2297:1; exclusion, math island 4, operand 8", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.9", "main 2297:1; exclusion, math island 4, operand 9", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .nat⟩,
  ⟨"C.exclusion:4.10", "main 2297:1; exclusion, math island 4, operand 10", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.11", "main 2297:1; exclusion, math island 4, operand 11", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .scalar⟩,
  ⟨"C.exclusion:4.12", "main 2297:1; exclusion, math island 4, operand 12", "h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", .nat⟩,
  ⟨"C.exclusion:5.1", "main 2297:50; exclusion, math island 5, operand 1", "\\lambda \\in [2, \\infty)", .scalar⟩,
  ⟨"C.exclusion:6.1", "main 2297:80; exclusion, math island 6, operand 1", "n", .nat⟩,
  ⟨"C.unique:1.1", "main 2299:6; unique, math island 1, operand 1", "n", .nat⟩,
  ⟨"C.unique:2.1", "main 2300:1; unique, math island 2, operand 1", "\\frac{d}{d\\lambda}\\lambda^n", .scalar⟩,
  ⟨"C.unique:2.2", "main 2300:1; unique, math island 2, operand 2", "\\frac{d}{d\\lambda}\\lambda^n", .scalar⟩,
  ⟨"C.unique:2.3", "main 2300:1; unique, math island 2, operand 3", "\\frac{d}{d\\lambda}\\lambda^n", .scalar⟩,
  ⟨"C.unique:2.4", "main 2300:1; unique, math island 2, operand 4", "\\frac{d}{d\\lambda}\\lambda^n", .nat⟩,
  ⟨"C.unique:3.1", "main 2300:68; unique, math island 3, operand 1", "[1, 2]", .scalar⟩,
  ⟨"C.unique:4.1", "main 2300:84; unique, math island 4, operand 1", "h'(\\lambda)", .scalar⟩,
  ⟨"C.unique:4.2", "main 2300:84; unique, math island 4, operand 2", "h'(\\lambda)", .realFunction⟩,
  ⟨"C.unique:4.3", "main 2300:84; unique, math island 4, operand 3", "h'(\\lambda)", .scalar⟩,
  ⟨"C.unique:5.1", "main 2301:71; unique, math island 5, operand 1", "\\R^+", .scalar⟩,
  ⟨"C.unique:6.1", "main 2301:99; unique, math island 6, operand 1", "(1, 2)", .scalar⟩,
  ⟨"C.log:1.1", "main 2304:9; log, math island 1, operand 1", "\\alpha = 1/n", .scalar⟩,
  ⟨"C.log:1.2", "main 2304:9; log, math island 1, operand 2", "\\alpha = 1/n", .nat⟩,
  ⟨"C.log:2.1", "main 2306:1; log, math island 2, operand 1", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .scalar⟩,
  ⟨"C.log:2.2", "main 2306:1; log, math island 2, operand 2", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .scalar⟩,
  ⟨"C.log:2.3", "main 2306:1; log, math island 2, operand 3", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .scalar⟩,
  ⟨"C.log:2.4", "main 2306:1; log, math island 2, operand 4", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .scalar⟩,
  ⟨"C.log:2.5", "main 2306:1; log, math island 2, operand 5", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .realFunction⟩,
  ⟨"C.log:2.6", "main 2306:1; log, math island 2, operand 6", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .scalar⟩,
  ⟨"C.log:2.7", "main 2306:1; log, math island 2, operand 7", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .scalar⟩,
  ⟨"C.log:2.8", "main 2306:1; log, math island 2, operand 8", "\\alpha \\log h(\\lambda) = \\log \\lambda.", .scalar⟩,
  ⟨"C.ift:1.1", "main 2309:9; ift, math island 1, operand 1", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .realPairFunction⟩,
  ⟨"C.ift:1.2", "main 2309:9; ift, math island 1, operand 2", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .scalar⟩,
  ⟨"C.ift:1.3", "main 2309:9; ift, math island 1, operand 3", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .scalar⟩,
  ⟨"C.ift:1.4", "main 2309:9; ift, math island 1, operand 4", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .scalar⟩,
  ⟨"C.ift:1.5", "main 2309:9; ift, math island 1, operand 5", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .scalar⟩,
  ⟨"C.ift:1.6", "main 2309:9; ift, math island 1, operand 6", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .realFunction⟩,
  ⟨"C.ift:1.7", "main 2309:9; ift, math island 1, operand 7", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .scalar⟩,
  ⟨"C.ift:1.8", "main 2309:9; ift, math island 1, operand 8", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .scalar⟩,
  ⟨"C.ift:1.9", "main 2309:9; ift, math island 1, operand 9", "g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", .scalar⟩,
  ⟨"C.ift:2.1", "main 2309:82; ift, math island 2, operand 1", "g(0, 1) = 0", .scalar⟩,
  ⟨"C.ift:2.2", "main 2309:82; ift, math island 2, operand 2", "g(0, 1) = 0", .realPairFunction⟩,
  ⟨"C.ift:3.1", "main 2309:101; ift, math island 3, operand 1", "\\dd_\\alpha g(0, 1) = \\log h(1)", .scalar⟩,
  ⟨"C.ift:3.2", "main 2309:101; ift, math island 3, operand 2", "\\dd_\\alpha g(0, 1) = \\log h(1)", .realPairFunction⟩,
  ⟨"C.ift:3.3", "main 2309:101; ift, math island 3, operand 3", "\\dd_\\alpha g(0, 1) = \\log h(1)", .scalar⟩,
  ⟨"C.ift:3.4", "main 2309:101; ift, math island 3, operand 4", "\\dd_\\alpha g(0, 1) = \\log h(1)", .scalar⟩,
  ⟨"C.ift:3.5", "main 2309:101; ift, math island 3, operand 5", "\\dd_\\alpha g(0, 1) = \\log h(1)", .scalar⟩,
  ⟨"C.ift:3.6", "main 2309:101; ift, math island 3, operand 6", "\\dd_\\alpha g(0, 1) = \\log h(1)", .realFunction⟩,
  ⟨"C.ift:4.1", "main 2309:138; ift, math island 4, operand 1", "\\dd_\\lambda g(0, 1) = -1", .scalar⟩,
  ⟨"C.ift:4.2", "main 2309:138; ift, math island 4, operand 2", "\\dd_\\lambda g(0, 1) = -1", .realPairFunction⟩,
  ⟨"C.ift:4.3", "main 2309:138; ift, math island 4, operand 3", "\\dd_\\lambda g(0, 1) = -1", .scalar⟩,
  ⟨"C.ift:5.1", "main 2312:37; ift, math island 5, operand 1", "\\lambda \\equiv\\lambda(\\alpha)", .scalar⟩,
  ⟨"C.ift:5.2", "main 2312:37; ift, math island 5, operand 2", "\\lambda \\equiv\\lambda(\\alpha)", .realFunction⟩,
  ⟨"C.ift:5.3", "main 2312:37; ift, math island 5, operand 3", "\\lambda \\equiv\\lambda(\\alpha)", .scalar⟩,
  ⟨"C.ift:6.1", "main 2312:77; ift, math island 6, operand 1", "\\alpha", .scalar⟩,
  ⟨"C.ift:8.1", "main 2313:6; ift, math island 7, operand 1", "\\lambda(0) = 1", .scalar⟩,
  ⟨"C.ift:8.2", "main 2313:6; ift, math island 7, operand 2", "\\lambda(0) = 1", .realFunction⟩,
  ⟨"C.ift:9.1", "main 2313:27; ift, math island 8, operand 1", "\\lambda'(0) = \\log h(1)", .scalar⟩,
  ⟨"C.ift:9.2", "main 2313:27; ift, math island 8, operand 2", "\\lambda'(0) = \\log h(1)", .realFunction⟩,
  ⟨"C.ift:9.3", "main 2313:27; ift, math island 8, operand 3", "\\lambda'(0) = \\log h(1)", .scalar⟩,
  ⟨"C.ift:9.4", "main 2313:27; ift, math island 8, operand 4", "\\lambda'(0) = \\log h(1)", .scalar⟩,
  ⟨"C.ift:9.5", "main 2313:27; ift, math island 8, operand 5", "\\lambda'(0) = \\log h(1)", .realFunction⟩,
  ⟨"C.conclusion:1.1", "main 2315:1; conclusion, math island 1, operand 1", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .scalar⟩,
  ⟨"C.conclusion:1.2", "main 2315:1; conclusion, math island 1, operand 2", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .scalar⟩,
  ⟨"C.conclusion:1.3", "main 2315:1; conclusion, math island 1, operand 3", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .nat⟩,
  ⟨"C.conclusion:1.4", "main 2315:1; conclusion, math island 1, operand 4", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .scalar⟩,
  ⟨"C.conclusion:1.5", "main 2315:1; conclusion, math island 1, operand 5", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .scalar⟩,
  ⟨"C.conclusion:1.6", "main 2315:1; conclusion, math island 1, operand 6", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .scalar⟩,
  ⟨"C.conclusion:1.7", "main 2315:1; conclusion, math island 1, operand 7", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .realFunction⟩,
  ⟨"C.conclusion:1.8", "main 2315:1; conclusion, math island 1, operand 8", "\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", .nat⟩,
  ⟨"C.call:cross_section:1", "C.cross; formal operand 1", "implicit/explicit operand A", (.digraph .graphBase)⟩,
  ⟨"C.call:cross_section:2", "C.cross; formal operand 2", "implicit/explicit operand V", (.vertexSet .graphBase)⟩,
  ⟨"C.call:cross_section:3", "C.cross; formal operand 3", "implicit/explicit operand E", (.vertexSet .gate)⟩,
  ⟨"C.call:cross_section:4", "C.cross; formal operand 4", "implicit/explicit operand N", .nat⟩,
  ⟨"C.call:cross_section:5", "C.cross; formal operand 5", "implicit/explicit operand basePath", (.directedPath .graphBase)⟩,
  ⟨"C.call:cross_section:6", "C.cross; formal operand 6", "implicit/explicit operand baseEdge", (.directedEdge .graphBase)⟩,
  ⟨"C.call:clone:1", "C.clone; formal operand 1", "implicit/explicit operand A", (.digraph .graphBase)⟩,
  ⟨"C.call:clone:2", "C.clone; formal operand 2", "implicit/explicit operand E", (.vertexSet .gate)⟩,
  ⟨"C.call:clone:3", "C.clone; formal operand 3", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:clone:4", "C.clone; formal operand 4", "implicit/explicit operand nPlus1", .nat⟩,
  ⟨"C.call:clone:5", "C.clone; formal operand 5", "implicit/explicit operand An", (.digraph .graphClone)⟩,
  ⟨"C.call:clone:6", "C.clone; formal operand 6", "implicit/explicit operand Vn", (.vertexSet .graphClone)⟩,
  ⟨"C.call:clone:7", "C.clone; formal operand 7", "implicit/explicit operand layers", .vertexSetFamily⟩,
  ⟨"C.call:clone:8", "C.clone; formal operand 8", "implicit/explicit operand E0", (.vertexSet .gate0)⟩,
  ⟨"C.call:clone:9", "C.clone; formal operand 9", "implicit/explicit operand En", (.vertexSet .gateLast)⟩,
  ⟨"C.call:clone:10", "C.clone; formal operand 10", "implicit/explicit operand Ek", (.vertexSet .gateK)⟩,
  ⟨"C.call:clone:11", "C.clone; formal operand 11", "implicit/explicit operand EkNext", (.vertexSet .gateNext)⟩,
  ⟨"C.call:clone:12", "C.clone; formal operand 12", "implicit/explicit operand k", .nat⟩,
  ⟨"C.call:clone:13", "C.clone; formal operand 13", "implicit/explicit operand gateVertex", (.graphVertex .gate)⟩,
  ⟨"C.call:clone:14", "C.clone; formal operand 14", "implicit/explicit operand chainVertex", (.graphVertex .gateK)⟩,
  ⟨"C.call:clone:15", "C.clone; formal operand 15", "implicit/explicit operand chainNext", (.graphVertex .gateNext)⟩,
  ⟨"C.call:clone:16", "C.clone; formal operand 16", "implicit/explicit operand A0", (.digraph .graphBase)⟩,
  ⟨"C.call:perron:1", "C.perron; formal operand 1", "implicit/explicit operand A", (.digraph .graphBase)⟩,
  ⟨"C.call:perron:2", "C.perron; formal operand 2", "implicit/explicit operand An", (.digraph .graphClone)⟩,
  ⟨"C.call:perron:3", "C.perron; formal operand 3", "implicit/explicit operand V", (.vertexSet .graphBase)⟩,
  ⟨"C.call:perron:4", "C.perron; formal operand 4", "implicit/explicit operand Vn", (.vertexSet .graphClone)⟩,
  ⟨"C.call:perron:5", "C.perron; formal operand 5", "implicit/explicit operand RV", (.vectorSpace .graphBase)⟩,
  ⟨"C.call:perron:6", "C.perron; formal operand 6", "implicit/explicit operand RVn", (.vectorSpace .graphClone)⟩,
  ⟨"C.call:perron:7", "C.perron; formal operand 7", "implicit/explicit operand T", (.columnOperator .graphBase .graphBase)⟩,
  ⟨"C.call:perron:8", "C.perron; formal operand 8", "implicit/explicit operand Tn", (.columnOperator .graphClone .graphClone)⟩,
  ⟨"C.call:perron:9", "C.perron; formal operand 9", "implicit/explicit operand T0", (.columnOperator .graphBase .graphBase)⟩,
  ⟨"C.call:perron:10", "C.perron; formal operand 10", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:perron:11", "C.perron; formal operand 11", "implicit/explicit operand lambdaN", .scalar⟩,
  ⟨"C.call:perron:12", "C.perron; formal operand 12", "implicit/explicit operand vn", (.eigenweight .graphClone)⟩,
  ⟨"C.call:chain_printed:1", "C.chain; formal operand 1", "implicit/explicit operand vn", (.eigenweight .graphClone)⟩,
  ⟨"C.call:chain_printed:2", "C.chain; formal operand 2", "implicit/explicit operand x0", (.graphVertex .gate0)⟩,
  ⟨"C.call:chain_printed:3", "C.chain; formal operand 3", "implicit/explicit operand yk", (.graphVertex .gateK)⟩,
  ⟨"C.call:chain_printed:4", "C.chain; formal operand 4", "implicit/explicit operand Ek", (.vertexSet .gateK)⟩,
  ⟨"C.call:chain_printed:5", "C.chain; formal operand 5", "implicit/explicit operand E0", (.vertexSet .gate0)⟩,
  ⟨"C.call:chain_printed:6", "C.chain; formal operand 6", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:chain_printed:7", "C.chain; formal operand 7", "implicit/explicit operand k", .nat⟩,
  ⟨"C.call:chain_printed:8", "C.chain; formal operand 8", "implicit/explicit operand lambdaPrinted", .scalar⟩,
  ⟨"C.call:chain_printed:9", "C.chain; formal operand 9", "implicit/explicit operand weightY", .scalar⟩,
  ⟨"C.call:chain_printed:10", "C.chain; formal operand 10", "implicit/explicit operand printedProduct", .scalar⟩,
  ⟨"C.call:chain_correction:1", "C.chain; formal operand 1", "implicit/explicit operand Tn", (.columnOperator .graphClone .graphClone)⟩,
  ⟨"C.call:chain_correction:2", "C.chain; formal operand 2", "implicit/explicit operand lambdaN", .scalar⟩,
  ⟨"C.call:chain_correction:3", "C.chain; formal operand 3", "implicit/explicit operand vn", (.eigenweight .graphClone)⟩,
  ⟨"C.call:chain_correction:4", "C.chain; formal operand 4", "implicit/explicit operand x0", (.graphVertex .gate0)⟩,
  ⟨"C.call:chain_correction:5", "C.chain; formal operand 5", "implicit/explicit operand yk", (.graphVertex .gateK)⟩,
  ⟨"C.call:chain_correction:6", "C.chain; formal operand 6", "implicit/explicit operand k", .nat⟩,
  ⟨"C.call:chain_correction:7", "C.chain; formal operand 7", "implicit/explicit operand weightY", .scalar⟩,
  ⟨"C.call:chain_correction:8", "C.chain; formal operand 8", "implicit/explicit operand weightX", .scalar⟩,
  ⟨"C.call:start_layer:1", "C.start_layer; formal operand 1", "implicit/explicit operand An", (.digraph .graphClone)⟩,
  ⟨"C.call:start_layer:2", "C.start_layer; formal operand 2", "implicit/explicit operand E0", (.vertexSet .gate0)⟩,
  ⟨"C.call:start_layer:3", "C.start_layer; formal operand 3", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:start_layer:4", "C.start_layer; formal operand 4", "implicit/explicit operand N", .nat⟩,
  ⟨"C.call:start_layer:5", "C.start_layer; formal operand 5", "implicit/explicit operand longPath", (.directedPath .graphClone)⟩,
  ⟨"C.call:start_layer:6", "C.start_layer; formal operand 6", "implicit/explicit operand kStart", .nat⟩,
  ⟨"C.call:start_layer:7", "C.start_layer; formal operand 7", "implicit/explicit operand EkStart", (.vertexSet .gateK)⟩,
  ⟨"C.call:start_layer:8", "C.start_layer; formal operand 8", "implicit/explicit operand xStart", (.graphVertex .gateK)⟩,
  ⟨"C.call:reduced_graph:1", "C.reduced; formal operand 1", "implicit/explicit operand An", (.digraph .graphClone)⟩,
  ⟨"C.call:reduced_graph:2", "C.reduced; formal operand 2", "implicit/explicit operand E0", (.vertexSet .gate0)⟩,
  ⟨"C.call:reduced_graph:3", "C.reduced; formal operand 3", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:reduced_graph:4", "C.reduced; formal operand 4", "implicit/explicit operand longPath", (.directedPath .graphClone)⟩,
  ⟨"C.call:reduced_graph:5", "C.reduced; formal operand 5", "implicit/explicit operand xStart", (.graphVertex .gateK)⟩,
  ⟨"C.call:reduced_graph:6", "C.reduced; formal operand 6", "implicit/explicit operand yEnd", (.graphVertex .gate0)⟩,
  ⟨"C.call:reduced_graph:7", "C.reduced; formal operand 7", "implicit/explicit operand xPrime", (.graphVertex .gate0)⟩,
  ⟨"C.call:reduced_graph:8", "C.reduced; formal operand 8", "implicit/explicit operand EkStart", (.vertexSet .gateK)⟩,
  ⟨"C.call:reduced_graph:9", "C.reduced; formal operand 9", "implicit/explicit operand kStart", .nat⟩,
  ⟨"C.call:reduced_graph:10", "C.reduced; formal operand 10", "implicit/explicit operand edgeHat", (.directedEdge .gate0)⟩,
  ⟨"C.call:reduced_graph:11", "C.reduced; formal operand 11", "implicit/explicit operand hatAn", (.digraph .gate0)⟩,
  ⟨"C.call:stable_reduced:1", "C.stable; formal operand 1", "implicit/explicit operand A", (.digraph .graphBase)⟩,
  ⟨"C.call:stable_reduced:2", "C.stable; formal operand 2", "implicit/explicit operand E", (.vertexSet .gate)⟩,
  ⟨"C.call:stable_reduced:3", "C.stable; formal operand 3", "implicit/explicit operand N", .nat⟩,
  ⟨"C.call:stable_reduced:4", "C.stable; formal operand 4", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:stable_reduced:5", "C.stable; formal operand 5", "implicit/explicit operand E0", (.vertexSet .gate0)⟩,
  ⟨"C.call:stable_reduced:6", "C.stable; formal operand 6", "implicit/explicit operand hatAn", (.digraph .gate0)⟩,
  ⟨"C.call:stable_reduced:7", "C.stable; formal operand 7", "implicit/explicit operand hatA", (.digraph .gate0)⟩,
  ⟨"C.call:plus_operator:1", "C.positive_weight; formal operand 1", "implicit/explicit operand hatA", (.digraph .gate0)⟩,
  ⟨"C.call:plus_operator:2", "C.positive_weight; formal operand 2", "implicit/explicit operand lambda", .scalar⟩,
  ⟨"C.call:plus_operator:3", "C.positive_weight; formal operand 3", "implicit/explicit operand kStart", .nat⟩,
  ⟨"C.call:plus_operator:4", "C.positive_weight; formal operand 4", "implicit/explicit operand weightPlus", .scalar⟩,
  ⟨"C.call:plus_operator:5", "C.positive_weight; formal operand 5", "implicit/explicit operand hatTplus", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:printed_eigen:1", "C.positive_weight; formal operand 1", "implicit/explicit operand hatA", (.digraph .gate0)⟩,
  ⟨"C.call:printed_eigen:2", "C.positive_weight; formal operand 2", "implicit/explicit operand hatTplusAtRoot", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:printed_eigen:3", "C.positive_weight; formal operand 3", "implicit/explicit operand vn0", (.eigenweight .gate0)⟩,
  ⟨"C.call:printed_eigen:4", "C.positive_weight; formal operand 4", "implicit/explicit operand lambdaN", .scalar⟩,
  ⟨"C.call:printed_eigen:5", "C.positive_weight; formal operand 5", "implicit/explicit operand lambdaNpow", .scalar⟩,
  ⟨"C.call:printed_eigen:6", "C.positive_weight; formal operand 6", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:reduced_primitive:1", "C.reduced_perron; formal operand 1", "implicit/explicit operand hatA", (.digraph .gate0)⟩,
  ⟨"C.call:reduced_primitive:2", "C.reduced_perron; formal operand 2", "implicit/explicit operand hatTplus", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:reduced_primitive:3", "C.reduced_perron; formal operand 3", "implicit/explicit operand lambda", .scalar⟩,
  ⟨"C.call:perron_reduced:1", "C.reduced_perron; formal operand 1", "implicit/explicit operand hatA", (.digraph .gate0)⟩,
  ⟨"C.call:perron_reduced:2", "C.reduced_perron; formal operand 2", "implicit/explicit operand lambda", .scalar⟩,
  ⟨"C.call:perron_reduced:3", "C.reduced_perron; formal operand 3", "implicit/explicit operand hatTplus", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:perron_reduced:4", "C.reduced_perron; formal operand 4", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:perron_reduced:5", "C.reduced_perron; formal operand 5", "implicit/explicit operand hatVplus", .eigenweightFamily⟩,
  ⟨"C.call:C1_statement:1", "C.statement; formal operand 1", "implicit/explicit operand A", (.digraph .graphBase)⟩,
  ⟨"C.call:C1_statement:2", "C.statement; formal operand 2", "implicit/explicit operand E", (.vertexSet .gate)⟩,
  ⟨"C.call:C1_statement:3", "C.statement; formal operand 3", "implicit/explicit operand N", .nat⟩,
  ⟨"C.call:C1_statement:4", "C.statement; formal operand 4", "implicit/explicit operand An", (.digraph .graphClone)⟩,
  ⟨"C.call:C1_statement:5", "C.statement; formal operand 5", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:C1_statement:6", "C.statement; formal operand 6", "implicit/explicit operand lambdaN", .scalar⟩,
  ⟨"C.call:C1_statement:7", "C.statement; formal operand 7", "implicit/explicit operand vn0", (.eigenweight .gate0)⟩,
  ⟨"C.call:C1_statement:8", "C.statement; formal operand 8", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:C1_statement:9", "C.statement; formal operand 9", "implicit/explicit operand hatVplus", .eigenweightFamily⟩,
  ⟨"C.call:C1_statement:10", "C.statement; formal operand 10", "implicit/explicit operand hAtRoot", .scalar⟩,
  ⟨"C.call:C1_statement:11", "C.statement; formal operand 11", "implicit/explicit operand lambdaNpow", .scalar⟩,
  ⟨"C.call:C1_statement:12", "C.statement; formal operand 12", "implicit/explicit operand hatVAtRoot", (.eigenweight .gate0)⟩,
  ⟨"C.call:C1_statement:13", "C.statement; formal operand 13", "implicit/explicit operand hAtOne", .scalar⟩,
  ⟨"C.call:C1_statement:14", "C.statement; formal operand 14", "implicit/explicit operand hatVOne", (.eigenweight .gate0)⟩,
  ⟨"C.call:bounds_declared:1", "C.bounds; formal operand 1", "implicit/explicit operand hatTplus", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:bounds_declared:2", "C.bounds; formal operand 2", "implicit/explicit operand hatTOne", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:bounds_declared:3", "C.bounds; formal operand 3", "implicit/explicit operand scaledTOne", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:bounds_declared:4", "C.bounds; formal operand 4", "implicit/explicit operand lambda", .scalar⟩,
  ⟨"C.call:bounds_declared:5", "C.bounds; formal operand 5", "implicit/explicit operand N", .nat⟩,
  ⟨"C.call:bounds_declared:6", "C.bounds; formal operand 6", "implicit/explicit operand lambdaPowN", .scalar⟩,
  ⟨"C.call:entropy_declared:1", "C.bounds; formal operand 1", "implicit/explicit operand A", (.digraph .graphBase)⟩,
  ⟨"C.call:entropy_declared:2", "C.bounds; formal operand 2", "implicit/explicit operand E", (.vertexSet .gate)⟩,
  ⟨"C.call:entropy_declared:3", "C.bounds; formal operand 3", "implicit/explicit operand hatTOne", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:entropy_declared:4", "C.bounds; formal operand 4", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:entropy_declared:5", "C.bounds; formal operand 5", "implicit/explicit operand hAtOne", .scalar⟩,
  ⟨"C.call:lower_at_small_t:1", "occ:04FB09599F251BD4FD8A26BF; formal operand 1", "implicit/explicit operand matrix", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:lower_at_small_t:2", "occ:04FB09599F251BD4FD8A26BF; formal operand 2", "implicit/explicit operand oneMatrix", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:lower_at_small_t:3", "occ:04FB09599F251BD4FD8A26BF; formal operand 3", "implicit/explicit operand scaled", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:lower_at_small_t:4", "occ:04FB09599F251BD4FD8A26BF; formal operand 4", "implicit/explicit operand t", .scalar⟩,
  ⟨"C.call:lower_at_small_t:5", "occ:04FB09599F251BD4FD8A26BF; formal operand 5", "implicit/explicit operand bound", .nat⟩,
  ⟨"C.call:lower_at_small_t:6", "occ:04FB09599F251BD4FD8A26BF; formal operand 6", "implicit/explicit operand power", .scalar⟩,
  ⟨"C.call:entropy_at_small_t:1", "occ:3410A23740633B04AE0890C0; formal operand 1", "implicit/explicit operand graph", (.digraph .graphBase)⟩,
  ⟨"C.call:entropy_at_small_t:2", "occ:3410A23740633B04AE0890C0; formal operand 2", "implicit/explicit operand gate", (.vertexSet .gate)⟩,
  ⟨"C.call:entropy_at_small_t:3", "occ:3410A23740633B04AE0890C0; formal operand 3", "implicit/explicit operand oneMatrix", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:entropy_at_small_t:4", "occ:3410A23740633B04AE0890C0; formal operand 4", "implicit/explicit operand h", .realFunction⟩,
  ⟨"C.call:entropy_at_small_t:5", "occ:3410A23740633B04AE0890C0; formal operand 5", "implicit/explicit operand oneValue", .scalar⟩,
  ⟨"C.call:upper_at_large_t:1", "occ:F5265A92A06A685FF7E6E7B7; formal operand 1", "implicit/explicit operand matrix", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:upper_at_large_t:2", "occ:F5265A92A06A685FF7E6E7B7; formal operand 2", "implicit/explicit operand oneMatrix", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:upper_at_large_t:3", "occ:F5265A92A06A685FF7E6E7B7; formal operand 3", "implicit/explicit operand scaled", (.columnOperator .gate0 .gate0)⟩,
  ⟨"C.call:upper_at_large_t:4", "occ:F5265A92A06A685FF7E6E7B7; formal operand 4", "implicit/explicit operand t", .scalar⟩,
  ⟨"C.call:upper_at_large_t:5", "occ:F5265A92A06A685FF7E6E7B7; formal operand 5", "implicit/explicit operand bound", .nat⟩,
  ⟨"C.call:upper_at_large_t:6", "occ:F5265A92A06A685FF7E6E7B7; formal operand 6", "implicit/explicit operand power", .scalar⟩,
  ⟨"C.call:exclude_small_large:1", "C.exclusion; formal operand 1", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:exclude_small_large:2", "C.exclusion; formal operand 2", "implicit/explicit operand hTrial", .scalar⟩,
  ⟨"C.call:exclude_small_large:3", "C.exclusion; formal operand 3", "implicit/explicit operand hAtOne", .scalar⟩,
  ⟨"C.call:exclude_small_large:4", "C.exclusion; formal operand 4", "implicit/explicit operand lambda", .scalar⟩,
  ⟨"C.call:exclude_small_large:5", "C.exclusion; formal operand 5", "implicit/explicit operand N", .nat⟩,
  ⟨"C.call:exclude_small_large:6", "C.exclusion; formal operand 6", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:exclude_small_large:7", "C.exclusion; formal operand 7", "implicit/explicit operand lambdaPowN", .scalar⟩,
  ⟨"C.call:exclude_small_large:8", "C.exclusion; formal operand 8", "implicit/explicit operand lambdaPowNn", .scalar⟩,
  ⟨"C.call:exclude_small_large:9", "C.exclusion; formal operand 9", "implicit/explicit operand hOneTimesPow", .scalar⟩,
  ⟨"C.call:exclude_small_large:10", "C.exclusion; formal operand 10", "implicit/explicit operand largeN", .nat⟩,
  ⟨"C.call:C2_unique_equation:1", "occ:1B36880E1D423F526CB8D748; formal operand 1", "implicit/explicit operand h", .realFunction⟩,
  ⟨"C.call:C2_unique_equation:2", "occ:1B36880E1D423F526CB8D748; formal operand 2", "implicit/explicit operand t", .scalar⟩,
  ⟨"C.call:C2_unique_equation:3", "occ:1B36880E1D423F526CB8D748; formal operand 3", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:unique_abstract_root:1", "C.unique; formal operand 1", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:unique_abstract_root:2", "C.unique; formal operand 2", "implicit/explicit operand lambda", .scalar⟩,
  ⟨"C.call:unique_abstract_root:3", "C.unique; formal operand 3", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:unique_abstract_root:4", "C.unique; formal operand 4", "implicit/explicit operand derPow", .scalar⟩,
  ⟨"C.call:unique_abstract_root:5", "C.unique; formal operand 5", "implicit/explicit operand derH", .scalar⟩,
  ⟨"C.call:unique_abstract_root:6", "C.unique; formal operand 6", "implicit/explicit operand largeN", .nat⟩,
  ⟨"C.call:unique_abstract_root:7", "C.unique; formal operand 7", "implicit/explicit operand abstractRoot", .scalar⟩,
  ⟨"C.call:C2_log_equation:1", "occ:A534359768514E4EF4644B1A; formal operand 1", "implicit/explicit operand h", .realFunction⟩,
  ⟨"C.call:C2_log_equation:2", "occ:A534359768514E4EF4644B1A; formal operand 2", "implicit/explicit operand t", .scalar⟩,
  ⟨"C.call:C2_log_equation:3", "occ:A534359768514E4EF4644B1A; formal operand 3", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:log_recast:1", "C.log; formal operand 1", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:log_recast:2", "C.log; formal operand 2", "implicit/explicit operand lambdaLog", .scalar⟩,
  ⟨"C.call:log_recast:3", "C.log; formal operand 3", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:log_recast:4", "C.log; formal operand 4", "implicit/explicit operand alphaN", .scalar⟩,
  ⟨"C.call:log_recast:5", "C.log; formal operand 5", "implicit/explicit operand hLog", .scalar⟩,
  ⟨"C.call:log_recast:6", "C.log; formal operand 6", "implicit/explicit operand logH", .scalar⟩,
  ⟨"C.call:log_recast:7", "C.log; formal operand 7", "implicit/explicit operand logLambda", .scalar⟩,
  ⟨"C.call:log_recast:8", "C.log; formal operand 8", "implicit/explicit operand alphaLogH", .scalar⟩,
  ⟨"C.call:C6_ift_relation:1", "occ:8CC0F3ECB988B813838937E2; formal operand 1", "implicit/explicit operand h", .realFunction⟩,
  ⟨"C.call:C6_ift_relation:2", "occ:8CC0F3ECB988B813838937E2; formal operand 2", "implicit/explicit operand a", .scalar⟩,
  ⟨"C.call:C6_ift_relation:3", "occ:8CC0F3ECB988B813838937E2; formal operand 3", "implicit/explicit operand t", .scalar⟩,
  ⟨"C.call:ift:1", "C.ift; formal operand 1", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:ift:2", "C.ift; formal operand 2", "implicit/explicit operand alpha", .scalar⟩,
  ⟨"C.call:ift:3", "C.ift; formal operand 3", "implicit/explicit operand lambdaLog", .scalar⟩,
  ⟨"C.call:ift:4", "C.ift; formal operand 4", "implicit/explicit operand g", .realPairFunction⟩,
  ⟨"C.call:ift:5", "C.ift; formal operand 5", "implicit/explicit operand g01", .scalar⟩,
  ⟨"C.call:ift:6", "C.ift; formal operand 6", "implicit/explicit operand dAlphaG", .scalar⟩,
  ⟨"C.call:ift:7", "C.ift; formal operand 7", "implicit/explicit operand dLambdaG", .scalar⟩,
  ⟨"C.call:ift:8", "C.ift; formal operand 8", "implicit/explicit operand logH1", .scalar⟩,
  ⟨"C.call:ift:9", "C.ift; formal operand 9", "implicit/explicit operand lambdaBranch", .realFunction⟩,
  ⟨"C.call:ift:10", "C.ift; formal operand 10", "implicit/explicit operand lambdaBranchVal", .scalar⟩,
  ⟨"C.call:ift:11", "C.ift; formal operand 11", "implicit/explicit operand lambdaBranchZero", .scalar⟩,
  ⟨"C.call:ift:12", "C.ift; formal operand 12", "implicit/explicit operand lambdaBranchDer", .scalar⟩,
  ⟨"C.call:asymptotic_abstract:1", "C.conclusion; formal operand 1", "implicit/explicit operand lambdaBranch", .realFunction⟩,
  ⟨"C.call:asymptotic_abstract:2", "C.conclusion; formal operand 2", "implicit/explicit operand abstractRoot", .scalar⟩,
  ⟨"C.call:asymptotic_abstract:3", "C.conclusion; formal operand 3", "implicit/explicit operand alphaN", .scalar⟩,
  ⟨"C.call:asymptotic_abstract:4", "C.conclusion; formal operand 4", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:asymptotic_abstract:5", "C.conclusion; formal operand 5", "implicit/explicit operand abstractRootMinus1", .scalar⟩,
  ⟨"C.call:asymptotic_abstract:6", "C.conclusion; formal operand 6", "implicit/explicit operand asymptoticRhs", .scalar⟩,
  ⟨"C.call:asymptotic_abstract:7", "C.conclusion; formal operand 7", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:asymptotic_abstract:8", "C.conclusion; formal operand 8", "implicit/explicit operand hAtOne", .scalar⟩,
  ⟨"C.call:asymptotic_printed:1", "C.conclusion; formal operand 1", "implicit/explicit operand lambdaN", .scalar⟩,
  ⟨"C.call:asymptotic_printed:2", "C.conclusion; formal operand 2", "implicit/explicit operand actualRootMinus1", .scalar⟩,
  ⟨"C.call:asymptotic_printed:3", "C.conclusion; formal operand 3", "implicit/explicit operand abstractRoot", .scalar⟩,
  ⟨"C.call:asymptotic_printed:4", "C.conclusion; formal operand 4", "implicit/explicit operand asymptoticRhs", .scalar⟩,
  ⟨"C.call:asymptotic_printed:5", "C.conclusion; formal operand 5", "implicit/explicit operand hPlus", .realFunction⟩,
  ⟨"C.call:asymptotic_printed:6", "C.conclusion; formal operand 6", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:archived_refutation:1", "C.conclusion; formal operand 1", "implicit/explicit operand counterGraph", (.digraph .graphBase)⟩,
  ⟨"C.call:archived_refutation:2", "C.conclusion; formal operand 2", "implicit/explicit operand counterE", (.vertexSet .gate)⟩,
  ⟨"C.call:archived_refutation:3", "C.conclusion; formal operand 3", "implicit/explicit operand counterClone", (.digraph .graphClone)⟩,
  ⟨"C.call:archived_refutation:4", "C.conclusion; formal operand 4", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:archived_refutation:5", "C.conclusion; formal operand 5", "implicit/explicit operand counterRoot", .scalar⟩,
  ⟨"C.call:archived_refutation:6", "C.conclusion; formal operand 6", "implicit/explicit operand counterPlus", .scalar⟩,
  ⟨"C.call:archived_refutation:7", "C.conclusion; formal operand 7", "implicit/explicit operand counterPow", .scalar⟩,
  ⟨"C.call:archived_correction:1", "C.conclusion; formal operand 1", "implicit/explicit operand A", (.digraph .graphBase)⟩,
  ⟨"C.call:archived_correction:2", "C.conclusion; formal operand 2", "implicit/explicit operand V", (.vertexSet .graphBase)⟩,
  ⟨"C.call:archived_correction:3", "C.conclusion; formal operand 3", "implicit/explicit operand E", (.vertexSet .gate)⟩,
  ⟨"C.call:archived_correction:4", "C.conclusion; formal operand 4", "implicit/explicit operand outside", (.vertexSet .active)⟩,
  ⟨"C.call:archived_correction:5", "C.conclusion; formal operand 5", "implicit/explicit operand N", .nat⟩,
  ⟨"C.call:archived_correction:6", "C.conclusion; formal operand 6", "implicit/explicit operand n", .nat⟩,
  ⟨"C.call:archived_correction:7", "C.conclusion; formal operand 7", "implicit/explicit operand An", (.digraph .graphClone)⟩,
  ⟨"C.call:archived_correction:8", "C.conclusion; formal operand 8", "implicit/explicit operand Tn", (.columnOperator .graphClone .graphClone)⟩,
  ⟨"C.call:archived_correction:9", "C.conclusion; formal operand 9", "implicit/explicit operand rowClone", (.rowSourceOperator .graphClone .graphClone)⟩,
  ⟨"C.call:archived_correction:10", "C.conclusion; formal operand 10", "implicit/explicit operand Q", (.rowSourceOperator .active .active)⟩,
  ⟨"C.call:archived_correction:11", "C.conclusion; formal operand 11", "implicit/explicit operand C", (.rowSourceOperator .active .gate)⟩,
  ⟨"C.call:archived_correction:12", "C.conclusion; formal operand 12", "implicit/explicit operand D", (.rowSourceOperator .gate .active)⟩,
  ⟨"C.call:archived_correction:13", "C.conclusion; formal operand 13", "implicit/explicit operand returnK", .nat⟩,
  ⟨"C.call:archived_correction:14", "C.conclusion; formal operand 14", "implicit/explicit operand returnBlocks", .returnMatrixFamily⟩,
  ⟨"C.call:archived_correction:15", "C.conclusion; formal operand 15", "implicit/explicit operand H", .rowOperatorFamily⟩,
  ⟨"C.call:archived_correction:16", "C.conclusion; formal operand 16", "implicit/explicit operand HAtRoot", (.rowSourceOperator .gate .gate)⟩,
  ⟨"C.call:archived_correction:17", "C.conclusion; formal operand 17", "implicit/explicit operand HOne", (.rowSourceOperator .gate .gate)⟩,
  ⟨"C.call:archived_correction:18", "C.conclusion; formal operand 18", "implicit/explicit operand rhoHAtRoot", .scalar⟩,
  ⟨"C.call:archived_correction:19", "C.conclusion; formal operand 19", "implicit/explicit operand rhoR", .scalar⟩,
  ⟨"C.call:archived_correction:20", "C.conclusion; formal operand 20", "implicit/explicit operand HColAtRoot", (.columnOperator .gate .gate)⟩,
  ⟨"C.call:archived_correction:21", "C.conclusion; formal operand 21", "implicit/explicit operand lambdaN", .scalar⟩,
  ⟨"C.call:archived_correction:22", "C.conclusion; formal operand 22", "implicit/explicit operand lambdaNpow", .scalar⟩,
  ⟨"C.call:archived_correction:23", "C.conclusion; formal operand 23", "implicit/explicit operand p", (.eigenweight .graphClone)⟩,
  ⟨"C.call:archived_correction:24", "C.conclusion; formal operand 24", "implicit/explicit operand q", (.eigenweight .graphClone)⟩,
  ⟨"C.call:archived_correction:25", "C.conclusion; formal operand 25", "implicit/explicit operand p0", (.eigenweight .gate0)⟩,
  ⟨"C.call:archived_correction:26", "C.conclusion; formal operand 26", "implicit/explicit operand q0", (.eigenweight .gate0)⟩,
  ⟨"C.call:archived_correction:27", "C.conclusion; formal operand 27", "implicit/explicit operand pGate", (.eigenweight .gate)⟩,
  ⟨"C.call:archived_correction:28", "C.conclusion; formal operand 28", "implicit/explicit operand qGate", (.eigenweight .gate)⟩,
  ⟨"C.call:archived_correction:29", "C.conclusion; formal operand 29", "implicit/explicit operand pLimit", (.eigenweight .gate)⟩,
  ⟨"C.call:archived_correction:30", "C.conclusion; formal operand 30", "implicit/explicit operand qLimit", (.eigenweight .gate)⟩
]

def cloneSymbolBindings : List SymbolBinding := [
  ⟨"C.cross:1.1", "A"⟩,
  ⟨"C.cross:2.1", "V"⟩,
  ⟨"C.cross:3.1", "E"⟩,
  ⟨"C.cross:3.2", "V"⟩,
  ⟨"C.cross:4.1", "E"⟩,
  ⟨"C.cross:5.1", "A"⟩,
  ⟨"C.cross:6.1", "N"⟩,
  ⟨"C.cross:7.1", "A"⟩,
  ⟨"C.cross:8.1", "Nminus1"⟩,
  ⟨"C.cross:8.2", "N"⟩,
  ⟨"C.cross:9.1", "E"⟩,
  ⟨"C.cross:10.1", "E"⟩,
  ⟨"C.cross:11.1", "A"⟩,
  ⟨"C.cross:11.2", "E"⟩,
  ⟨"C.cross:11.3", "N"⟩,
  ⟨"C.clone:1.1", "E"⟩,
  ⟨"C.clone:2.1", "E"⟩,
  ⟨"C.clone:3.1", "E"⟩,
  ⟨"C.clone:4.1", "nPlus1"⟩,
  ⟨"C.clone:4.2", "n"⟩,
  ⟨"C.clone:5.1", "layers"⟩,
  ⟨"C.clone:5.2", "E0"⟩,
  ⟨"C.clone:5.3", "En"⟩,
  ⟨"C.clone:5.4", "n"⟩,
  ⟨"C.clone:6.1", "E"⟩,
  ⟨"C.clone:7.1", "E"⟩,
  ⟨"C.clone:8.1", "E0"⟩,
  ⟨"C.clone:9.1", "E"⟩,
  ⟨"C.clone:10.1", "En"⟩,
  ⟨"C.clone:10.2", "n"⟩,
  ⟨"C.clone:11.1", "Ek"⟩,
  ⟨"C.clone:11.2", "k"⟩,
  ⟨"C.clone:12.1", "k"⟩,
  ⟨"C.clone:12.2", "n"⟩,
  ⟨"C.clone:13.1", "EkNext"⟩,
  ⟨"C.clone:13.2", "kPlus1"⟩,
  ⟨"C.clone:13.3", "k"⟩,
  ⟨"C.clone:14.1", "An"⟩,
  ⟨"C.clone:14.2", "n"⟩,
  ⟨"C.clone:15.1", "A0"⟩,
  ⟨"C.clone:15.2", "A"⟩,
  ⟨"C.clone:16.1", "Vn"⟩,
  ⟨"C.clone:16.2", "n"⟩,
  ⟨"C.clone:17.1", "An"⟩,
  ⟨"C.clone:17.2", "n"⟩,
  ⟨"C.perron:1.1", "T"⟩,
  ⟨"C.perron:1.2", "RV"⟩,
  ⟨"C.perron:1.3", "V"⟩,
  ⟨"C.perron:1.4", "RV"⟩,
  ⟨"C.perron:1.5", "V"⟩,
  ⟨"C.perron:2.1", "A"⟩,
  ⟨"C.perron:3.1", "Tn"⟩,
  ⟨"C.perron:3.2", "n"⟩,
  ⟨"C.perron:4.1", "An"⟩,
  ⟨"C.perron:4.2", "n"⟩,
  ⟨"C.perron:5.1", "A"⟩,
  ⟨"C.perron:6.1", "T0"⟩,
  ⟨"C.perron:6.2", "T"⟩,
  ⟨"C.perron:7.1", "Tn"⟩,
  ⟨"C.perron:7.2", "n"⟩,
  ⟨"C.perron:8.1", "n"⟩,
  ⟨"C.perron:9.1", "lambdaN"⟩,
  ⟨"C.perron:9.2", "n"⟩,
  ⟨"C.perron:10.1", "vn"⟩,
  ⟨"C.perron:10.2", "n"⟩,
  ⟨"C.perron:11.1", "Tn"⟩,
  ⟨"C.perron:11.2", "n"⟩,
  ⟨"C.perron:12.1", "vn"⟩,
  ⟨"C.perron:12.2", "n"⟩,
  ⟨"C.perron:12.3", "RVn"⟩,
  ⟨"C.perron:12.4", "Vn"⟩,
  ⟨"C.perron:12.5", "n"⟩,
  ⟨"C.chain:1.1", "x0"⟩,
  ⟨"C.chain:1.2", "E0"⟩,
  ⟨"C.chain:2.1", "yk"⟩,
  ⟨"C.chain:3.1", "x0"⟩,
  ⟨"C.chain:4.1", "Ek"⟩,
  ⟨"C.chain:4.2", "k"⟩,
  ⟨"C.chain:5.1", "k"⟩,
  ⟨"C.chain:5.2", "n"⟩,
  ⟨"C.chain:6.1", "weightY"⟩,
  ⟨"C.chain:6.2", "vn"⟩,
  ⟨"C.chain:6.3", "n"⟩,
  ⟨"C.chain:6.4", "yk"⟩,
  ⟨"C.chain:6.5", "powerPrinted"⟩,
  ⟨"C.chain:6.6", "lambdaPrinted"⟩,
  ⟨"C.chain:6.7", "k"⟩,
  ⟨"C.chain:6.8", "printedProduct"⟩,
  ⟨"C.chain:6.9", "weightY"⟩,
  ⟨"C.chain:6.10", "vn"⟩,
  ⟨"C.chain:6.11", "n"⟩,
  ⟨"C.chain:6.12", "yk"⟩,
  ⟨"C.start_layer:1.1", "n"⟩,
  ⟨"C.start_layer:1.2", "N"⟩,
  ⟨"C.start_layer:2.1", "n"⟩,
  ⟨"C.start_layer:3.1", "An"⟩,
  ⟨"C.start_layer:3.2", "n"⟩,
  ⟨"C.start_layer:4.1", "E0"⟩,
  ⟨"C.start_layer:5.1", "EkStart"⟩,
  ⟨"C.start_layer:5.2", "kStart"⟩,
  ⟨"C.start_layer:6.1", "kStart"⟩,
  ⟨"C.start_layer:6.2", "N"⟩,
  ⟨"C.reduced:1.1", "hatAn"⟩,
  ⟨"C.reduced:1.2", "n"⟩,
  ⟨"C.reduced:2.1", "E0"⟩,
  ⟨"C.reduced:2.2", "An"⟩,
  ⟨"C.reduced:2.3", "n"⟩,
  ⟨"C.reduced:3.1", "n"⟩,
  ⟨"C.reduced:4.1", "xStart"⟩,
  ⟨"C.reduced:4.2", "EkStart"⟩,
  ⟨"C.reduced:4.3", "kStart"⟩,
  ⟨"C.reduced:5.1", "yEnd"⟩,
  ⟨"C.reduced:5.2", "E0"⟩,
  ⟨"C.reduced:6.1", "An"⟩,
  ⟨"C.reduced:6.2", "n"⟩,
  ⟨"C.reduced:7.1", "xPrime"⟩,
  ⟨"C.reduced:8.1", "yEnd"⟩,
  ⟨"C.reduced:9.1", "xStart"⟩,
  ⟨"C.reduced:10.1", "xPrime"⟩,
  ⟨"C.reduced:10.2", "E0"⟩,
  ⟨"C.reduced:11.1", "kStart"⟩,
  ⟨"C.reduced:12.1", "hatAn"⟩,
  ⟨"C.reduced:12.2", "n"⟩,
  ⟨"C.reduced:13.1", "E0"⟩,
  ⟨"C.stable:1.1", "hatAn"⟩,
  ⟨"C.stable:1.2", "n"⟩,
  ⟨"C.stable:2.1", "n"⟩,
  ⟨"C.stable:3.1", "n"⟩,
  ⟨"C.stable:3.2", "N"⟩,
  ⟨"C.stable:4.1", "E0"⟩,
  ⟨"C.stable:4.2", "An"⟩,
  ⟨"C.stable:4.3", "n"⟩,
  ⟨"C.stable:5.1", "hatA"⟩,
  ⟨"C.stable:5.2", "hatAn"⟩,
  ⟨"C.stable:5.3", "n"⟩,
  ⟨"C.stable:6.1", "n"⟩,
  ⟨"C.stable:6.2", "N"⟩,
  ⟨"C.positive_weight:1.1", "lambda"⟩,
  ⟨"C.positive_weight:2.1", "hatTplus"⟩,
  ⟨"C.positive_weight:2.2", "lambda"⟩,
  ⟨"C.positive_weight:3.1", "hatA"⟩,
  ⟨"C.positive_weight:4.1", "weightPlus"⟩,
  ⟨"C.positive_weight:4.2", "lambda"⟩,
  ⟨"C.positive_weight:4.3", "kStart"⟩,
  ⟨"C.positive_weight:5.1", "kStart"⟩,
  ⟨"C.positive_weight:6.1", "vn0"⟩,
  ⟨"C.positive_weight:6.2", "vn"⟩,
  ⟨"C.positive_weight:6.3", "n"⟩,
  ⟨"C.positive_weight:6.4", "E0"⟩,
  ⟨"C.positive_weight:7.1", "hatTplusAtRoot"⟩,
  ⟨"C.positive_weight:7.2", "lambdaN"⟩,
  ⟨"C.positive_weight:7.3", "n"⟩,
  ⟨"C.positive_weight:8.1", "lambdaNpow"⟩,
  ⟨"C.positive_weight:8.2", "lambdaN"⟩,
  ⟨"C.positive_weight:8.3", "n"⟩,
  ⟨"C.positive_weight:8.4", "n"⟩,
  ⟨"C.reduced_perron:1.1", "lambda"⟩,
  ⟨"C.reduced_perron:2.1", "hatTplus"⟩,
  ⟨"C.reduced_perron:2.2", "lambda"⟩,
  ⟨"C.reduced_perron:3.1", "hTrial"⟩,
  ⟨"C.reduced_perron:3.2", "hPlus"⟩,
  ⟨"C.reduced_perron:3.3", "lambda"⟩,
  ⟨"C.reduced_perron:4.1", "hatTplus"⟩,
  ⟨"C.reduced_perron:4.2", "lambda"⟩,
  ⟨"C.reduced_perron:5.1", "hatVplus"⟩,
  ⟨"C.reduced_perron:5.2", "lambda"⟩,
  ⟨"C.statement:1.1", "n"⟩,
  ⟨"C.statement:2.1", "lambdaN"⟩,
  ⟨"C.statement:2.2", "n"⟩,
  ⟨"C.statement:3.1", "lambda"⟩,
  ⟨"C.statement:4.1", "hTrial"⟩,
  ⟨"C.statement:4.2", "hPlus"⟩,
  ⟨"C.statement:4.3", "lambda"⟩,
  ⟨"C.statement:4.4", "lambdaPowNn"⟩,
  ⟨"C.statement:4.5", "lambda"⟩,
  ⟨"C.statement:4.6", "n"⟩,
  ⟨"C.statement:5.1", "vn0"⟩,
  ⟨"C.statement:5.2", "vn"⟩,
  ⟨"C.statement:5.3", "n"⟩,
  ⟨"C.statement:5.4", "E0"⟩,
  ⟨"C.statement:5.5", "hatVAtRoot"⟩,
  ⟨"C.statement:5.6", "hatVplus"⟩,
  ⟨"C.statement:5.7", "lambdaN"⟩,
  ⟨"C.statement:5.8", "n"⟩,
  ⟨"C.statement:6.1", "lambdaN"⟩,
  ⟨"C.statement:6.2", "n"⟩,
  ⟨"C.statement:7.1", "lambdaNpow"⟩,
  ⟨"C.statement:7.2", "lambdaN"⟩,
  ⟨"C.statement:7.3", "n"⟩,
  ⟨"C.statement:7.4", "n"⟩,
  ⟨"C.statement:7.5", "hAtOne"⟩,
  ⟨"C.statement:7.6", "hPlus"⟩,
  ⟨"C.statement:8.1", "n"⟩,
  ⟨"C.statement:9.1", "vn0"⟩,
  ⟨"C.statement:9.2", "vn"⟩,
  ⟨"C.statement:9.3", "n"⟩,
  ⟨"C.statement:9.4", "E0"⟩,
  ⟨"C.statement:9.5", "hatVOne"⟩,
  ⟨"C.statement:9.6", "hatVplus"⟩,
  ⟨"C.bounds:1.1", "hatTplus"⟩,
  ⟨"C.bounds:1.2", "lambda"⟩,
  ⟨"C.bounds:1.3", "lambdaPowN"⟩,
  ⟨"C.bounds:1.4", "lambda"⟩,
  ⟨"C.bounds:1.5", "N"⟩,
  ⟨"C.bounds:1.6", "hatTOne"⟩,
  ⟨"C.bounds:2.1", "lambda"⟩,
  ⟨"C.bounds:3.1", "hatTplus"⟩,
  ⟨"C.bounds:3.2", "lambda"⟩,
  ⟨"C.bounds:3.3", "lambdaPowN"⟩,
  ⟨"C.bounds:3.4", "lambda"⟩,
  ⟨"C.bounds:3.5", "N"⟩,
  ⟨"C.bounds:3.6", "hatTOne"⟩,
  ⟨"C.bounds:4.1", "lambda"⟩,
  ⟨"C.bounds:5.1", "hAtOne"⟩,
  ⟨"C.bounds:5.2", "hPlus"⟩,
  ⟨"C.bounds:6.1", "hatTOne"⟩,
  ⟨"C.exclusion:1.1", "hTrial"⟩,
  ⟨"C.exclusion:1.2", "hPlus"⟩,
  ⟨"C.exclusion:1.3", "lambda"⟩,
  ⟨"C.exclusion:1.4", "lambdaPowN"⟩,
  ⟨"C.exclusion:1.5", "lambda"⟩,
  ⟨"C.exclusion:1.6", "N"⟩,
  ⟨"C.exclusion:1.7", "lambdaPowNn"⟩,
  ⟨"C.exclusion:1.8", "lambda"⟩,
  ⟨"C.exclusion:1.9", "n"⟩,
  ⟨"C.exclusion:2.1", "lambda"⟩,
  ⟨"C.exclusion:3.1", "n"⟩,
  ⟨"C.exclusion:3.2", "N"⟩,
  ⟨"C.exclusion:4.1", "hTrial"⟩,
  ⟨"C.exclusion:4.2", "hPlus"⟩,
  ⟨"C.exclusion:4.3", "lambda"⟩,
  ⟨"C.exclusion:4.4", "hOneTimesPow"⟩,
  ⟨"C.exclusion:4.5", "hAtOne"⟩,
  ⟨"C.exclusion:4.6", "hPlus"⟩,
  ⟨"C.exclusion:4.7", "lambdaPowN"⟩,
  ⟨"C.exclusion:4.8", "lambda"⟩,
  ⟨"C.exclusion:4.9", "N"⟩,
  ⟨"C.exclusion:4.10", "lambdaPowNn"⟩,
  ⟨"C.exclusion:4.11", "lambda"⟩,
  ⟨"C.exclusion:4.12", "n"⟩,
  ⟨"C.exclusion:5.1", "lambda"⟩,
  ⟨"C.exclusion:6.1", "n"⟩,
  ⟨"C.unique:1.1", "n"⟩,
  ⟨"C.unique:2.1", "derPow"⟩,
  ⟨"C.unique:2.2", "lambda"⟩,
  ⟨"C.unique:2.3", "lambdaPowNn"⟩,
  ⟨"C.unique:2.4", "n"⟩,
  ⟨"C.unique:3.1", "lambda"⟩,
  ⟨"C.unique:4.1", "derH"⟩,
  ⟨"C.unique:4.2", "hPlus"⟩,
  ⟨"C.unique:4.3", "lambda"⟩,
  ⟨"C.unique:5.1", "abstractRoot"⟩,
  ⟨"C.unique:6.1", "abstractRoot"⟩,
  ⟨"C.log:1.1", "alphaN"⟩,
  ⟨"C.log:1.2", "n"⟩,
  ⟨"C.log:2.1", "alphaLogH"⟩,
  ⟨"C.log:2.2", "alphaN"⟩,
  ⟨"C.log:2.3", "logH"⟩,
  ⟨"C.log:2.4", "hLog"⟩,
  ⟨"C.log:2.5", "hPlus"⟩,
  ⟨"C.log:2.6", "lambdaLog"⟩,
  ⟨"C.log:2.7", "logLambda"⟩,
  ⟨"C.log:2.8", "lambdaLog"⟩,
  ⟨"C.ift:1.1", "g"⟩,
  ⟨"C.ift:1.2", "alpha"⟩,
  ⟨"C.ift:1.3", "lambdaLog"⟩,
  ⟨"C.ift:1.4", "alpha"⟩,
  ⟨"C.ift:1.5", "logH"⟩,
  ⟨"C.ift:1.6", "hPlus"⟩,
  ⟨"C.ift:1.7", "lambdaLog"⟩,
  ⟨"C.ift:1.8", "logLambda"⟩,
  ⟨"C.ift:1.9", "lambdaLog"⟩,
  ⟨"C.ift:2.1", "g01"⟩,
  ⟨"C.ift:2.2", "g"⟩,
  ⟨"C.ift:3.1", "dAlphaG"⟩,
  ⟨"C.ift:3.2", "g"⟩,
  ⟨"C.ift:3.3", "alpha"⟩,
  ⟨"C.ift:3.4", "logH1"⟩,
  ⟨"C.ift:3.5", "hAtOne"⟩,
  ⟨"C.ift:3.6", "hPlus"⟩,
  ⟨"C.ift:4.1", "dLambdaG"⟩,
  ⟨"C.ift:4.2", "g"⟩,
  ⟨"C.ift:4.3", "lambdaLog"⟩,
  ⟨"C.ift:5.1", "lambdaBranchVal"⟩,
  ⟨"C.ift:5.2", "lambdaBranch"⟩,
  ⟨"C.ift:5.3", "alpha"⟩,
  ⟨"C.ift:6.1", "alpha"⟩,
  ⟨"C.ift:8.1", "lambdaBranchZero"⟩,
  ⟨"C.ift:8.2", "lambdaBranch"⟩,
  ⟨"C.ift:9.1", "lambdaBranchDer"⟩,
  ⟨"C.ift:9.2", "lambdaBranch"⟩,
  ⟨"C.ift:9.3", "logH1"⟩,
  ⟨"C.ift:9.4", "hAtOne"⟩,
  ⟨"C.ift:9.5", "hPlus"⟩,
  ⟨"C.conclusion:1.1", "actualRootMinus1"⟩,
  ⟨"C.conclusion:1.2", "lambdaN"⟩,
  ⟨"C.conclusion:1.3", "n"⟩,
  ⟨"C.conclusion:1.4", "asymptoticRhs"⟩,
  ⟨"C.conclusion:1.5", "logH1"⟩,
  ⟨"C.conclusion:1.6", "hAtOne"⟩,
  ⟨"C.conclusion:1.7", "hPlus"⟩,
  ⟨"C.conclusion:1.8", "n"⟩,
  ⟨"C.call:cross_section:1", "A"⟩,
  ⟨"C.call:cross_section:2", "V"⟩,
  ⟨"C.call:cross_section:3", "E"⟩,
  ⟨"C.call:cross_section:4", "N"⟩,
  ⟨"C.call:cross_section:5", "basePath"⟩,
  ⟨"C.call:cross_section:6", "baseEdge"⟩,
  ⟨"C.call:clone:1", "A"⟩,
  ⟨"C.call:clone:2", "E"⟩,
  ⟨"C.call:clone:3", "n"⟩,
  ⟨"C.call:clone:4", "nPlus1"⟩,
  ⟨"C.call:clone:5", "An"⟩,
  ⟨"C.call:clone:6", "Vn"⟩,
  ⟨"C.call:clone:7", "layers"⟩,
  ⟨"C.call:clone:8", "E0"⟩,
  ⟨"C.call:clone:9", "En"⟩,
  ⟨"C.call:clone:10", "Ek"⟩,
  ⟨"C.call:clone:11", "EkNext"⟩,
  ⟨"C.call:clone:12", "k"⟩,
  ⟨"C.call:clone:13", "gateVertex"⟩,
  ⟨"C.call:clone:14", "chainVertex"⟩,
  ⟨"C.call:clone:15", "chainNext"⟩,
  ⟨"C.call:clone:16", "A0"⟩,
  ⟨"C.call:perron:1", "A"⟩,
  ⟨"C.call:perron:2", "An"⟩,
  ⟨"C.call:perron:3", "V"⟩,
  ⟨"C.call:perron:4", "Vn"⟩,
  ⟨"C.call:perron:5", "RV"⟩,
  ⟨"C.call:perron:6", "RVn"⟩,
  ⟨"C.call:perron:7", "T"⟩,
  ⟨"C.call:perron:8", "Tn"⟩,
  ⟨"C.call:perron:9", "T0"⟩,
  ⟨"C.call:perron:10", "n"⟩,
  ⟨"C.call:perron:11", "lambdaN"⟩,
  ⟨"C.call:perron:12", "vn"⟩,
  ⟨"C.call:chain_printed:1", "vn"⟩,
  ⟨"C.call:chain_printed:2", "x0"⟩,
  ⟨"C.call:chain_printed:3", "yk"⟩,
  ⟨"C.call:chain_printed:4", "Ek"⟩,
  ⟨"C.call:chain_printed:5", "E0"⟩,
  ⟨"C.call:chain_printed:6", "n"⟩,
  ⟨"C.call:chain_printed:7", "k"⟩,
  ⟨"C.call:chain_printed:8", "lambdaPrinted"⟩,
  ⟨"C.call:chain_printed:9", "weightY"⟩,
  ⟨"C.call:chain_printed:10", "printedProduct"⟩,
  ⟨"C.call:chain_correction:1", "Tn"⟩,
  ⟨"C.call:chain_correction:2", "lambdaN"⟩,
  ⟨"C.call:chain_correction:3", "vn"⟩,
  ⟨"C.call:chain_correction:4", "x0"⟩,
  ⟨"C.call:chain_correction:5", "yk"⟩,
  ⟨"C.call:chain_correction:6", "k"⟩,
  ⟨"C.call:chain_correction:7", "weightY"⟩,
  ⟨"C.call:chain_correction:8", "weightX"⟩,
  ⟨"C.call:start_layer:1", "An"⟩,
  ⟨"C.call:start_layer:2", "E0"⟩,
  ⟨"C.call:start_layer:3", "n"⟩,
  ⟨"C.call:start_layer:4", "N"⟩,
  ⟨"C.call:start_layer:5", "longPath"⟩,
  ⟨"C.call:start_layer:6", "kStart"⟩,
  ⟨"C.call:start_layer:7", "EkStart"⟩,
  ⟨"C.call:start_layer:8", "xStart"⟩,
  ⟨"C.call:reduced_graph:1", "An"⟩,
  ⟨"C.call:reduced_graph:2", "E0"⟩,
  ⟨"C.call:reduced_graph:3", "n"⟩,
  ⟨"C.call:reduced_graph:4", "longPath"⟩,
  ⟨"C.call:reduced_graph:5", "xStart"⟩,
  ⟨"C.call:reduced_graph:6", "yEnd"⟩,
  ⟨"C.call:reduced_graph:7", "xPrime"⟩,
  ⟨"C.call:reduced_graph:8", "EkStart"⟩,
  ⟨"C.call:reduced_graph:9", "kStart"⟩,
  ⟨"C.call:reduced_graph:10", "edgeHat"⟩,
  ⟨"C.call:reduced_graph:11", "hatAn"⟩,
  ⟨"C.call:stable_reduced:1", "A"⟩,
  ⟨"C.call:stable_reduced:2", "E"⟩,
  ⟨"C.call:stable_reduced:3", "N"⟩,
  ⟨"C.call:stable_reduced:4", "n"⟩,
  ⟨"C.call:stable_reduced:5", "E0"⟩,
  ⟨"C.call:stable_reduced:6", "hatAn"⟩,
  ⟨"C.call:stable_reduced:7", "hatA"⟩,
  ⟨"C.call:plus_operator:1", "hatA"⟩,
  ⟨"C.call:plus_operator:2", "lambda"⟩,
  ⟨"C.call:plus_operator:3", "kStart"⟩,
  ⟨"C.call:plus_operator:4", "weightPlus"⟩,
  ⟨"C.call:plus_operator:5", "hatTplus"⟩,
  ⟨"C.call:printed_eigen:1", "hatA"⟩,
  ⟨"C.call:printed_eigen:2", "hatTplusAtRoot"⟩,
  ⟨"C.call:printed_eigen:3", "vn0"⟩,
  ⟨"C.call:printed_eigen:4", "lambdaN"⟩,
  ⟨"C.call:printed_eigen:5", "lambdaNpow"⟩,
  ⟨"C.call:printed_eigen:6", "n"⟩,
  ⟨"C.call:reduced_primitive:1", "hatA"⟩,
  ⟨"C.call:reduced_primitive:2", "hatTplus"⟩,
  ⟨"C.call:reduced_primitive:3", "lambda"⟩,
  ⟨"C.call:perron_reduced:1", "hatA"⟩,
  ⟨"C.call:perron_reduced:2", "lambda"⟩,
  ⟨"C.call:perron_reduced:3", "hatTplus"⟩,
  ⟨"C.call:perron_reduced:4", "hPlus"⟩,
  ⟨"C.call:perron_reduced:5", "hatVplus"⟩,
  ⟨"C.call:C1_statement:1", "A"⟩,
  ⟨"C.call:C1_statement:2", "E"⟩,
  ⟨"C.call:C1_statement:3", "N"⟩,
  ⟨"C.call:C1_statement:4", "An"⟩,
  ⟨"C.call:C1_statement:5", "n"⟩,
  ⟨"C.call:C1_statement:6", "lambdaN"⟩,
  ⟨"C.call:C1_statement:7", "vn0"⟩,
  ⟨"C.call:C1_statement:8", "hPlus"⟩,
  ⟨"C.call:C1_statement:9", "hatVplus"⟩,
  ⟨"C.call:C1_statement:10", "hAtRoot"⟩,
  ⟨"C.call:C1_statement:11", "lambdaNpow"⟩,
  ⟨"C.call:C1_statement:12", "hatVAtRoot"⟩,
  ⟨"C.call:C1_statement:13", "hAtOne"⟩,
  ⟨"C.call:C1_statement:14", "hatVOne"⟩,
  ⟨"C.call:bounds_declared:1", "hatTplus"⟩,
  ⟨"C.call:bounds_declared:2", "hatTOne"⟩,
  ⟨"C.call:bounds_declared:3", "scaledTOne"⟩,
  ⟨"C.call:bounds_declared:4", "lambda"⟩,
  ⟨"C.call:bounds_declared:5", "N"⟩,
  ⟨"C.call:bounds_declared:6", "lambdaPowN"⟩,
  ⟨"C.call:entropy_declared:1", "A"⟩,
  ⟨"C.call:entropy_declared:2", "E"⟩,
  ⟨"C.call:entropy_declared:3", "hatTOne"⟩,
  ⟨"C.call:entropy_declared:4", "hPlus"⟩,
  ⟨"C.call:entropy_declared:5", "hAtOne"⟩,
  ⟨"C.call:lower_at_small_t:1", "hatTplus"⟩,
  ⟨"C.call:lower_at_small_t:2", "hatTOne"⟩,
  ⟨"C.call:lower_at_small_t:3", "scaledTOne"⟩,
  ⟨"C.call:lower_at_small_t:4", "lambda"⟩,
  ⟨"C.call:lower_at_small_t:5", "N"⟩,
  ⟨"C.call:lower_at_small_t:6", "lambdaPowN"⟩,
  ⟨"C.call:entropy_at_small_t:1", "A"⟩,
  ⟨"C.call:entropy_at_small_t:2", "E"⟩,
  ⟨"C.call:entropy_at_small_t:3", "hatTOne"⟩,
  ⟨"C.call:entropy_at_small_t:4", "hPlus"⟩,
  ⟨"C.call:entropy_at_small_t:5", "hAtOne"⟩,
  ⟨"C.call:upper_at_large_t:1", "hatTplus"⟩,
  ⟨"C.call:upper_at_large_t:2", "hatTOne"⟩,
  ⟨"C.call:upper_at_large_t:3", "scaledTOne"⟩,
  ⟨"C.call:upper_at_large_t:4", "lambda"⟩,
  ⟨"C.call:upper_at_large_t:5", "N"⟩,
  ⟨"C.call:upper_at_large_t:6", "lambdaPowN"⟩,
  ⟨"C.call:exclude_small_large:1", "hPlus"⟩,
  ⟨"C.call:exclude_small_large:2", "hTrial"⟩,
  ⟨"C.call:exclude_small_large:3", "hAtOne"⟩,
  ⟨"C.call:exclude_small_large:4", "lambda"⟩,
  ⟨"C.call:exclude_small_large:5", "N"⟩,
  ⟨"C.call:exclude_small_large:6", "n"⟩,
  ⟨"C.call:exclude_small_large:7", "lambdaPowN"⟩,
  ⟨"C.call:exclude_small_large:8", "lambdaPowNn"⟩,
  ⟨"C.call:exclude_small_large:9", "hOneTimesPow"⟩,
  ⟨"C.call:exclude_small_large:10", "largeN"⟩,
  ⟨"C.call:C2_unique_equation:1", "hPlus"⟩,
  ⟨"C.call:C2_unique_equation:2", "lambda"⟩,
  ⟨"C.call:C2_unique_equation:3", "n"⟩,
  ⟨"C.call:unique_abstract_root:1", "hPlus"⟩,
  ⟨"C.call:unique_abstract_root:2", "lambda"⟩,
  ⟨"C.call:unique_abstract_root:3", "n"⟩,
  ⟨"C.call:unique_abstract_root:4", "derPow"⟩,
  ⟨"C.call:unique_abstract_root:5", "derH"⟩,
  ⟨"C.call:unique_abstract_root:6", "largeN"⟩,
  ⟨"C.call:unique_abstract_root:7", "abstractRoot"⟩,
  ⟨"C.call:C2_log_equation:1", "hPlus"⟩,
  ⟨"C.call:C2_log_equation:2", "lambdaLog"⟩,
  ⟨"C.call:C2_log_equation:3", "n"⟩,
  ⟨"C.call:log_recast:1", "hPlus"⟩,
  ⟨"C.call:log_recast:2", "lambdaLog"⟩,
  ⟨"C.call:log_recast:3", "n"⟩,
  ⟨"C.call:log_recast:4", "alphaN"⟩,
  ⟨"C.call:log_recast:5", "hLog"⟩,
  ⟨"C.call:log_recast:6", "logH"⟩,
  ⟨"C.call:log_recast:7", "logLambda"⟩,
  ⟨"C.call:log_recast:8", "alphaLogH"⟩,
  ⟨"C.call:C6_ift_relation:1", "hPlus"⟩,
  ⟨"C.call:C6_ift_relation:2", "alpha"⟩,
  ⟨"C.call:C6_ift_relation:3", "lambdaBranchVal"⟩,
  ⟨"C.call:ift:1", "hPlus"⟩,
  ⟨"C.call:ift:2", "alpha"⟩,
  ⟨"C.call:ift:3", "lambdaLog"⟩,
  ⟨"C.call:ift:4", "g"⟩,
  ⟨"C.call:ift:5", "g01"⟩,
  ⟨"C.call:ift:6", "dAlphaG"⟩,
  ⟨"C.call:ift:7", "dLambdaG"⟩,
  ⟨"C.call:ift:8", "logH1"⟩,
  ⟨"C.call:ift:9", "lambdaBranch"⟩,
  ⟨"C.call:ift:10", "lambdaBranchVal"⟩,
  ⟨"C.call:ift:11", "lambdaBranchZero"⟩,
  ⟨"C.call:ift:12", "lambdaBranchDer"⟩,
  ⟨"C.call:asymptotic_abstract:1", "lambdaBranch"⟩,
  ⟨"C.call:asymptotic_abstract:2", "abstractRoot"⟩,
  ⟨"C.call:asymptotic_abstract:3", "alphaN"⟩,
  ⟨"C.call:asymptotic_abstract:4", "n"⟩,
  ⟨"C.call:asymptotic_abstract:5", "abstractRootMinus1"⟩,
  ⟨"C.call:asymptotic_abstract:6", "asymptoticRhs"⟩,
  ⟨"C.call:asymptotic_abstract:7", "hPlus"⟩,
  ⟨"C.call:asymptotic_abstract:8", "hAtOne"⟩,
  ⟨"C.call:asymptotic_printed:1", "lambdaN"⟩,
  ⟨"C.call:asymptotic_printed:2", "actualRootMinus1"⟩,
  ⟨"C.call:asymptotic_printed:3", "abstractRoot"⟩,
  ⟨"C.call:asymptotic_printed:4", "asymptoticRhs"⟩,
  ⟨"C.call:asymptotic_printed:5", "hPlus"⟩,
  ⟨"C.call:asymptotic_printed:6", "n"⟩,
  ⟨"C.call:archived_refutation:1", "counterGraph"⟩,
  ⟨"C.call:archived_refutation:2", "counterE"⟩,
  ⟨"C.call:archived_refutation:3", "counterClone"⟩,
  ⟨"C.call:archived_refutation:4", "n"⟩,
  ⟨"C.call:archived_refutation:5", "counterRoot"⟩,
  ⟨"C.call:archived_refutation:6", "counterPlus"⟩,
  ⟨"C.call:archived_refutation:7", "counterPow"⟩,
  ⟨"C.call:archived_correction:1", "A"⟩,
  ⟨"C.call:archived_correction:2", "V"⟩,
  ⟨"C.call:archived_correction:3", "E"⟩,
  ⟨"C.call:archived_correction:4", "outside"⟩,
  ⟨"C.call:archived_correction:5", "N"⟩,
  ⟨"C.call:archived_correction:6", "n"⟩,
  ⟨"C.call:archived_correction:7", "An"⟩,
  ⟨"C.call:archived_correction:8", "Tn"⟩,
  ⟨"C.call:archived_correction:9", "rowClone"⟩,
  ⟨"C.call:archived_correction:10", "Q"⟩,
  ⟨"C.call:archived_correction:11", "C"⟩,
  ⟨"C.call:archived_correction:12", "D"⟩,
  ⟨"C.call:archived_correction:13", "returnK"⟩,
  ⟨"C.call:archived_correction:14", "returnBlocks"⟩,
  ⟨"C.call:archived_correction:15", "H"⟩,
  ⟨"C.call:archived_correction:16", "HAtRoot"⟩,
  ⟨"C.call:archived_correction:17", "HOne"⟩,
  ⟨"C.call:archived_correction:18", "rhoHAtRoot"⟩,
  ⟨"C.call:archived_correction:19", "rhoR"⟩,
  ⟨"C.call:archived_correction:20", "HColAtRoot"⟩,
  ⟨"C.call:archived_correction:21", "lambdaN"⟩,
  ⟨"C.call:archived_correction:22", "lambdaNpow"⟩,
  ⟨"C.call:archived_correction:23", "p"⟩,
  ⟨"C.call:archived_correction:24", "q"⟩,
  ⟨"C.call:archived_correction:25", "p0"⟩,
  ⟨"C.call:archived_correction:26", "q0"⟩,
  ⟨"C.call:archived_correction:27", "pGate"⟩,
  ⟨"C.call:archived_correction:28", "qGate"⟩,
  ⟨"C.call:archived_correction:29", "pLimit"⟩,
  ⟨"C.call:archived_correction:30", "qLimit"⟩
]

def cloningProseInventory : List (String × String) := [
  ("C.cross", "2238–2244"),
  ("C.clone", "2245–2248"),
  ("C.perron", "2249–2253"),
  ("C.chain", "2254"),
  ("C.start_layer", "2255–2256"),
  ("C.reduced", "2257–2262"),
  ("C.stable", "2262–2264"),
  ("C.positive_weight", "2262–2264"),
  ("C.reduced_perron", "2265–2268"),
  ("C.statement", "2270–2277"),
  ("C.bounds", "2278–2293"),
  ("C.exclusion", "2294–2297"),
  ("C.unique", "2298–2303"),
  ("C.log", "2305–2307"),
  ("C.ift", "2309–2313"),
  ("C.conclusion", "2314–2318")
]

def lockedCloningTranscript : List RawSourceClause := [
  ⟨"context", 27, "48c88db38f9220b3792cdca73798aa097e807fb3fe02f8368c9da6890330c55d", [], [], []⟩,
  ⟨"cross", 58, "155c26f05882d48649485f760eb401fd022a0ea0cd2c3902e348b536c2182b92", ["C.cross"], [], [⟨"A", [⟨"C.cross:1.1", "A", (.digraph .graphBase)⟩]⟩, ⟨"V", [⟨"C.cross:2.1", "V", (.vertexSet .graphBase)⟩]⟩, ⟨"E \\subset V", [⟨"C.cross:3.1", "E", (.vertexSet .gate)⟩, ⟨"C.cross:3.2", "V", (.vertexSet .graphBase)⟩]⟩, ⟨"E", [⟨"C.cross:4.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"A", [⟨"C.cross:5.1", "A", (.digraph .graphBase)⟩]⟩, ⟨"N \\in \\N", [⟨"C.cross:6.1", "N", .nat⟩]⟩, ⟨"A", [⟨"C.cross:7.1", "A", (.digraph .graphBase)⟩]⟩, ⟨"N-1", [⟨"C.cross:8.1", "Nminus1", .nat⟩, ⟨"C.cross:8.2", "N", .nat⟩]⟩, ⟨"E", [⟨"C.cross:9.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"E", [⟨"C.cross:10.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"(A, E, N)", [⟨"C.cross:11.1", "A", (.digraph .graphBase)⟩, ⟨"C.cross:11.2", "E", (.vertexSet .gate)⟩, ⟨"C.cross:11.3", "N", .nat⟩]⟩]⟩,
  ⟨"clone", 89, "49c5c02f6aa954bd82f412c7ca29ee7145145cfd6bf38eb73343fe75d880e819", ["C.clone"], [], [⟨"E", [⟨"C.clone:1.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"E", [⟨"C.clone:2.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"E", [⟨"C.clone:3.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"n+1", [⟨"C.clone:4.1", "nPlus1", .nat⟩, ⟨"C.clone:4.2", "n", .nat⟩]⟩, ⟨"E_0, \\ldots, E_n", [⟨"C.clone:5.1", "layers", .vertexSetFamily⟩, ⟨"C.clone:5.2", "E0", (.vertexSet .gate0)⟩, ⟨"C.clone:5.3", "En", (.vertexSet .gateLast)⟩, ⟨"C.clone:5.4", "n", .nat⟩]⟩, ⟨"E", [⟨"C.clone:6.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"E", [⟨"C.clone:7.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"E_0", [⟨"C.clone:8.1", "E0", (.vertexSet .gate0)⟩]⟩, ⟨"E", [⟨"C.clone:9.1", "E", (.vertexSet .gate)⟩]⟩, ⟨"E_n", [⟨"C.clone:10.1", "En", (.vertexSet .gateLast)⟩, ⟨"C.clone:10.2", "n", .nat⟩]⟩, ⟨"E_k", [⟨"C.clone:11.1", "Ek", (.vertexSet .gateK)⟩, ⟨"C.clone:11.2", "k", .nat⟩]⟩, ⟨"k < n", [⟨"C.clone:12.1", "k", .nat⟩, ⟨"C.clone:12.2", "n", .nat⟩]⟩, ⟨"E_{k+1}", [⟨"C.clone:13.1", "EkNext", (.vertexSet .gateNext)⟩, ⟨"C.clone:13.2", "kPlus1", .nat⟩, ⟨"C.clone:13.3", "k", .nat⟩]⟩, ⟨"A_n", [⟨"C.clone:14.1", "An", (.digraph .graphClone)⟩, ⟨"C.clone:14.2", "n", .nat⟩]⟩, ⟨"A_0 = A", [⟨"C.clone:15.1", "A0", (.digraph .graphBase)⟩, ⟨"C.clone:15.2", "A", (.digraph .graphBase)⟩]⟩, ⟨"V_n", [⟨"C.clone:16.1", "Vn", (.vertexSet .graphClone)⟩, ⟨"C.clone:16.2", "n", .nat⟩]⟩, ⟨"A_n", [⟨"C.clone:17.1", "An", (.digraph .graphClone)⟩, ⟨"C.clone:17.2", "n", .nat⟩]⟩]⟩,
  ⟨"perron", 50, "9c7a4d0f9c4a3c4eb6f338586c9bf5cad99a4c39d94966f25cbd50514cf4ccdd", ["C.perron"], [], [⟨"T\\from \\R^{V} \\to \\R^{V}", [⟨"C.perron:1.1", "T", (.columnOperator .graphBase .graphBase)⟩, ⟨"C.perron:1.2", "RV", (.vectorSpace .graphBase)⟩, ⟨"C.perron:1.3", "V", (.vertexSet .graphBase)⟩, ⟨"C.perron:1.4", "RV", (.vectorSpace .graphBase)⟩, ⟨"C.perron:1.5", "V", (.vertexSet .graphBase)⟩]⟩, ⟨"A", [⟨"C.perron:2.1", "A", (.digraph .graphBase)⟩]⟩, ⟨"T_n", [⟨"C.perron:3.1", "Tn", (.columnOperator .graphClone .graphClone)⟩, ⟨"C.perron:3.2", "n", .nat⟩]⟩, ⟨"A_n", [⟨"C.perron:4.1", "An", (.digraph .graphClone)⟩, ⟨"C.perron:4.2", "n", .nat⟩]⟩, ⟨"A", [⟨"C.perron:5.1", "A", (.digraph .graphBase)⟩]⟩, ⟨"T_0 = T", [⟨"C.perron:6.1", "T0", (.columnOperator .graphBase .graphBase)⟩, ⟨"C.perron:6.2", "T", (.columnOperator .graphBase .graphBase)⟩]⟩, ⟨"T_n", [⟨"C.perron:7.1", "Tn", (.columnOperator .graphClone .graphClone)⟩, ⟨"C.perron:7.2", "n", .nat⟩]⟩, ⟨"n \\in \\N", [⟨"C.perron:8.1", "n", .nat⟩]⟩, ⟨"\\lambda_n", [⟨"C.perron:9.1", "lambdaN", .scalar⟩, ⟨"C.perron:9.2", "n", .nat⟩]⟩, ⟨"v_n", [⟨"C.perron:10.1", "vn", (.eigenweight .graphClone)⟩, ⟨"C.perron:10.2", "n", .nat⟩]⟩, ⟨"T_n", [⟨"C.perron:11.1", "Tn", (.columnOperator .graphClone .graphClone)⟩, ⟨"C.perron:11.2", "n", .nat⟩]⟩, ⟨"v_n \\in \\R^{V_n}", [⟨"C.perron:12.1", "vn", (.eigenweight .graphClone)⟩, ⟨"C.perron:12.2", "n", .nat⟩, ⟨"C.perron:12.3", "RVn", (.vectorSpace .graphClone)⟩, ⟨"C.perron:12.4", "Vn", (.vertexSet .graphClone)⟩, ⟨"C.perron:12.5", "n", .nat⟩]⟩]⟩,
  ⟨"chain", 18, "5760bad6fd8f53f9f0a8f4b941e2c8eddca3aaf98dccce1d3081395f25c47e6e", ["C.chain"], [], [⟨"x \\in E_0", [⟨"C.chain:1.1", "x0", (.graphVertex .gate0)⟩, ⟨"C.chain:1.2", "E0", (.vertexSet .gate0)⟩]⟩, ⟨"y", [⟨"C.chain:2.1", "yk", (.graphVertex .gateK)⟩]⟩, ⟨"x", [⟨"C.chain:3.1", "x0", (.graphVertex .gate0)⟩]⟩, ⟨"E_k", [⟨"C.chain:4.1", "Ek", (.vertexSet .gateK)⟩, ⟨"C.chain:4.2", "k", .nat⟩]⟩, ⟨"0 \\le k \\le n", [⟨"C.chain:5.1", "k", .nat⟩, ⟨"C.chain:5.2", "n", .nat⟩]⟩, ⟨"v_n(y) = \\lambda^k v_n(y)", [⟨"C.chain:6.1", "weightY", .scalar⟩, ⟨"C.chain:6.2", "vn", (.eigenweight .graphClone)⟩, ⟨"C.chain:6.3", "n", .nat⟩, ⟨"C.chain:6.4", "yk", (.graphVertex .gateK)⟩, ⟨"C.chain:6.5", "powerPrinted", .scalar⟩, ⟨"C.chain:6.6", "lambdaPrinted", .scalar⟩, ⟨"C.chain:6.7", "k", .nat⟩, ⟨"C.chain:6.8", "printedProduct", .scalar⟩, ⟨"C.chain:6.9", "weightY", .scalar⟩, ⟨"C.chain:6.10", "vn", (.eigenweight .graphClone)⟩, ⟨"C.chain:6.11", "n", .nat⟩, ⟨"C.chain:6.12", "yk", (.graphVertex .gateK)⟩]⟩]⟩,
  ⟨"start_layer", 28, "987f1a3ca4aaedcff2e7e9e09d2a266573c02c1e52bc9220eb75f686bda5f3b8", ["C.start_layer"], [], [⟨"n > N", [⟨"C.start_layer:1.1", "n", .nat⟩, ⟨"C.start_layer:1.2", "N", .nat⟩]⟩, ⟨"n", [⟨"C.start_layer:2.1", "n", .nat⟩]⟩, ⟨"A_n", [⟨"C.start_layer:3.1", "An", (.digraph .graphClone)⟩, ⟨"C.start_layer:3.2", "n", .nat⟩]⟩, ⟨"E_0", [⟨"C.start_layer:4.1", "E0", (.vertexSet .gate0)⟩]⟩, ⟨"E_k", [⟨"C.start_layer:5.1", "EkStart", (.vertexSet .gateK)⟩, ⟨"C.start_layer:5.2", "kStart", .nat⟩]⟩, ⟨"0 \\le k \\le N", [⟨"C.start_layer:6.1", "kStart", .nat⟩, ⟨"C.start_layer:6.2", "N", .nat⟩]⟩]⟩,
  ⟨"reduced", 62, "ad498ad53d04630de0c3476f1d5904c176bd3b92532f44a386dce07473ed63ab", ["C.reduced"], [], [⟨"\\hat A_n", [⟨"C.reduced:1.1", "hatAn", (.digraph .gate0)⟩, ⟨"C.reduced:1.2", "n", .nat⟩]⟩, ⟨"E_0 \\subset A_n", [⟨"C.reduced:2.1", "E0", (.vertexSet .gate0)⟩, ⟨"C.reduced:2.2", "An", (.digraph .graphClone)⟩, ⟨"C.reduced:2.3", "n", .nat⟩]⟩, ⟨"n", [⟨"C.reduced:3.1", "n", .nat⟩]⟩, ⟨"x \\in E_k", [⟨"C.reduced:4.1", "xStart", (.graphVertex .gateK)⟩, ⟨"C.reduced:4.2", "EkStart", (.vertexSet .gateK)⟩, ⟨"C.reduced:4.3", "kStart", .nat⟩]⟩, ⟨"y \\in E_0", [⟨"C.reduced:5.1", "yEnd", (.graphVertex .gate0)⟩, ⟨"C.reduced:5.2", "E0", (.vertexSet .gate0)⟩]⟩, ⟨"A_n", [⟨"C.reduced:6.1", "An", (.digraph .graphClone)⟩, ⟨"C.reduced:6.2", "n", .nat⟩]⟩, ⟨"x'", [⟨"C.reduced:7.1", "xPrime", (.graphVertex .gate0)⟩]⟩, ⟨"y", [⟨"C.reduced:8.1", "yEnd", (.graphVertex .gate0)⟩]⟩, ⟨"x", [⟨"C.reduced:9.1", "xStart", (.graphVertex .gateK)⟩]⟩, ⟨"x' \\in E_0", [⟨"C.reduced:10.1", "xPrime", (.graphVertex .gate0)⟩, ⟨"C.reduced:10.2", "E0", (.vertexSet .gate0)⟩]⟩, ⟨"k", [⟨"C.reduced:11.1", "kStart", .nat⟩]⟩, ⟨"\\hat A_n", [⟨"C.reduced:12.1", "hatAn", (.digraph .gate0)⟩, ⟨"C.reduced:12.2", "n", .nat⟩]⟩, ⟨"E_0", [⟨"C.reduced:13.1", "E0", (.vertexSet .gate0)⟩]⟩]⟩,
  ⟨"stable", 22, "b8fc189b89c4df1fa1acdcc063138f75e1d70b255dfabcb1ff8c3ccfba8f2ac5", ["C.stable"], [], [⟨"\\hat A_n", [⟨"C.stable:1.1", "hatAn", (.digraph .gate0)⟩, ⟨"C.stable:1.2", "n", .nat⟩]⟩, ⟨"n", [⟨"C.stable:2.1", "n", .nat⟩]⟩, ⟨"n > N", [⟨"C.stable:3.1", "n", .nat⟩, ⟨"C.stable:3.2", "N", .nat⟩]⟩, ⟨"E_0 \\subset A_n", [⟨"C.stable:4.1", "E0", (.vertexSet .gate0)⟩, ⟨"C.stable:4.2", "An", (.digraph .graphClone)⟩, ⟨"C.stable:4.3", "n", .nat⟩]⟩, ⟨"\\hat A = \\hat A_n", [⟨"C.stable:5.1", "hatA", (.digraph .gate0)⟩, ⟨"C.stable:5.2", "hatAn", (.digraph .gate0)⟩, ⟨"C.stable:5.3", "n", .nat⟩]⟩, ⟨"n > N", [⟨"C.stable:6.1", "n", .nat⟩, ⟨"C.stable:6.2", "N", .nat⟩]⟩]⟩,
  ⟨"positive_weight", 35, "20e96a3ff6412bcc4859a7ecd1fc8ac449f93b162cc58ebd45accbf40360187c", ["C.positive_weight"], [], [⟨"\\lambda>0", [⟨"C.positive_weight:1.1", "lambda", .scalar⟩]⟩, ⟨"\\hat T_\\lambda", [⟨"C.positive_weight:2.1", "hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"C.positive_weight:2.2", "lambda", .scalar⟩]⟩, ⟨"\\hat A", [⟨"C.positive_weight:3.1", "hatA", (.digraph .gate0)⟩]⟩, ⟨"\\lambda^k", [⟨"C.positive_weight:4.1", "weightPlus", .scalar⟩, ⟨"C.positive_weight:4.2", "lambda", .scalar⟩, ⟨"C.positive_weight:4.3", "kStart", .nat⟩]⟩, ⟨"k", [⟨"C.positive_weight:5.1", "kStart", .nat⟩]⟩, ⟨"v_n|_{E_0}", [⟨"C.positive_weight:6.1", "vn0", (.eigenweight .gate0)⟩, ⟨"C.positive_weight:6.2", "vn", (.eigenweight .graphClone)⟩, ⟨"C.positive_weight:6.3", "n", .nat⟩, ⟨"C.positive_weight:6.4", "E0", (.vertexSet .gate0)⟩]⟩, ⟨"\\hat T_{\\lambda_n}", [⟨"C.positive_weight:7.1", "hatTplusAtRoot", (.columnOperator .gate0 .gate0)⟩, ⟨"C.positive_weight:7.2", "lambdaN", .scalar⟩, ⟨"C.positive_weight:7.3", "n", .nat⟩]⟩, ⟨"\\lambda_n^n", [⟨"C.positive_weight:8.1", "lambdaNpow", .scalar⟩, ⟨"C.positive_weight:8.2", "lambdaN", .scalar⟩, ⟨"C.positive_weight:8.3", "n", .nat⟩, ⟨"C.positive_weight:8.4", "n", .nat⟩]⟩]⟩,
  ⟨"reduced_perron", 24, "24f0d6269853644959eae078f2ff3de0821ec97de6d10036eb605698c544da73", ["C.reduced_perron"], [], [⟨"\\lambda >0", [⟨"C.reduced_perron:1.1", "lambda", .scalar⟩]⟩, ⟨"\\hat T_\\lambda", [⟨"C.reduced_perron:2.1", "hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"C.reduced_perron:2.2", "lambda", .scalar⟩]⟩, ⟨"h(\\lambda)", [⟨"C.reduced_perron:3.1", "hTrial", .scalar⟩, ⟨"C.reduced_perron:3.2", "hPlus", .realFunction⟩, ⟨"C.reduced_perron:3.3", "lambda", .scalar⟩]⟩, ⟨"\\hat T_\\lambda", [⟨"C.reduced_perron:4.1", "hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"C.reduced_perron:4.2", "lambda", .scalar⟩]⟩, ⟨"\\hat v_\\lambda", [⟨"C.reduced_perron:5.1", "hatVplus", .eigenweightFamily⟩, ⟨"C.reduced_perron:5.2", "lambda", .scalar⟩]⟩]⟩,
  ⟨"statement", 25, "10c606e3dc2807b741fc81b8e41934d1503f4f9c21f6d9fa34457c1eb9cce192", ["C.statement"], [], [⟨"n", [⟨"C.statement:1.1", "n", .nat⟩]⟩, ⟨"\\lambda_n", [⟨"C.statement:2.1", "lambdaN", .scalar⟩, ⟨"C.statement:2.2", "n", .nat⟩]⟩, ⟨"\\lambda \\in \\R^+", [⟨"C.statement:3.1", "lambda", .scalar⟩]⟩, ⟨"h(\\lambda) = \\lambda^n,", [⟨"C.statement:4.1", "hTrial", .scalar⟩, ⟨"C.statement:4.2", "hPlus", .realFunction⟩, ⟨"C.statement:4.3", "lambda", .scalar⟩, ⟨"C.statement:4.4", "lambdaPowNn", .scalar⟩, ⟨"C.statement:4.5", "lambda", .scalar⟩, ⟨"C.statement:4.6", "n", .nat⟩]⟩, ⟨"v_n|_{E_0} = \\hat v_{\\lambda_n}", [⟨"C.statement:5.1", "vn0", (.eigenweight .gate0)⟩, ⟨"C.statement:5.2", "vn", (.eigenweight .graphClone)⟩, ⟨"C.statement:5.3", "n", .nat⟩, ⟨"C.statement:5.4", "E0", (.vertexSet .gate0)⟩, ⟨"C.statement:5.5", "hatVAtRoot", (.eigenweight .gate0)⟩, ⟨"C.statement:5.6", "hatVplus", .eigenweightFamily⟩, ⟨"C.statement:5.7", "lambdaN", .scalar⟩, ⟨"C.statement:5.8", "n", .nat⟩]⟩, ⟨"\\lambda_n \\to 1", [⟨"C.statement:6.1", "lambdaN", .scalar⟩, ⟨"C.statement:6.2", "n", .nat⟩]⟩, ⟨"\\lambda_n^n \\to h(1)", [⟨"C.statement:7.1", "lambdaNpow", .scalar⟩, ⟨"C.statement:7.2", "lambdaN", .scalar⟩, ⟨"C.statement:7.3", "n", .nat⟩, ⟨"C.statement:7.4", "n", .nat⟩, ⟨"C.statement:7.5", "hAtOne", .scalar⟩, ⟨"C.statement:7.6", "hPlus", .realFunction⟩]⟩, ⟨"n\\to \\infty", [⟨"C.statement:8.1", "n", .nat⟩]⟩, ⟨"v_n|_{E_0} \\to \\hat v_1", [⟨"C.statement:9.1", "vn0", (.eigenweight .gate0)⟩, ⟨"C.statement:9.2", "vn", (.eigenweight .graphClone)⟩, ⟨"C.statement:9.3", "n", .nat⟩, ⟨"C.statement:9.4", "E0", (.vertexSet .gate0)⟩, ⟨"C.statement:9.5", "hatVOne", (.eigenweight .gate0)⟩, ⟨"C.statement:9.6", "hatVplus", .eigenweightFamily⟩]⟩]⟩,
  ⟨"bounds", 16, "3b940198e3a4fb4d20af220efb5c023d9a94e4fc8b5471e37b4c3e497dab59ef", ["C.bounds"], [], [⟨"\\hat T_\\lambda \\le \\lambda^N \\hat T_1 \\text{ for $\\lambda \\ge 1$}", [⟨"C.bounds:1.1", "hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"C.bounds:1.2", "lambda", .scalar⟩, ⟨"C.bounds:1.3", "lambdaPowN", .scalar⟩, ⟨"C.bounds:1.4", "lambda", .scalar⟩, ⟨"C.bounds:1.5", "N", .nat⟩, ⟨"C.bounds:1.6", "hatTOne", (.columnOperator .gate0 .gate0)⟩, ⟨"C.bounds:2.1", "lambda", .scalar⟩]⟩, ⟨"\\hat T_\\lambda \\ge \\lambda^N \\hat T_1 \\text{ for $\\lambda \\le 1$}.", [⟨"C.bounds:3.1", "hatTplus", (.columnOperator .gate0 .gate0)⟩, ⟨"C.bounds:3.2", "lambda", .scalar⟩, ⟨"C.bounds:3.3", "lambdaPowN", .scalar⟩, ⟨"C.bounds:3.4", "lambda", .scalar⟩, ⟨"C.bounds:3.5", "N", .nat⟩, ⟨"C.bounds:3.6", "hatTOne", (.columnOperator .gate0 .gate0)⟩, ⟨"C.bounds:4.1", "lambda", .scalar⟩]⟩, ⟨"h(1) > 1", [⟨"C.bounds:5.1", "hAtOne", .scalar⟩, ⟨"C.bounds:5.2", "hPlus", .realFunction⟩]⟩, ⟨"\\hat T_1", [⟨"C.bounds:6.1", "hatTOne", (.columnOperator .gate0 .gate0)⟩]⟩]⟩,
  ⟨"exclusion", 18, "88051367d6492e3ba219da4493a65ef91fab732e02ae470c4f852fc610a7696e", ["C.exclusion"], ["occ:04FB09599F251BD4FD8A26BF", "occ:3410A23740633B04AE0890C0", "occ:F5265A92A06A685FF7E6E7B7"], [⟨"h(\\lambda) > \\lambda^N \\ge \\lambda^n", [⟨"C.exclusion:1.1", "hTrial", .scalar⟩, ⟨"C.exclusion:1.2", "hPlus", .realFunction⟩, ⟨"C.exclusion:1.3", "lambda", .scalar⟩, ⟨"C.exclusion:1.4", "lambdaPowN", .scalar⟩, ⟨"C.exclusion:1.5", "lambda", .scalar⟩, ⟨"C.exclusion:1.6", "N", .nat⟩, ⟨"C.exclusion:1.7", "lambdaPowNn", .scalar⟩, ⟨"C.exclusion:1.8", "lambda", .scalar⟩, ⟨"C.exclusion:1.9", "n", .nat⟩]⟩, ⟨"\\lambda \\in (0, 1]", [⟨"C.exclusion:2.1", "lambda", .scalar⟩]⟩, ⟨"n > N", [⟨"C.exclusion:3.1", "n", .nat⟩, ⟨"C.exclusion:3.2", "N", .nat⟩]⟩, ⟨"h(\\lambda) \\le h(1) \\lambda^N < \\lambda^n", [⟨"C.exclusion:4.1", "hTrial", .scalar⟩, ⟨"C.exclusion:4.2", "hPlus", .realFunction⟩, ⟨"C.exclusion:4.3", "lambda", .scalar⟩, ⟨"C.exclusion:4.4", "hOneTimesPow", .scalar⟩, ⟨"C.exclusion:4.5", "hAtOne", .scalar⟩, ⟨"C.exclusion:4.6", "hPlus", .realFunction⟩, ⟨"C.exclusion:4.7", "lambdaPowN", .scalar⟩, ⟨"C.exclusion:4.8", "lambda", .scalar⟩, ⟨"C.exclusion:4.9", "N", .nat⟩, ⟨"C.exclusion:4.10", "lambdaPowNn", .scalar⟩, ⟨"C.exclusion:4.11", "lambda", .scalar⟩, ⟨"C.exclusion:4.12", "n", .nat⟩]⟩, ⟨"\\lambda \\in [2, \\infty)", [⟨"C.exclusion:5.1", "lambda", .scalar⟩]⟩, ⟨"n", [⟨"C.exclusion:6.1", "n", .nat⟩]⟩]⟩,
  ⟨"unique", 38, "17112bdda4bff5f6c500a6b8317519d6c8ee03e043dce89ac0c3bc7bd66a1681", ["C.unique"], ["occ:1B36880E1D423F526CB8D748"], [⟨"n", [⟨"C.unique:1.1", "n", .nat⟩]⟩, ⟨"\\frac{d}{d\\lambda}\\lambda^n", [⟨"C.unique:2.1", "derPow", .scalar⟩, ⟨"C.unique:2.2", "lambda", .scalar⟩, ⟨"C.unique:2.3", "lambdaPowNn", .scalar⟩, ⟨"C.unique:2.4", "n", .nat⟩]⟩, ⟨"[1, 2]", [⟨"C.unique:3.1", "lambda", .scalar⟩]⟩, ⟨"h'(\\lambda)", [⟨"C.unique:4.1", "derH", .scalar⟩, ⟨"C.unique:4.2", "hPlus", .realFunction⟩, ⟨"C.unique:4.3", "lambda", .scalar⟩]⟩, ⟨"\\R^+", [⟨"C.unique:5.1", "abstractRoot", .scalar⟩]⟩, ⟨"(1, 2)", [⟨"C.unique:6.1", "abstractRoot", .scalar⟩]⟩]⟩,
  ⟨"log", 9, "8de633d699fe22183052f53d186c82fafb982dfd8e45b95e18b8baf6ce640889", ["C.log"], ["occ:A534359768514E4EF4644B1A"], [⟨"\\alpha = 1/n", [⟨"C.log:1.1", "alphaN", .scalar⟩, ⟨"C.log:1.2", "n", .nat⟩]⟩, ⟨"\\alpha \\log h(\\lambda) = \\log \\lambda.", [⟨"C.log:2.1", "alphaLogH", .scalar⟩, ⟨"C.log:2.2", "alphaN", .scalar⟩, ⟨"C.log:2.3", "logH", .scalar⟩, ⟨"C.log:2.4", "hLog", .scalar⟩, ⟨"C.log:2.5", "hPlus", .realFunction⟩, ⟨"C.log:2.6", "lambdaLog", .scalar⟩, ⟨"C.log:2.7", "logLambda", .scalar⟩, ⟨"C.log:2.8", "lambdaLog", .scalar⟩]⟩]⟩,
  ⟨"ift", 31, "10650c27638d06f50bb3afd8aeb2a245f8b4aa16564f022b8a7694755e6ac0a0", ["C.ift"], ["occ:8CC0F3ECB988B813838937E2"], [⟨"g(\\alpha, \\lambda) = \\alpha \\log h(\\lambda) -\\log \\lambda", [⟨"C.ift:1.1", "g", .realPairFunction⟩, ⟨"C.ift:1.2", "alpha", .scalar⟩, ⟨"C.ift:1.3", "lambdaLog", .scalar⟩, ⟨"C.ift:1.4", "alpha", .scalar⟩, ⟨"C.ift:1.5", "logH", .scalar⟩, ⟨"C.ift:1.6", "hPlus", .realFunction⟩, ⟨"C.ift:1.7", "lambdaLog", .scalar⟩, ⟨"C.ift:1.8", "logLambda", .scalar⟩, ⟨"C.ift:1.9", "lambdaLog", .scalar⟩]⟩, ⟨"g(0, 1) = 0", [⟨"C.ift:2.1", "g01", .scalar⟩, ⟨"C.ift:2.2", "g", .realPairFunction⟩]⟩, ⟨"\\dd_\\alpha g(0, 1) = \\log h(1)", [⟨"C.ift:3.1", "dAlphaG", .scalar⟩, ⟨"C.ift:3.2", "g", .realPairFunction⟩, ⟨"C.ift:3.3", "alpha", .scalar⟩, ⟨"C.ift:3.4", "logH1", .scalar⟩, ⟨"C.ift:3.5", "hAtOne", .scalar⟩, ⟨"C.ift:3.6", "hPlus", .realFunction⟩]⟩, ⟨"\\dd_\\lambda g(0, 1) = -1", [⟨"C.ift:4.1", "dLambdaG", .scalar⟩, ⟨"C.ift:4.2", "g", .realPairFunction⟩, ⟨"C.ift:4.3", "lambdaLog", .scalar⟩]⟩, ⟨"\\lambda \\equiv\\lambda(\\alpha)", [⟨"C.ift:5.1", "lambdaBranchVal", .scalar⟩, ⟨"C.ift:5.2", "lambdaBranch", .realFunction⟩, ⟨"C.ift:5.3", "alpha", .scalar⟩]⟩, ⟨"\\alpha", [⟨"C.ift:6.1", "alpha", .scalar⟩]⟩, ⟨"\\lambda(0) = 1", [⟨"C.ift:8.1", "lambdaBranchZero", .scalar⟩, ⟨"C.ift:8.2", "lambdaBranch", .realFunction⟩]⟩, ⟨"\\lambda'(0) = \\log h(1)", [⟨"C.ift:9.1", "lambdaBranchDer", .scalar⟩, ⟨"C.ift:9.2", "lambdaBranch", .realFunction⟩, ⟨"C.ift:9.3", "logH1", .scalar⟩, ⟨"C.ift:9.4", "hAtOne", .scalar⟩, ⟨"C.ift:9.5", "hPlus", .realFunction⟩]⟩]⟩,
  ⟨"conclusion", 6, "b19ec0c4617d5a07bca9c1881fd11ae0aa6e049c7e5ca27fc65d4d38ab3ab0ee", ["C.conclusion"], [], [⟨"\\lambda_n - 1 \\sim \\frac{\\log h(1)}n", [⟨"C.conclusion:1.1", "actualRootMinus1", .scalar⟩, ⟨"C.conclusion:1.2", "lambdaN", .scalar⟩, ⟨"C.conclusion:1.3", "n", .nat⟩, ⟨"C.conclusion:1.4", "asymptoticRhs", .scalar⟩, ⟨"C.conclusion:1.5", "logH1", .scalar⟩, ⟨"C.conclusion:1.6", "hAtOne", .scalar⟩, ⟨"C.conclusion:1.7", "hPlus", .realFunction⟩, ⟨"C.conclusion:1.8", "n", .nat⟩]⟩]⟩
]

def cloneLedgerLinks : List (String × String) := [
  ("KKL_PRINTED_CLONE_EQUATION_NO_GO", "kkl_transfer_orientation_audit.md#61-literal-finite-graph-counterexample-to-the-displayed-clone-equation"),
  ("KKL_CLONE_EIGEN", "corrected_clone_theorem_derivation.md#1-status-and-result")
]
-- END CLONING SOURCE TABLE

def clonePackage : Package :=
  ⟨cloneBinders, cloneSignatures, cloneCalls, cloneAtoms, cloneProse,
   cloneConstructors, cloneDerivations, cloneDefinitionNodes, cloneCallees,
   cloneSymbolSites, cloneSymbolBindings⟩

def cloningInventory : SourceInventory :=
  ⟨cloningProseInventory, cloneSymbolSites⟩

theorem cloning_atomic_total :
    (sectionOccurrences .cloning).all (validAtomic clonePackage) = true ∧
    cloneAtoms.map (·.id) = (sectionOccurrences .cloning).map (·.id) := by
  decide +kernel

theorem cloning_table_typed :
    validPackage clonePackage = true ∧
    cloneProse.map (fun a => (a.origin, a.span)) = cloningProseInventory ∧
    cloneAtoms.length = 6 ∧ cloneBinders.length = 115 ∧
    cloneCalls.length = 29 ∧ cloneSymbolSites.length = 538 := by
  decide +kernel

theorem cloning_distinct_operators :
    binderType clonePackage "Tn" = some (.columnOperator .graphClone .graphClone) ∧
    binderType clonePackage "hatTplusAtRoot" = some (.columnOperator .gate0 .gate0) ∧
    binderType clonePackage "HAtRoot" = some (.rowSourceOperator .gate .gate) ∧
    binderType clonePackage "HColAtRoot" = some (.columnOperator .gate .gate) ∧
    Ty.rowSourceOperator .gate .gate ≠ Ty.columnOperator .gate .gate := by
  decide +kernel

theorem cloning_refutation_and_correction :
    (callFor clonePackage "C2_unique_equation").map (·.actuals) =
      some ["hPlus", "lambda", "n"] ∧
    (callFor clonePackage "C2_log_equation").map (·.actuals) =
      some ["hPlus", "lambdaLog", "n"] ∧
    (callFor clonePackage "C6_ift_relation").map (·.actuals) =
      some ["hPlus", "alpha", "lambdaBranchVal"] ∧
    (signatureFor clonePackage "printed_eigen").map (·.node) = some "" ∧
    (signatureFor clonePackage "printed_eigen").map
      (fun s => s.hypotheses.map (·.disposition)) =
      some ["demand", "refuted as general assertion by KKL_PRINTED_CLONE_EQUATION_NO_GO"] ∧
    (cloneDerivations.find? (fun d => d.key == "H")).map (·.inputs) =
      some ["returnBlocks"] ∧
    (cloneDerivations.find? (fun d => d.key == "abstractRoot")).map (·.inputs) =
      some ["hPlus", "n", "largeN"] ∧
    cloneLedgerLinks.map Prod.fst =
      ["KKL_PRINTED_CLONE_EQUATION_NO_GO", "KKL_CLONE_EIGEN"] := by
  decide +kernel

theorem cloning_transcript_typed :
    validLockedTranscript clonePackage lockedCloningTranscript = true := by
  decide +kernel

theorem cloning_checked_section : CheckedSection .cloning clonePackage := by
  exact ⟨List.all_eq_true.mp cloning_atomic_total.1,
    cloning_table_typed.1, cloning_atomic_total.2⟩

theorem cloning_source_section : CloningSectionMap cloningInventory := by
  exact ⟨clonePackage, cloning_checked_section, cloning_table_typed.2.1, rfl⟩

def withCloningInventory (audit : Section → SourceInventory) (s : Section) : SourceInventory :=
  if s = .cloning then cloningInventory else audit s

/-- Both C and D finite section packages supplied outright; the seven
other source sections remain the complementary cases. -/
theorem assemble_with_cloning_and_wanderers (audit : Section → SourceInventory)
    (hv : ValueSectionMap (audit .value))
    (ho : OptimismSectionMap (audit .optimism))
    (hd : DichotomySectionMap (audit .dichotomy))
    (ht : TameSectionMap (audit .tame))
    (hw : WaveSectionMap (audit .wave))
    (hm : MarkingsSectionMap (audit .markings))
    (htr : TranslationSectionMap (audit .translation)) :
    NativeSourceBoundaryMap (withCloningInventory audit) := by
  exact assemble_native_source_boundary_map (withCloningInventory audit)
    hv ho hd ht hw hm htr cloning_source_section

end KKLSectionBoundaryMap
