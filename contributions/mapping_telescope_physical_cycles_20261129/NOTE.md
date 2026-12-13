---
ledger: MAPPING_TELESCOPE
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="mapping-telescope-physical-cycles-20261129"></a>

# Actual physical cyclic cores and peripheral lifts

## Claim

Draft construction on actual suffix components of a single closing quadratic return. The stage sources and targets are explicit components of polynomial pullbacks with strictly decreasing terminal radii; no stage cycle record or existence of the desired geometry is an input. The root margin closes the cycle at the first junction. The merged uniform three-return family supplies actual candidates for the root class.

The first module constructs the physical cyclic compact containments, exact pullback component equalities, and surjectivity of each one-step map. It also derives univalence of the off-critical suffix from the actual signed collision law. The subsequent work must prove Jordan boundary charts and based relative-cover realization, including the prescribed marked route. This is not a claim that the ordinary three-return root class has already been identified with the source's virtual blocks.

## Evidence

The six modules in `formalization/weighted/` culminate in
`TelescopeCyclicMarkedReturn.lean`. Run `lake build TelescopeCyclicMarkedReturn`
in that directory. In particular, `physicalRoute_eq_endpoint` takes the
one-step Jordan input, while `actual_finite_marking` uses a trapped closing
return and a forward-closed orbit packet. Neither supplies the prescribed
virtual marking.

### Jordan and endpoint geometry

The next module uses only the literal one-step consequence `QuadraticJordanBaseChange` of the ledger's proved `QUADRATIC_JORDAN_BASE_CHANGE_DICHOTOMY`, Theorem 9.1 (apply to a large round disk under the actual quadratic, with the smaller Jordan target inside its image). This written theorem is exposed as a premise, not introduced as a trust assumption and not replaced by the whole physical cyclic construction. All intermediate domains are actual suffix components. The signed collision theorem on the larger return implies that each later suffix is univalent. Hence the critical value is absent from every later target, even from the closure of each smaller target. The one-step Jordan pullback result applies recursively, including to the first critical stage. The selected endpoint has full analytic fiber multiplicity two by the merged saturated return theorem. No phase test is introduced.

### Global peripheral lift mechanism

For the actual connected complement component and the chosen connected preimage component, forward closure supplies a global inclusion (not an equality of obstacle preimages, which #293 excludes). The new module constructs a collar section from the peripheral subgroup equality using Mathlib's proved lifting criterion. The induced fundamental-group map of that section is surjective, by covering-map injectivity on fundamental groups. Thus if the physical inclusion or return carries the source collar into the target collar, the based lift over the entire source cover exists and agrees on the whole collar with the target section, without any path-pair phase test. This proves the global lifting mechanism for peripheral covers; the actual native marking/cover family, all prescribed external phase paths, and nonempty source-authorized virtual subclass still have to be linked to this construction.

### Actual compact root and shrinking lemma

The actual trapped return has a canonical decreasing sequence of open pullback
components, defined from the quadratic itself. Their closures interlace at the
inner and outer radii. The critical orbit stays in every pullback by surjectivity,
evenness and the signed collision law. Compactness and preconnectedness of the
intersection follow from the merged directed compact-carrier results; the selected
return is onto the intersection and the intersection is its own selected inverse
component. The intersection contains both zero and its nonzero returned critical
value. The compact root and its suffix-component neighborhoods are therefore
constructed without an interior condition. The uniform three-return family supplies
the trapped root witnesses. The eventual-margin lemma shrinks each suffix
neighborhood inside any given open neighborhood of the corresponding compact
component, allowing avoidance of separated closed obstacles. This is an actual
root construction, not yet a proof that a complete source-authorized marked
virtual cycle is realized by these roots.

### Cyclic core geometry at arbitrary physical depth

The compact stage carriers are literal suffix pullbacks of the constructed root.
Each is proved to equal the entire physical prefix image of the compact root;
they close cyclically and are mapped onto the next carrier, with exact component
saturation. Strict radial margins persist under any number of actual return
pullbacks. Combining that with interlacing at the closing junction constructs
all stage Jordan disks, exact pullback identities and whole-target surjectivity,
with each compact stage carrier inside its source disk. The finite common-depth
localization theorem places all their closures simultaneously inside prescribed
open neighborhoods of the actual carriers. In particular this addresses
separated closed obstacles without assuming synchronized global preimages.
The sole Jordan input is the explicit single-step consequence of
QUADRATIC_JORDAN_BASE_CHANGE_DICHOTOMY, not WrittenPhysicalConstruction.

### Exact chronological return and finite markings

The full physical composition domain is identified with the selected inverse
component of the deep root target. One inclusion uses every actual suffix
component identity; the other uses the signed collision law to exclude an extra
inverse component. The selected return has total analytic degree two over every
point of its target, and every propagated critical label lies in the corresponding
source core. For the uniform real three-return family the finite orbit packet is
forward closed, by the actual relation f^(6p)(0)=-f^(3p)(0) and the evenness of
f^(3p). The separated outside mark set is that packet minus the compact selected
carrier, not a supplied record. The actual marked complements therefore obey
forward closure and include the physical critical value at every stage.

## Dependencies

The construction uses the weighted telescope and three-return modules,
including `TelescopeCollarRecognition` and `UniformThreeReturnRenormalization`.
The Jordan steps take `QuadraticJordanBaseChange` explicitly, as described
above. The lifting argument requires the stated covering and peripheral
subgroup hypotheses.

## Boundary

The construction does not identify the physical family with the
source-authorized virtual blocks or realize every prescribed external
phase path. No ledger change is requested.

## Attribution

This draft builds on the archive's one-step Jordan dichotomy, its
three-return construction and Mathlib's covering-space lifting results.
The formalization and argument are AI-assisted. No human review is claimed.
