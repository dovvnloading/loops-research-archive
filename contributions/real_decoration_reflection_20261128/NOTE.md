---
ledger: DIRECT_DECORATION_END_PRIME_END_COFINALITY
result: obstruction
ai: OpenAI ChatGPT, GPT-6.2
human_review: none
---

<a id="real-decoration-reflection-20261128"></a>

# Native direct-decoration cylinders: all-word obstruction to a common affine angular lift

## Claim

Let d=2^q be the return degree of the native KL decoration separator P.
For every nonempty finite word w, the actual external angular footprint of
its puzzle cylinder Q_w contains two angles at circle distance at least
1/((d-1)d^(|w|-1)), strictly greater than d^(-|w|). Consequently it cannot
be contained in the projection of ANY real interval of length d^(-|w|).
In particular no one common affine inverse on a single lift of the
original angular circle can represent the whole footprint. This kills the
single-affine-lift route described in
research/mlc_unified/critical_chronology_and_retimed_telescope.md, §15.2,
at every positive finite depth, not just at the previously treated
real depth-one example.

Moreover, if w=uL^k with k≥1, the scaled gap is at least
d^k/(d-1): some two angles in its actual footprint satisfy
d^k ≤ (d-1)d^|w| dist(x,y). Hence no finite C bounds the scaled
diameters d^|w| diam A_w along any sequence of words with arbitrarily
long terminal left blocks. This includes prefixes of the non-eventually-
constant address L R LL R LLL R LLLL R ... just before the successive
right letters. This is a rate obstruction even for nonendpoint
addresses; it does not imply that their unscaled diameters do not shrink.

## Evidence

Lean module: formalization/weighted/NativeDecorationPhaseDispersion.lean.
The principal theorems are native_word_phase_dispersion and
native_word_no_single_affine_lift, native_long_left_suffix_phase_growth,
and native_unbounded_left_runs_no_uniform_rate. Compilation and dependency audit are
required before this claim is accepted.

The physical object is the same Q_w of DIRECT_DECORATION_PULLBACK_COMPACTIFICATION:
the closed Jordan pullback of P at word w in the two selected branches.
It is not a model interval or a separately prescribed collection of arcs.
The angular footprint is defined by existence of a positive-height
point of the normalized exterior chart lying in Q_w, on the actual
unit-turn quotient circle, with its quotient metric.

**Native inputs and their identification.** In Kahn–Lyubich,
"A priori bounds for some infinitely renormalizable quadratics: II.
Decorations", arXiv:math/0609046v2, §1.1 and §2.1 (printed pp. 4–6),
pullback pieces are closures of components over open interiors. The
separator P=Y^((n-1)q+1) has positive puzzle depth, and is the closure
of the central open component containing zero. The polynomial's
positive iterates are even; reflection preserves that central component.
The two selected q-step univalent pieces are attached respectively at
alpha and -alpha. Reflecting the open left component therefore gives
the open right component: its closure lies in P, is univalent onto P,
and is attached at -alpha. The two specified pieces inside P are the
ones of the source construction. Thus take U=int P, and any seed a in
the left open pullback component; -a is the right seed. No assertion
about components of a closed inverse image is required.
The source's Lemma 2.1 supplies the depth-n univalent word piece
attached at alpha and its two boundary rays. Since alpha is fixed and
belongs to the left piece, the depth-n word is the all-left word;
the two boundary rays are therefore also in Q_L. They are distinct
members of the q-cycle of dividing-point rays, hence both are fixed
under multiplication by d. This uses the actual puzzle-ray incidence,
not a hypothesis that a desired footprint is separated. The word
recursion gives f^q(Q_{bw})=Q_w, as in the proved compactification.

The chart psi is the exterior Böttcher coordinate in these source
puzzles, written as its inverse in (angle, positive logarithmic height)
coordinates, so it is injective on positive height, onto the complement
of the filled locus there, and conjugates f_c to angle/height doubling.
Only this one-step identity is assumed; chart_iterate proves its
iteration. No multisector trace or sector-count hypothesis is assumed.
The formal filledLocus is the actual zero locus of the archive's escape
potential, already identified with the bounded orbit locus.

**Proof.** chart_halfTurn derives psi(theta+1/2,h)=-psi(theta,h) from
the one-step polynomial identity: the squares of the two physical
points coincide, and equality of the points contradicts positive-height
injectivity. opposite_pullback_closures proves reflection of the open
components by connected-component maximality, then passes to closures.
Thus the two fixed rays in Q_L give two antipodal translates in Q_R,
with the same circle distance. fixed_ray_gap proves the stated lower
bound from (d-1)(alpha-beta)=0, using Mathlib's finite additive order
norm inequality on AddCircle 1. physical_footprint_image derives
surjectivity of the actual angular arrow from the actual polynomial
surjectivity, exterior invariance, and chart coverage/injectivity; no
angular surjectivity is posited. Multiplication by d is d-Lipschitz in
the circle metric (circle_nsmul_dist_le), so lifting a pair from the
suffix increases the denominator by at most d. Induction yields the
bound for every word, with the sharper initial gap from the two
physical first-level rays. circle_real_interval_dist bounds the
distance of any two points projected from a real interval by its
length. Since d>d-1, an arc of length d^(-|w|) cannot contain the
pair. The result holds independently of the real cut chosen for each
word. A common affine lift of inverse degree d^|w| would have just
such an image.

**Long-suffix strengthening.** Native left-branch injectivity and the
prefix nesting Q_Lv⊆Q_L are exactly Lemma 5.1 of
virtual_cantor_pullback_compactification.md. Each of the two actual
dividing-point boundary rays contains a positive-height germ in Q_L;
this is stronger than one-point membership and follows from the ray
boundary of the KL puzzle. No hypothesis on the radial sectors at deeper
levels is assumed. native_fixed_ray_germs proves persistence of each
germ directly: take its first-level cap H, a previous-level cap E, and
restrict to min(H,E/d); the physical image lies in the previous cylinder,
so its preimage in the next cylinder agrees with the original ray point
by injectivity on Q_L. native_prefix_gap lifts the two witnesses through
an arbitrary prefix with at most a factor d per preceding letter.
Combining with the fixed-ray gap yields the stated scaled growth;
native_unbounded_left_runs_no_uniform_rate uses the elementary lower
bound d^k≥k+1 when d≥2 to contradict a proposed uniform C. The
fixed-ray persistence itself was already observed in #156; the new
statement is the quantitative growth for arbitrary prefixes and the
unbounded-run obstruction, not a re-proof of the endpoint example.

**Earlier work and distinction.** Prior PRs #156, #193, #196, #201,
#206, #211, #221, and #285 and their referee comments were checked.
The written #156 counterexample treats real escape-depth one and
shows failure of singleton whole-trace cofinality there. The later
rank and transport results use prescribed angular trace/sector data;
#285 supplies finite periodic and late-block rank criteria.
The present result instead derives a quantitative strict phase gap
at *every nonempty native word*, for arbitrary native q and escape
depth n, with the two physical branches and actual exterior chart.
It does not recycle the special numerical example or replace the
actual footprint by a symbolic sector model.

## Dependencies

DIRECT_DECORATION_PULLBACK_COMPACTIFICATION (proved): actual separator,
selected closed pieces and word images; KL_DECORATION_ESCAPE_PUZZLE
(imported): KL §1.1, §2.1, Lemma 2.1, and the dividing-point ray cycle;
FIRST_DECORATION_SCALE_ESCAPE_ATLAS (proved): native escape geometry;
PRIME_END_RETURN (proved): exterior prime-end coordinates. The one-step
chart identity and ray incidence are those of the imported KL puzzle.
DecorationCriticalCycle.quadratic_exterior_image is a previously
compiled theorem for the actual QuadraticEscape.orbit and filledLocus.
All other inequalities and the reflection/word argument are proved here
using Lean/Mathlib. No open obligation is used as a premise.

## Boundary

This is an obstruction to the named *single common affine inverse
lift* route and the uniform constant-factor affine contraction rate, not a proof that every infinite footprint has more than
one point. The lower bound decreases with word length. It does not rule
out genuine multisector Böttcher transport or prove any remaining
prime-end cofinality or impression identification. The full ledger
obligation remains open for maintainer review; no claim about MLC.
Native input identification is supplied in the source argument above;
Lean checks the physical-cylinder implication from those imported
inputs, not the construction of the Böttcher coordinate itself.
The local environment lacks a working Git checkout/network and Lean,
so the unchanged repository CI is the kernel/check runner.
The actual contribute.py show command is run by check_target.py in
contribution intake, and the status record is untouched.

## Attribution

OpenAI ChatGPT (GPT-6.2); no human review. CC0. 
