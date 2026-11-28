# Candidate retained for formalization — recurrent footprint collision

This is a pre-formalization statement. No Lean result or CI pass is yet claimed.

## Actual-family candidate theorem

For the quadratic family `f_c(z)=z²+c` let `P_n(c)=f_c^n(0)`
and `M={c ∈ ℂ : (P_n(c)) is bounded}`. Define the *unlabelled
postcritical recurrent footprint*
`Ω(c)=⋂_{N≥0} closure({P_n(c):n≥N})`.
This uses the entire asymptotic critical orbit, not finite portrait
walls, arithmetic of center periods, dynamical sampling scales, metric
fiber diameters, cross-ratio jets, or identities between the orbits of
two parameters.

**Theorem A (actual recurrence-spectrum rigidity).**
For all `c,d∈M`, if `Ω(c)=Ω(d)`, then `c=d`.
The same conclusion holds under the strictly weaker existence of any
nonempty compact `K⊆Ω(c)∩Ω(d)` satisfying
`f_c(K)=K=f_d(K)`; no labelled orbit correspondence is needed.

**Theorem B (actual-family MLC criterion).**
Let `q:M→Y` be continuous, surjective and monotone, where `Y` is a
Hausdorff locally connected space. Fix `c∈M` and suppose
`Ω(d)=Ω(c)` for all `d∈q⁻¹(q(c))`.
Then `q⁻¹(q(c))={c}` and `M` is locally connected at `c`, with an
open connected neighborhood basis in the *actual* Mandelbrot set.
A weaker version replaces footprint equality by the shared-recurrent
core certificate in Theorem A, one `K_d` per fiber point.

Both statements quantify over genuine critical orbits. No statement
asserts that the canonical pinched-disk quotient has this unlabelled
omega-footprint constancy.

## Proof idea

Boundedness makes `Ω(c)` nonempty and compact. In discrete-time
continuous dynamics its invariance is two-sided at the set level:
`f_c(Ω(c))=Ω(c)`, including **surjectivity on the omega-limit set**.
If two maps send the same compact `K` onto itself, then
`K = {z²:z∈K}+c = {z²:z∈K}+d`. Thus `K+(d-c)=K`.
No nonempty bounded set can equal a nonzero translate of itself:
the orbit of any point under that translation would be unbounded.
Hence `d=c`. The existing closed monotone quotient theorem converts
the singleton fiber into local connectivity at the actual parameter.

There is no secant equation, no telescoping/cohomological comparison
of two critical orbits, and no map intertwining two polynomial
generators. The new proposed **pattern** is to use an *unlabelled
recurrent set* as a complete invariant for the normalized quadratic
constant term, then ask when a combinatorial quotient preserves it.

## Primary-source novelty pre-check and discarded variants

* Schleicher, *On Fibers and Local Connectivity of Mandelbrot and
  Multibrot Sets* (1999), https://arxiv.org/abs/math/9902155,
  proves existing pointwise implications from trivial fibers and
  classical cases. It does not state this recurrent-footprint test.
* Pakovich, *On polynomials sharing preimages of compact sets and
  related questions*, GAFA 18 (2008), Thms. 3–4,
  https://arxiv.org/abs/math/0603452, studies **completely invariant**
  compact sets `f⁻¹(K)=K` and Julia-set coincidence. Actual critical
  omega-limit sets need not be backward invariant and may be singletons;
  those theorems do **not directly imply** Theorem A.
* The basic invariant-omega-limit lemma and compact-set translation
  obstruction are classical supporting facts. No originality is
  claimed for either in isolation.
* The rejected finite sign-wall separator from closed PR #283 uses the
  intermediate value property; Theorem A instead uses actual
  postcritical asymptotic recurrence and invariant-set *surjectivity*.
* The archive already has an MLC criterion using two-parameter
  mixed susceptibility and another using intertwining two maps;
  neither is used here.
* Theorem B is a **conditional criterion**, not an unconditional
  MLC statement. It is not a new case of the Feigenbaum,
  finitely-renormalizable or primitive results.

**Pre-check verdict:** provisionally retain only the complete
actual-family omega-footprint formulation with the proved MLC endpoint;
reject a bare 'common compact invariant set' lemma as an
abstract generality. The bounded literature search does not establish
priority. The novel step under test is precisely whether this
unlabelled critical-recurrence fingerprint gives a useful alternative
not reducing to existing combinatorial conjugacy hypotheses.

## What remains

To compile in the repository: (a) define `Ω` from real quadratic
iterates, (b) prove nonempty compact and **onto** invariance, (c)
prove uniqueness and MLC endpoint without forbidden Lean trust escapes.
Even after Lean, *fiber-wise omega-footprint agreement* for any
new infinitely renormalizable parameter class would remain entirely
unproved. Without such a bridge, this is a conditional rigidity test,
not a new verified MLC parameter class.
