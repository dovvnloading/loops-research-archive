# Classical theorem imports — 2026-11-29

Integration-only source addendum to the 2026-07-27 ledger. All 465 pre-existing rows, statements, statuses, dependencies and hypotheses remain unchanged. The new rows have no ledger prerequisite edges and no existing row has been rewired. The new total is 476 (45 imported, 316 proved, 115 open).

Motivation: the import boundaries of [PR #306](https://github.com/dovvnloading/loops-research-archive/pull/306), [PR #310](https://github.com/dovvnloading/loops-research-archive/pull/310) and [PR #303](https://github.com/dovvnloading/loops-research-archive/pull/303). The first six imports concern the classical dynamical and parameter-plane inputs; the remaining five record classical analysis used in the inverse-graph/compactness discussion. An import does not prove that a native object satisfies its hypotheses. The referee's objections about native geometric realization, marked topology, H3 coercivity and uniform inverse radii remain unresolved. These are published source statements, not new research claims or Lean proofs of the classical theorems. Statements below are paraphrased with hypotheses retained.

## schleicher-rational-parameter-ray-landing

**Statement.** For f_c(z)=z^2+c, every parameter ray at an angle periodic under doubling lands at a parabolic parameter, where the dynamical ray of that angle is characteristic. Each parabolic parameter other than 1/4 has exactly two periodic parameter rays landing there, at the characteristic angles; at 1/4 the angles 0 and 1 denote the same ray. Every parameter ray at a strictly preperiodic angle lands at a Misiurewicz parameter (0 is strictly preperiodic), and the corresponding dynamical ray lands at the critical value. At each Misiurewicz parameter, finitely many (at least one) parameter rays land, with precisely the angles of the dynamical rays landing at the critical value.

**Source.** Dierk Schleicher, *Rational parameter rays of the Mandelbrot set*, Astérisque 261 (2000), 405–443, Theorem 1.1, p. 407. [Published text](https://www.numdam.org/item/AST_2000__261__405_0/).

**Scope.** Douady–Hubbard's structure theorem as proved by Schleicher; angles are in R/Z. No irrational-angle landing or native puzzle identification.

## milnor-rational-dynamical-ray-landing

**Statement.** For a complex polynomial of degree d >= 2 with connected filled Julia set, a dynamical external ray at an angle periodic under multiplication by d lands at a repelling or parabolic periodic point. A dynamical ray at a strictly preperiodic angle lands at a preperiodic point whose eventual periodic orbit is repelling or parabolic.

**Source.** John Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160, Princeton University Press (2006), Theorem 18.10 (Rational Rays Land); see also Dierk Schleicher, *Rational parameter rays of the Mandelbrot set*, Astérisque 261 (2000), 405–443, §2, p. 409. [Schleicher](https://www.numdam.org/item/AST_2000__261__405_0/).

**Scope.** Connectedness ensures unbroken global rays; the angle period need not equal the point period.

## milnor-bottcher-connected-polynomial

**Statement.** Let f be a polynomial of degree d >= 2 and K its filled Julia set. If every finite critical point lies in K, then K and J=boundary(K) are connected, and C minus K admits a conformal isomorphism to the exterior of the closed unit disk conjugating f to w -> w^d. For monic f the Böttcher isomorphism can be normalized by phi(z)/z -> 1 at infinity. If a finite critical point lies outside K, K and J both have uncountably many components.

**Source.** John Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160, Princeton University Press (2006), Theorem 9.5 and its proof, equation (9:5), §9.

**Scope.** For f_c(z)=z^2+c the global exterior isomorphism hypothesis is 0 in K_c. No extension to the Julia boundary is asserted.

## douady-hubbard-tuning-embedding

**Statement.** For each nontrivial quadratic orbit portrait P (a realized portrait of valence at least two, or the zero portrait), the Douady–Hubbard tuning map c' -> P*c' is a continuous embedding of M into M with image the small Mandelbrot copy P*M. The zero portrait acts as identity; the input 1/4 is sent to the root of the P-wake. There is a unique composition of nontrivial portraits satisfying (P*Q)*c' = P*(Q*c') for all P,Q,c' in their respective domains, making the portraits a free monoid with zero portrait as identity.

**Source.** Adrien Douady and John H. Hubbard, tuning theorem as stated in John Milnor, *Periodic orbits, externals rays and the Mandelbrot set: an expository account*, Astérisque 261 (2000), 277–333, Theorem 8.2, pp. 320–321. [Published account](https://www.numdam.org/item/AST_2000__261__277_0/).

**Scope.** Milnor defines tuning via the connected degree-two polynomial-like restriction of the iterate of ray period n hybrid equivalent to f_c', away from the root and zero-portrait special cases. He credits Douady–Hubbard and states that the proof is beyond his account. No native marked atlas is certified.

## douady-tuning-binary-angle-substitution

**Statement.** Let W be a hyperbolic component of the Mandelbrot set of period k whose root has two distinct external arguments theta_minus < theta_plus. Write their periodic binary expansions using k-bit blocks A and B, respectively. If a parameter ray at angle t lands at x in M, replace each binary digit of an expansion of t by A for 0 and B for 1; the resulting binary angle is an external argument of the parameter obtained by tuning x by W. At dyadic inputs either binary expansion can be used.

**Source.** Adrien Douady, *Algorithms for computing angles in the Mandelbrot set*, in *Chaotic Dynamics and Fractals*, Academic Press (1986), 155–168, Theorem 2, pp. 160–163. [Chapter scan](https://websites.umich.edu/kochsc/douady.pdf). See also Saeed Zakeri, *External rays and the real slice of the Mandelbrot set*, Ergodic Theory and Dynamical Systems 23 (2003), §2, equation (2.2).

**Scope.** Forward substitution for an existing external argument; it need not produce every access to the tuned point.

## milnor-orbit-portrait-wake

**Statement.** Suppose some quadratic polynomial f_c0 has a periodic orbit with realized orbit portrait P of valence at least two. Let theta_minus and theta_plus be the angles bounding its characteristic critical-value sector, ordered in (0,1). The corresponding parameter rays land at one parameter r_P and together with r_P separate the plane into two open components; there is a wake W_P among these such that f_c has a repelling orbit of portrait P exactly for c in W_P, and a parabolic orbit of portrait P exactly for c=r_P.

**Source.** John Milnor, *Periodic orbits, externals rays and the Mandelbrot set: an expository account*, Astérisque 261 (2000), 277–333, Theorem 1.2, p. 280. [Published account](https://www.numdam.org/item/AST_2000__261__277_0/).

**Scope.** The portrait is assumed realized, not an arbitrary list of rational angles. No native finite puzzle incidence is certified.

## curgus-mascioni-root-multiset-continuity

**Statement.** Fix an integer n >= 1. On monic complex polynomials of degree n use the maximum of the absolute differences of corresponding coefficients as distance. On multisets of n complex numbers use the minimum, over permutations of enumerations with multiplicities, of the maximum paired absolute distance. The map assigning to each polynomial its root multiset, counting multiplicity, is a homeomorphism between these metric spaces.

**Source.** Branko Ćurgus and Vania Mascioni, *Roots and polynomials as homeomorphic spaces*, Expositiones Mathematicae 24 (2006), 81–95, Theorem 4.4, p. 91. [Published article](https://doi.org/10.1016/j.exmath.2005.07.001) · [Author's copy](https://faculty.curgus.wwu.edu/Papers/25RootsPolysHomSp.pdf).

**Scope.** Fixed degree and monicity are required; no global continuous root enumeration or marked inverse-graph matching.

## munkres-tychonoff-product-compactness

**Statement.** For any family of compact topological spaces, their Cartesian product equipped with the product topology is compact.

**Source.** James R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), Theorem 37.3, p. 234 (Tychonoff theorem).

**Scope.** No sequential compactness for an arbitrary product, or identification with the archive's marked topology.

## rudin-arzela-ascoli

**Statement.** Let K be a compact metric space and (f_n) a pointwise bounded, equicontinuous sequence of complex-valued continuous functions on K. Then the sequence is uniformly bounded and has a subsequence converging uniformly on K.

**Source.** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill (1976), Theorem 7.25, pp. 146–147.

**Scope.** Pointwise boundedness and equicontinuity on a compact metric domain are hypotheses.

## rudin-holomorphic-locally-uniform-limit

**Statement.** Let Omega be open in C and let f_n be holomorphic on Omega. If f_n converges to f uniformly on each compact subset of Omega, then f is holomorphic on Omega and f_n' converges to f' uniformly on each compact subset of Omega.

**Source.** Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Theorem 10.28, p. 214.

**Scope.** The theorem does not ensure a nonconstant limit or a uniform inverse radius.

## rudin-holomorphic-open-mapping

**Statement.** Let Omega be a region in C and f a nonconstant holomorphic function on Omega. At z0 in Omega, write w0=f(z0) and let m be the order of the zero of f-w0 at z0. There is a neighborhood V of z0 and a conformal coordinate phi mapping V onto a disk centered at 0, with phi(z0)=0 and f(z)=w0+phi(z)^m on V. Consequently f is an open map.

**Source.** Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Theorem 10.32, pp. 215–216.

**Scope.** Nonconstancy and connectedness matter; the theorem gives no prescribed uniform inverse radius.

