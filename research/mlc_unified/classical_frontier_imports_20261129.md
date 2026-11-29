# Classical theorem imports — 2026-11-29

Integration-only source addendum to the 2026-07-27 ledger. All 465 pre-existing rows, statements, statuses, dependencies and hypotheses remain unchanged. The new rows have no ledger prerequisite edges and no existing row has been rewired. The new total is 476 (45 imported, 316 proved, 115 open).

Motivation: the import boundaries of [PR #306](https://github.com/dovvnloading/loops-research-archive/pull/306), [PR #310](https://github.com/dovvnloading/loops-research-archive/pull/310) and [PR #303](https://github.com/dovvnloading/loops-research-archive/pull/303). The first six imports concern the classical dynamical and parameter-plane inputs; the remaining five record classical analysis used in the inverse-graph/compactness discussion. An import does not prove that a native object satisfies its hypotheses. The referee's objections about native geometric realization, marked topology, H3 coercivity and uniform inverse radii remain unresolved. These are published source statements, not new research claims or Lean proofs of the classical theorems. Statements below are paraphrased with hypotheses retained. This fresh submission supersedes closed [PR #312](https://github.com/dovvnloading/loops-research-archive/pull/312#issuecomment-7251440445). The erroneous angle-zero parenthetical is corrected in all statement mirrors. Each of the eleven numbered statements and relevant definitions was compared with the published text. Page scans were inspected where retrievable; Rudin's Real and Complex Analysis was checked against the digitized text of the third edition because the PDF page images could not be retrieved. The cross-checks below are source verification, not a claim that the native-object hypotheses are established. AI: OpenAI GPT-6.2; no new independent human review.

## schleicher-rational-parameter-ray-landing

**Statement.** For f_c(z)=z^2+c and the angle map D(t)=2t mod 1 on R/Z, a parameter ray with periodic angle t lands at a parabolic parameter; the dynamical ray of angle t lands on its parabolic orbit and is a characteristic ray of that orbit. Conversely each parabolic parameter has two landing parameter rays with periodic angles, namely the characteristic angles of the parabolic orbit, counting the single ray at c=1/4 twice as angles 0 and 1. This angle class is fixed by D and belongs to the periodic case. A parameter ray with strictly preperiodic angle t (eventually periodic but not periodic under D) lands at a Misiurewicz parameter, and the dynamical ray of angle t lands at its critical value. Conversely each Misiurewicz parameter has a positive finite number of landing parameter rays with strictly preperiodic angles, exactly the angles of dynamical rays landing at its critical value.

**Source.** Dierk Schleicher, *Rational parameter rays of the Mandelbrot set*, Astérisque 261 (2000), 405–443, Theorem 1.1, p. 407, including the following parenthesis; definitions in §2, p. 409. [Published theorem](https://www.numdam.org/article/AST_2000__261__405_0.pdf#page=4).

**Scope.** Douady–Hubbard's structure theorem as proved by Schleicher. Parts (1)–(2) concern periodic angles, including 0=1 in R/Z (exact period one, landing at the parabolic c=1/4); parts (3)–(4) concern strictly preperiodic angles. Section 2 classifies rationals in lowest terms by odd (periodic) versus even (strictly preperiodic) denominator. In particular 0=0/1 is NOT in the Misiurewicz case. No irrational-angle landing or native puzzle identification.

## milnor-rational-dynamical-ray-landing

**Statement.** For a complex polynomial of degree d >= 2 with connected filled Julia set, a dynamical external ray at an angle periodic under multiplication by d lands at a repelling or parabolic periodic point. If its angle is rational but not periodic under multiplication by d, the ray lands at an eventually periodic point which is not periodic.

**Source.** John Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160, Princeton University Press (2006), Theorem 18.10, p. 195 ([published page](https://ic.unicamp.br/~stolfi/EXPORT/papers/by-tag/papers/aa/00-DOCS/Dynamics_in_one_complex_variable.pdf#page=204)); see also Dierk Schleicher, *Rational parameter rays of the Mandelbrot set*, Astérisque 261 (2000), 405–443, §2, p. 409. [Schleicher](https://www.numdam.org/item/AST_2000__261__405_0/).

**Scope.** The paragraph immediately before 18.10 assumes connected K, not local connectivity. The two sentences of the theorem distinguish periodic angles from rational nonperiodic angles; the latter land at strictly preperiodic points. No converse or equality of ray and point periods is claimed.

## milnor-bottcher-connected-polynomial

**Statement.** Let f be a polynomial of degree d >= 2 and K its filled Julia set. If every finite critical point lies in K, then K and J=boundary(K) are connected, and C minus K admits a conformal isomorphism to the exterior of the closed unit disk conjugating f to w -> w^d. For monic f the Böttcher isomorphism can be normalized by phi(z)/z -> 1 at infinity. If a finite critical point lies outside K, K and J both have uncountably many components.

**Source.** John Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160, Princeton University Press (2006), Theorem 9.5, p. 96, and its proof with equation (9:5), p. 98. [Published theorem](https://ic.unicamp.br/~stolfi/EXPORT/papers/by-tag/papers/aa/00-DOCS/Dynamics_in_one_complex_variable.pdf#page=105).

**Scope.** Both alternatives of 9.5 were checked, as was the monic normalization at infinity in (9:5). For f_c(z)=z^2+c the global exterior isomorphism hypothesis is 0 in K_c. No extension to the Julia boundary is asserted.

## douady-hubbard-tuning-embedding

**Statement.** For every nontrivial quadratic orbit portrait P (a realized portrait of valence at least two, or the zero portrait {{0}}), the Douady–Hubbard tuning correspondence c' -> P*c' embeds M continuously into M with image the small copy P*M. For P other than the zero portrait, P*(1/4) is the root of the P-wake; the zero portrait acts as identity on M. There is a unique composition operation on nontrivial orbit portraits with (P*Q)*c' = P*(Q*c') for every such P,Q and c' in M. The nontrivial portraits with this composition form a free monoid, with the zero portrait as its identity.

**Source.** Adrien Douady and John H. Hubbard, tuning theorem as stated in John Milnor, *Periodic orbits, externals rays and the Mandelbrot set: an expository account*, Astérisque 261 (2000), 277–333, Theorem 8.2, p. 321, preceding construction p. 320, and definition of nontrivial portrait p. 282. [Published theorem](https://smf.emath.fr/system/files/filepdf/AST_2000__261__277_0.pdf#page=46).

**Scope.** The definition on p. 282 includes the zero portrait, even though its valence is one. The construction on p. 320 uses a connected degree-two polynomial-like restriction of the ray-period iterate, hybrid equivalent to the uniquely defined quadratic f_c', away from the root and zero-portrait special cases; p. 321 gives those special conventions and states the embedding, composition and free-monoid assertions. Milnor credits Douady–Hubbard and does not supply the proof of 8.2. No native marked atlas is certified.

## douady-tuning-binary-angle-substitution

**Statement.** Let W be a hyperbolic component of the Mandelbrot set of period k whose root has two distinct external arguments theta_minus < theta_plus. Write their periodic binary expansions using k-bit blocks A and B, respectively. If a parameter ray at angle t lands at x in M, replace each binary digit of an expansion of t by A for 0 and B for 1; the resulting binary angle is an external argument of the parameter obtained by tuning x by W. At dyadic inputs either binary expansion can be used.

**Source.** Adrien Douady, *Algorithms for computing angles in the Mandelbrot set*, in *Chaotic Dynamics and Fractals*, Academic Press (1986), 155–168, Theorem 2, pp. 160–163. [Chapter scan](https://websites.umich.edu/kochsc/douady.pdf). See also Saeed Zakeri, *External rays and the real slice of the Mandelbrot set*, Ergodic Theory and Dynamical Systems 23 (2003), §2, equation (2.2).

**Scope.** Theorem 2 on pp. 160 and 162 specifies the period-k binary blocks and substitution digit by digit. The remark on p. 163 permits the two binary expansions of a dyadic angle and says the resulting accesses need not exhaust those of the tuned point. The row is restricted to a root with distinct characteristic angles and an existing landing argument.

## milnor-orbit-portrait-wake

**Statement.** Suppose some quadratic polynomial f_c0 has a periodic orbit with realized orbit portrait P of valence at least two. Let theta_minus and theta_plus be the angles bounding its characteristic critical-value sector, ordered in (0,1). The corresponding parameter rays land at one parameter r_P and together with r_P separate the plane into two open components; there is a wake W_P among these such that f_c has a repelling orbit of portrait P exactly for c in W_P, and a parabolic orbit of portrait P exactly for c=r_P.

**Source.** John Milnor, *Periodic orbits, externals rays and the Mandelbrot set: an expository account*, Astérisque 261 (2000), 277–333, Theorem 1.2, p. 280. [Published theorem](https://smf.emath.fr/system/files/filepdf/AST_2000__261__277_0.pdf#page=5).

**Scope.** The paragraph before 1.2 supplies the realized portrait of valence >=2 and ordered critical-value-sector angles. The theorem gives the common landing, two open regions, and both if-and-only-if assertions (repelling wake and parabolic root). No native finite puzzle incidence is certified.

## curgus-mascioni-root-multiset-continuity

**Statement.** Fix an integer n >= 1. On monic complex polynomials of degree n use the maximum of the absolute differences of corresponding coefficients as distance. On multisets of n complex numbers use the minimum, over permutations of enumerations with multiplicities, of the maximum paired absolute distance. The map assigning to each polynomial its root multiset, counting multiplicity, is a homeomorphism between these metric spaces.

**Source.** Branko Ćurgus and Vania Mascioni, *Roots and polynomials as homeomorphic spaces*, Expositiones Mathematicae 24 (2006), 81–95, Theorem 4.4, p. 91; metric definitions (2.1), p. 84, and (3.1), p. 85. [Published article](https://doi.org/10.1016/j.exmath.2005.07.001) · [Author's copy](https://faculty.curgus.wwu.edu/Papers/25RootsPolysHomSp.pdf).

**Scope.** Theorem 4.4 concerns the root multiset homeomorphism, with precisely the maximum coefficient metric and permutation-minimum maximum root distance of (2.1) and (3.1). Fixed degree and monicity are required; no global continuous root enumeration or marked inverse-graph matching.

## munkres-tychonoff-product-compactness

**Statement.** For any family of compact topological spaces, their Cartesian product equipped with the product topology is compact.

**Source.** James R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), Theorem 37.3, p. 234 (Tychonoff theorem). [Published page](https://math.ucr.edu/~res/math205B-2018/Munkres%20-%20Topology.pdf#page=251).

**Scope.** Theorem 37.3 requires compact factors and the product topology, not the box topology. No sequential compactness for an arbitrary product or identification with the archive's marked topology.

## rudin-arzela-ascoli

**Statement.** Let K be a compact metric space and (f_n) a pointwise bounded, equicontinuous sequence of complex-valued continuous functions on K. Then the sequence is uniformly bounded and has a subsequence converging uniformly on K.

**Source.** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill (1976), Theorem 7.25, p. 158. [Published text](https://www.cs.mcgill.ca/~akroit/math/analysis/Rudin%20Principles%20of%20Mathematical%20Analysis.pdf).

**Scope.** The two conclusions (a) uniform boundedness and (b) a uniformly convergent subsequence match 7.25; the compact metric domain, continuous functions, pointwise boundedness and equicontinuity are retained.

## rudin-holomorphic-locally-uniform-limit

**Statement.** Let Omega be open in C and let f_n be holomorphic on Omega. If f_n converges to f uniformly on each compact subset of Omega, then f is holomorphic on Omega and f_n' converges to f' uniformly on each compact subset of Omega.

**Source.** Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Theorem 10.28, p. 214. [Digitized third edition](https://djvu.online/file/NKmAEzkLVs8Io).

**Scope.** The theorem requires a common open domain and convergence on each compact subset, and concludes holomorphicity and convergence of first derivatives on each compact subset. It does not ensure a nonconstant limit or a uniform inverse radius.

## rudin-holomorphic-open-mapping

**Statement.** Let Omega be an open connected subset of C, f holomorphic and nonconstant there, z0 in Omega, w0=f(z0), and m the order of vanishing of f-w0 at z0. There exist an open neighborhood V of z0 contained in Omega, a radius r>0 and a holomorphic bijection phi from V onto the disk of radius r centered at 0, with derivative nowhere zero on V, such that f(z)=w0+phi(z)^m throughout V. In particular phi(z0)=0; f maps V minus {z0} exactly m-to-one onto the punctured disk of radius r^m centered at w0. The image f(Omega) is open (and f is an open map).

**Source.** Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Theorem 10.32, p. 216. [Digitized third edition](https://djvu.online/file/NKmAEzkLVs8Io).

**Scope.** Parts (a) and (b) give the power factorization and invertible holomorphic coordinate with nonvanishing derivative; the following sentence gives the exact punctured-disk multiplicity and open image. Applying it locally yields openness. Nonconstancy and connectedness matter; there is no prescribed uniform inverse radius.

