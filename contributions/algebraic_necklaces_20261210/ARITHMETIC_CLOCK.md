# Arithmetic clock obstruction: the two genealogies cannot agree rationally

This result attacks the natural but false prospect that the angular genealogy from GENEALOGY.md descends through a rational algebraic parent map. It applies to the actual integer critical polynomials, independently of local connectivity and independently of how their complex roots are cyclically labeled.

## 1. Exact consecutive resultant law, at every dyadic target

For R=2^s with integer s≥2 put Q_n=P_n−R, n≥1. The actual Sylvester resultant satisfies

    Res(Q_n,Q_(n+1)) = (−1)^(2^(n−1)) Q_n(R−R²).

Indeed the recurrence gives the exact polynomial identity Q_(n+1)=X−(R−R²)+Q_n(P_n+R). Reduce the second argument modulo the first (monic) polynomial, or use the product over the roots of Q_n. The sign is the ordinary linear resultant sign. No approximate root products are used.

At the integer parameter x=R−R² the point R is fixed by z↦z²+x. Write Δ_n=P_n(x)−R. Then Δ_1=−R² and Δ_(n+1)=(2R+Δ_n)Δ_n. Initially v₂(Δ_1)=2s≥s+2. Whenever v₂(Δ_n)≥s+2, the factor 2R+Δ_n has exact valuation s+1: its quotient by 2^(s+1) is odd. Induction gives

    v₂(Res(Q_n,Q_(n+1))) = 2s+(s+1)(n−1)
                         = (s+1)n+s−1.

In particular, at R=16 the exact valuation is 5n+3, for every n≥1. This proves no two consecutive-level polynomials share a complex root. It is an exact dyadic quantization of a product across all pairs of actual consecutive root sets. The Lean proof adjacent_resultant_dyadic_exact states integer divisibility by precisely the indicated power, not a numerical computation of the valuation. No asymptotic Archimedean separation claim follows solely from this integer product.

## 2. Characteristic two carries a different clock

Reduction modulo 2 gives

    Q_n mod 2 = T_n(X)=X+X²+⋯+X^(2^(n−1)).

These polynomials are squarefree, because T'_n=1, and their degree is 2^(n−1). All their roots are in the field F_(2^n), because

    T_n(x)²+T_n(x)=x^(2^n)+x.

The characteristic-two root set is exactly the kernel of the absolute trace on F_(2^n). Thus Frobenius acts by squaring and its n-th power fixes every root.

Now take any map F from the T_(n+1) roots to the T_n roots that commutes with Frobenius. For y=F(x), x a T_(n+1) root, we have

    y^(2^(n+1))=F(x^(2^(n+1)))=F(x)=y,

whereas the target trace gives y^(2^n)=y. Squaring the latter yields y²=y. Hence every image lies in {0,1}. If n is odd, T_n(1)=1, so the only possible image is zero. For n≥3 the target has at least four roots and **no Frobenius-equivariant map can be surjective**.

For n=2, the target consists of the two fixed roots 0 and 1. The four source roots of T_3 consist of the fixed root 0 and one orbit of length three: any nonzero trace-zero element in F8 is outside F2 and its Frobenius orbit has length three. A Frobenius-equivariant map to a fixed target must be constant on that orbit. Therefore an exact two-to-one map is impossible at n=2 as well. n=1 is the trivial one-parent exception.

Lean: even_sample_reduction, residue_monic_degree, residue_derivative, residue_separable, trace_clock, trace_frobenius, trace_root_clock, equivariant_clock_transfer, adjacent_equivariant_image_small, roots_at_card, no_adjacent_equivariant_surjection. These statements use the actual characteristic-two reduction of the integer critical polynomial and an algebraically closed field of characteristic two. The n=2 orbit-size observation is a written corollary.

## 3. Lift to the actual characteristic-zero root sets

Classical arithmetic input: for a monic integer polynomial with squarefree mod-2 reduction, all roots lie in the maximal unramified algebraic extension of Q_2, and reduction is a bijection to the roots of the reduced polynomial in the algebraic closure of F2. Indeed take a finite unramified extension with residue field splitting the reduced polynomial. Hensel's simple-root lemma lifts each residue root uniquely; there are as many lifts as the degree, hence all roots. The Frobenius automorphism of that unramified extension lifts the squaring automorphism on its residue field. Apply this simultaneously to Q_n and Q_(n+1) in an unramified extension of degree divisible by both n and n+1.

Choose an embedding of their characteristic-zero splitting field into an algebraic closure of Q_2. Restrict the unramified Frobenius to the embedded splitting field; it preserves the field because it permutes the roots of both rational polynomials. Transporting back gives an automorphism over Q acting as the above Frobenius on the two root sets.

If a map between the complex algebraic root sets were equivariant under every Galois automorphism over Q, its transported reduction would therefore commute with squaring. Reduction is bijective on each root set, so a surjective (or exact two-to-one) map would give the forbidden residue map. In particular for every n≥3 **no rational function with rational coefficients, defined at all Q_(n+1) roots, can map them onto the Q_n roots**. For n=2 no such function can have both fibers of size two. This covers rational functions even with even denominators: the proof uses equivariance on roots and the unramified Frobenius, not coefficientwise reduction of the rational function.

The same reasoning bounds the image of any Galois-equivariant map into Q_n roots by two roots, and by one for odd n. No assertion is made that the geometric parent assignment preserves Galois or that it should: the theorem proves that it cannot. The characteristic-zero lift is a written application of the standard unramified-extension and Hensel theory, not a kernel-formalized p-adic development. The finite residue obstruction and resultant are the explicit Lean core.

## 4. The larger clock mismatch

For arbitrary m,n with n≥3, a Frobenius-compatible surjection from T_m roots to T_n roots implies n divides m. Every image is fixed by both the n-th and m-th powers of Frobenius, hence belongs to F_(2^g) with g=gcd(m,n). The entire target has 2^(n−1) elements. If n does not divide m, then g≤n/2 and 2^g<2^(n−1), impossible.

Conversely when n divides m, the relative field trace F_(2^m)→F_(2^n) restricts to a surjective map between the two absolute-trace kernels. Finite-field trace is a nonzero surjective linear functional, and absolute trace is transitive. Its fibers have cardinality 2^(m−n). This gives an exact Frobenius-compatible regular-fiber map at divisibility times in the residue model, not a rational characteristic-zero parent construction. These general clock and converse statements are written finite-field corollaries of the standard finite-field subfield and trace theorems; the explicit Lean no-surjection theorem currently covers adjacent times.

Thus there are two distinct clocks:
* geometric angular parenthood is degree doubling at **consecutive** iteration times;
* a surjective characteristic-two algebraic descent must respect **divisibility** of iteration times (n≥3).

A rational readout cannot erase that distinction. This rules out a concrete route to the remaining uniform signed secant cancellation theorem: trying to express the actual angular parent as a universal rational function of its child, thereby collapsing the two-parameter secants to an iteration of a single rational map. It does not rule out multivalued correspondences, complex analytic branch choices, rational functions with nonrational coefficients, or a separate marked phase coordinate.

No proof of H4 or MLC is claimed. No priority claim for the classical resultant, Hensel or finite-field facts. The actual consecutive critical-polynomial valuation and clock incompatibility are the specific proposed synthesis. The Lean file imports Mathlib's real Sylvester resultant and actual archive orbitPoly; CI must confirm the proof source. No human review.
