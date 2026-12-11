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


## 5. All-pairs resultant law (stronger than the adjacent obstruction)

The preceding adjacent formula is the gcd-one instance of a more rigid arithmetic law. Let R be **any nonzero integer** with v₂(R)=s≥2 (not necessarily positive or a power of two). For distinct positive iteration levels n,m put g=gcd(n,m), h=min(n,m). Define

    N_t = Σ_(d|t) μ(t/d) 2^(d−1),

where μ is the integer Möbius function. N_t is the number of residues whose actual characteristic-two critical orbit has exact return period t. Then the written argument gives the exact formula

    v₂(Res(P_n−R, P_m−R))
      = Σ_(t|g) N_t [ (h/t)(s+t) + s−1 ].                 (★)

The adjacent result follows because g=1 and N_1=1. For all distinct levels the resultant is nonzero. No complex root geometry or MLC is used in (★).

### Proof

Use the simultaneous unramified Hensel lift from Section 3 for the two actual monic polynomials, so every root is integral, normalized v₂ is integer-valued, and reduction is bijective on each root set. Assume n<m by symmetry of valuation. At a root p of P_n−R whose reduction α is not a root of T_m, P_m(p)−R is a unit and contributes zero to the resultant valuation.

For a shared reduction α, the map z↦z²+α on its finite field has a periodic critical orbit starting at zero; let t be its least positive return time. Since zero returns at both n and m, t divides g. Conversely every residue of exact return time t|g is shared. All intermediate orbit values at times 1,...,t−1 are nonzero. For every t, exactly 2^(t−1) residues have return time dividing t, by the trace polynomial's degree and separability. Finite divisor inversion gives the displayed N_t.

Work at this particular lifted parameter p. Write f(z)=z²+p, F=f^t, and u_k=F^k(0). The map F takes the maximal ideal of the unramified ring into itself. For z,w in that ideal, the exact quadratic factorization gives

    F(z)−F(w) = (z−w)(z+w) ∏_(j=1)^(t−1) (f^j(z)+f^j(w)).

At each intermediate j the two values reduce to the same nonzero critical-orbit value, so are units. Their difference is divisible by 4: at the first step both z−w and z+w are divisible by 2; subsequent differences stay divisible by 4 because the orbit remains integral. Thus each intermediate sum has valuation exactly 1 (it equals twice a unit plus a multiple of 4). We obtain the exact local law, in valuation notation with v₂(0)=∞,

    v₂(F(z)−F(w)) = v₂(z−w)+v₂(z+w)+(t−1).             (1)

The same identity in the normalized nonarchimedean norm is formalized for the actual quadratic block in NecklaceLocalClock.quadratic_block_norm.

Let a=n/t, b=m/t; u_a=R≠0. In particular u_1≠0. Write s0=v₂(u_1)≥1. By (1), successive-return differences starting with u_2−u_1 have valuation at least 2s0+t−1>s0. The formula is strictly contractive on the maximal ideal. Inductively u_k has valuation s0 for every k≥1: a difference of valuation >s0 cannot change that valuation, and the next difference is still smaller in norm. Because u_a=R, s0=s.

Put δ_k=u_(k+1)−u_k. The initial positive-index difference satisfies v₂(δ_1)=2s+t−1. For k≥1, its valuation is strictly greater than s+1 (s≥2). The sum u_(k+1)+u_k=2u_k+δ_k therefore has valuation exactly s+1. By (1),

    v₂(δ_(k+1))=v₂(δ_k)+(s+t).

So, for k≥1,

    v₂(δ_k)=2s+t−1+(k−1)(s+t).

These are all finite and strictly increasing. The nonarchimedean triangle equality for unequal valuations says that a sum with a unique smallest valuation has exactly that valuation. For b>a≥1,

    v₂(u_b−u_a)=v₂(δ_a)
                = (n/t)(s+t)+s−1.

The local clock module formalizes the exact return norm, successive difference formula, and the unequal-norm telescoping step. Its input is a normed ultrametric field with norm(2)=1/2 and the actual intermediate unit conditions; Hensel/residue lifting and the conversion from local norm to the sum of integer resultant valuations are the written arithmetic bridge.

Finally the monic resultant is the product of P_m(p)−R over all P_n−R roots. Nonshared reductions contribute zero valuation; exactly N_t shared reductions have exact period t for each t|g. Sum the local formula. This proves (★), including absence of coincident roots. It also shows that for fixed n, the valuation for m>n depends on m **only through gcd(n,m)**. In particular it is exactly constant for all m>n coprime to n. This is a rigid arithmetic cross-scale interaction, not a statement about the Archimedean size of any individual angular genealogy edge.

### Exact independent regression

Run python contributions/algebraic_necklaces_20261210/check_arithmetic_clock.py. It computed 168 actual integer polynomial resultants by SymPy for all distinct pairs 1≤n<m≤7 and targets R in {4,8,12,16,20,24,32,48}; each exact 2-adic valuation agreed with (★). It also checked 3840 adjacent-clock instances for s=2,...,16 and n=1,...,256 by exact modular iteration, without expanding enormous integers. Both runs passed locally. No finite experiment establishes (★); the proof is the argument above.

The all-pairs formula is not yet a complete kernel theorem of the integer resultant: the actual ultrametric block core has Lean proof source, whereas the unramified lifting and finite divisor census have the explicit written proofs. Final-head kernel verification and independent specialist review are still required. No claim that this arithmetic law forces the uniform complex secant cancellation needed for MLC.
