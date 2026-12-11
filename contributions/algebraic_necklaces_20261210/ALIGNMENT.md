# Phase-sensitive Fourier calibration of the actual root matching

This is the positive side of the arithmetic obstruction in PHASE_FIELD.md. The finite inequalities below are explicit Lean proof sources, and the identification with the actual cyclic root geometry uses the written analytic argument. No uniform angular continuity or MLC is assumed.

## 1. Exact first two Laurent coefficients at every finite level

For n≥2 let d=2^(n−1). The actual monic critical polynomial has top three coefficients

    P_n(c)=c^d+(d/2)c^(d−1)+d(d−2)/8 c^(d−2)+lower terms.

At n=2 this is c²+c. Squaring doubles the second coefficient and sends the third coefficient a₂ to a₁²+2a₂; the added c has degree below the top three at every subsequent step. Induction gives the displayed formula. Thus the normalized analytic d-th root of P_n at infinity has expansion

    Φ_n(c)=P_n(c)^(1/d)=c+1/2−1/(8c)+O(c^(-2)).

Indeed comparison of the first two coefficients in Φ_n^d=P_n forces A=1/2 and B=−1/8. Lean normalized_root_two_jet proves this last finite algebraic implication. Invert the series and put r_n=16^(1/d). The actual inverse lemniscate map at target 16 is

    Ψ_n(w)=r_n w−1/2+(1/(8r_n))w^(-1)+O(w^(-2)).

It is univalent on a neighborhood of the circle by the argument of NOTE.md. Consequently its first positive and negative complex Fourier coefficients on the unit circle are exactly r_n and 1/(8r_n). This is not an assertion about boundary continuity of the limiting Mandelbrot map.

## 2. Discrete sampling preserves these two harmonics asymptotically

Let p_j=b_(n,j), q_k=b_(n+1,k), with d and 2d roots respectively, and define

    G_n(θ)=p_floor(d θ/(2π)).

At radius 16 the collar proof of COLLAR_ACTION.md applies with physical band 12≤|P_n|≤64/3, which is disjoint across n. If e_n is the area of that band, then e_n→0 and the elementary arc diameters satisfy Σ_j D_j²≤16π e_n. Thus the normalized circular L² distance between G_n and Ψ_n is at most sqrt(16π e_n/d).

For either sign ±, integration on the elementary arcs gives the exact step Fourier coefficient as the discrete root coefficient multiplied by κ_d^±=(d/(2π))∫_0^(2π/d)exp(∓it)dt. The multipliers converge to 1, and Cauchy–Schwarz bounds the difference from the true finite inverse coefficient by sqrt(16π e_n/d). It follows that

    M_n^+ = (1/d) Σ_j p_j exp(−2πij/d) → 1,
    M_n^- = (1/d) Σ_j p_j exp(+2πij/d) → 1/8.

No sampled root approximation is needed in this argument. Conjugation symmetry p_(-j)=conj(p_j) makes both discrete moments real in the canonical labeling. For all sufficiently late n the first moment M_n^+ is positive and has larger magnitude than M_n^-. Therefore the canonical orientation and starting phase can be recovered from a cyclic order known only up to dihedral relabeling: choose the orientation with larger first-harmonic magnitude, then the unique cyclic shift making the first harmonic positive real. Multiplicative phases for distinct shifts are distinct; no uniform boundary modulus is required.

## 3. Energy separates the geometric phase from cyclicly misaligned transport

Represent a child by (j,s), j∈Z/d, s∈{0,1}, with its actual index 2j+s. On this set use the unit weight

    w_(j,s)=exp(−2πij/d) exp(−πis/d).

Use normalized moments (divide by 2d). Let C be the weighted child moment, A the moment of the canonical parent assignment p_j, and B_a the moment of the shifted assignment p_(j+a). Then

    C=M_(n+1)^+,
    A=λ_d M_n^+,   λ_d=(1+exp(−πi/d))/2,
    B_a χ(a)=A,   χ(a)=exp(−2πia/d).

The rotation identity follows by the finite permutation j↦j+a; its general character version is Lean rotation_moment. For any two arrays u,v, the finite norm triangle inequality and Cauchy–Schwarz give

    |mean[w(u−v)]|² ≤ mean[|u−v|²].

This is Lean moment_cost_bound. Put E_a=Σ_(j,s)|q_(2j+s)−p_(j+a)|², actual total squared cost; M_a=E_a/(2d). Applying the moment bound to the zero and shifted assignments gives |C−A|²≤M_0 and |C−B_a|²≤M_a. Since |χ(a)|=1 and B_a χ(a)=A,

    |χ(a)−1|² |A|² ≤ 2(M_0+M_a)
                    = (E_0+E_a)/d.                 (†)

The finite theorem cyclic_shift_energy states exactly the unnormalized version of (†), with no asymptotic or geometry assumption.

By GENEALOGY.md, the actual canonical E_0 tends to zero (indeed the sum over levels is finite). Any minimum-energy cyclic shift has E_a≤E_0. As A→1, (†) implies its circular angular offset is o(d^(-1/2)), uniformly over all minimizers. Quantitatively, for sufficiently late n with |A|≥1/2,

    angular distance(2πa/d,0) ≤ π sqrt(2E_0/d).

This is a phase-sensitive calibration at exponentially shrinking angular accuracy. It is not a statement that the minimizer is exactly the canonical shift; proving E_0=o(1/d) would suffice for that but is not known and is not assumed.

## 4. Reversed transport has a fixed macroscopic energy cost

For reversed parent assignment p_(-j+a), the moment is χ(a) λ_d M_n^- by reindexing j↦−j+a. Lean reflection_moment formalizes the exact finite identity. Its magnitude tends to 1/8, independently of a, whereas |C|→1. Thus the normalized cost of every reversed alignment satisfies

    E_a^rev/(2d) ≥ (|C|−|λ_d M_n^-|)²,

and the right side tends to 49/64. The finite bound is Lean reflected_energy_barrier. For all sufficiently large n the reversed mean cost is at least 1/2, while the canonical total cost itself tends to zero. In particular the optimum among all dihedral matchings is orientation preserving and has the phase calibration above.

This is a positive phase recovery result. Unlike Galois averaging, the first complex harmonic retains the marked planar orientation. It also provides a rigorous reason to reject all arithmetic conjugates that reverse the canonical order or introduce a nonvanishing relative cyclic rotation. It says nothing about arbitrary Galois permutations that scramble the cyclic order (most need not preserve it).

## 5. A stronger low-frequency cancellation observation

The normalized inverse maps at infinity have a genuine exact cutoff for their Laurent jets. For |c| sufficiently large,

    Φ_(n+1)(c)/Φ_n(c)=(1+c/P_n(c)^2)^(1/(2d)),
    Φ_(n+1)(c)−Φ_n(c)=O(c^(-(2d−2))).

The branch is uniquely fixed by its leading coefficient. Local holomorphic inversion at infinity preserves this order of agreement: with X=1/c, the reciprocal coordinates have difference O(X^(2d)), and their inverse local coordinates have the same order of difference; taking reciprocals converts it back to O(w^(-(2d−2))). Thus the normalized inverses before radius rescaling have identical Laurent coefficients through index 2d−3. All later levels retain these coefficients, by the increasing d. Locally uniform convergence to the normalized Mandelbrot exterior map (the written phase-lock argument) identifies them with its Laurent coefficients b_k.

This gives an exact low-frequency cancellation mechanism for phase-aligned continuous approximants, up to the explicit factors r_n^(-k). In the root step functions the only additional error is the finite interpolation estimate from Section 2. This is not a uniform tail theorem: the remaining high frequencies can still concentrate. A classical area-theorem calculation makes the limitation precise. The weighted coefficient square-sums of the finite inverses at radius r_n converge to those of the true inverse because the filled polynomial sublevels decrease to M and their areas converge. Coordinatewise convergence plus convergence of those squared norms gives strong weighted ℓ² convergence (critical H^(1/2) circle regularity). In fact the squared L² error is o(1/d): the stabilized low modes contribute Σ_k |b_k|²(1−r_n^(-k))², which after multiplication by d tends to zero by dominated convergence using Σ k|b_k|²<∞ and (1−exp(−x))²≤x; the high modes are bounded after multiplication by d by a constant times the vanishing weighted tail. The leading coefficient error is O(1/d), the constant term is identical. The same o(1/d) squared L² estimate holds for G_n by the vanishing collar action. This is an unconditional mean-square rate for the distinguished phase-aligned algebraic genealogy, not a uniform angular-modulus estimate.

The Laurent cutoff, area-theorem identification and dominated-convergence statements are written arguments, not asserted Lean-verified here. They use the classical exterior uniformization and area theorem already employed in the archive. In particular they do not assert any new decay rate for the global Laurent area tail, which the earlier archive shows has a slow subsequence.

## 6. Reproduction and scope

Numerical continuation (not certified root isolation) was run locally at 48 and 96 target-circle subdivisions for iterations 2–9. Both resolutions agreed at sampled roots to within 10^(-7), with residuals below 10^(-6); 254 actual cyclic/reversed shifts passed the finite moment identities and inequalities with the indicated numerical tolerances. The minimizing cyclic shift was zero at all tested levels, but no all-level claim of exact minimizer is made. The proof does not depend on this numerical experiment.

The finite inequalities and two-jet implication are in NecklacePhaseAlignment.lean; the actual uniformization, Laurent coefficient comparison and sampling bridge remain written mathematics. No H4/MLC status promotion, human specialist review or priority claim. The current full Lean kernel and axiom audit must succeed before the formal source is considered verified.


## 7. A direct local branch marker and uniform split transport

For an actual child q with P_(n+1)(q)=16, Section 1 of GENEALOGY.md gives P_n(q)=4(−1)^k exp(−ℓ(q)/2) when k is the canonical child index, and |ℓ(q)|≤1/2. The real part of the exponential is strictly positive, since its argument has absolute value at most 1/4 radian. Thus the parity is exactly the sign of Re P_n(q). There is an intrinsic strict margin: |q|≤5 and P_n(q)^2=16−q imply

    (Re P_n(q))² − (Im P_n(q))² = 16−Re q ≥11,
    |Re P_n(q)| ≥sqrt(11)>3.

The Lean theorem predecessor_real_margin proves this margin directly on the actual polynomial roots. The parity identification uses the written normalized branch formula; no ray landing assumption. A separate numerical check of 510 actual roots at levels 2–9 found the signed preceding real parts all >3 (minimum approximately 3.53113); numerical evidence only.

This also gives a constructive branch-preserving local transport, independent of a global cyclic minimization. Start with the 2d distinct roots p of P_n²=16, namely the two sheets P_n=±4, and consider the polynomial homotopy

    P_n(c)^2+t c−16=0.

At t=0 these are the split parent roots; at t=1 they are the actual children. On each analytic inverse branch c=H(z) of P_n over D(4,1) or D(−4,1), all |z|>2 and |H(z)|≤|z|≤5 (the large-parameter escape induction). The branch exists on a neighborhood of the closed disk because the finite lemniscate uniformization is a degree-d cover of |z|>2. On the boundary, |z²−16|≥7, so for complex |t|<7/5,

    |t H(z)|<|z²−16|.

Rouché gives exactly one zero counting multiplicity of z²−16+t H(z) inside each branch disk; it is simple, hence defines a holomorphic function q(t) on |t|<7/5. The inverse branch images are disjoint; they contain all 2d roots by degree. At t=1 they give precisely the physical child labeling from the phase-lock formula, since in the preceding normalized log coordinate the two neighborhoods are centered on the alternating signed target values. The sign cannot change within either disk.

For the endpoints at t=0 and any t, the exact actual parameter secant identity becomes

    (q(t)−p) S_n(q(t),p) [P_n(q(t))+P_n(p)] = −t q(t).

At t=1 the last factor has modulus >7 because the two preceding values have the same sign of their real parts, one of them exactly ±4 and the other with real part of magnitude >3. Hence the split transport replaces the old 240+p numerator by the bounded actual child q and a uniform nonzero factor, without an arbitrary algebraic root selection. The finite secant identity and Rouché margin are explicit Lean theorems split_transport_secant and split_rouche_margin. The branch existence, Rouché application, simple-root holomorphic dependence and parity identification are written analysis. This is a local uniformly analytic coupling of the two actual polynomial levels, not a proof of uniform cancellation along infinitely many levels. It is the phase-sensitive replacement for the impossible rational descent.


## 8. Arithmetic of the very same holomorphic split deformation

The phase-sensitive homotopy has a striking exact resultant law, valid for **all integer targets and coupling times**, not just target 16. Write

    F_t(X)=P_n(X)^2+tX−R,   D=2d_n.

It is monic of even degree D, with constant −R. Since F_u−F_t=(u−t)X, resultant row reduction and monicity give

    Res(F_t,F_u)=(u−t)^D Res(F_t,X)
                = −R (u−t)^D.

The Lean theorem actual_split_resultant uses the genuine Sylvester resultant and degree-padding lemmas, not a numerical product. In particular at R=16 the split-to-actual homotopy (t,u)=(0,1) has resultant exactly −16 at every iteration, and there are no common roots at different coupling times for R≠0. This is quite different from the same-target consecutive-level resultant valuation 5n+3.

For R=16 the holomorphic root branches q_i(t) on |t|<7/5 satisfy

    q_i'(t)=−q_i(t)/F_t'(q_i(t)),
    product_i q_i(t)=−16.

Consequently, their aggregate signed velocity is the exact reciprocal-discriminant quantity

    product_i q_i'(t)=−16 / product_i F_t'(q_i(t))
                     =−16/[ (−1)^(D(D−1)/2) disc(F_t) ].

This is rational at integer t; it is a product of the actual branch velocities, not their average or a bound on a single velocity.

At t=0 every root satisfies P_n=±4. Its derivative is 2P_n P_n'=±8P_n'. The root is integral over Z and P_n'≡1 mod 2 by the critical polynomial recurrence, so in any normalized 2-adic extension v₂(P_n'(q_i))=0. Thus v₂(disc(F_0))=3D. At odd integer t, the derivative 2P_n P_n'+t is a 2-adic unit at every integral root, so the discriminant is odd and every root is simple. Therefore the two actual analytic endpoints have

    v₂(product_i q_i'(0)) = 4−3D,
    v₂(product_i q_i'(1)) = 4.

This is a genuine quantitative discrepancy: a uniformly holomorphic complex root coupling crosses from a highly 2-adically ill-conditioned uncoupled system to an unramified odd-coupling system. It does not mean that the complex derivative product grows or shrinks according to the 2-adic valuation. The local derivative-product and valuation arguments are written arithmetic using actual integral roots; the explicit Lean Sylvester theorem is a separate proof source.

The normalized phase proof in §7 also gives the stronger disk location |P_n(q)−s4|<5/7 for the correct sign s=±1, directly from (P_n(q)−s4)(P_n(q)+s4)=−q and the strict real margin. Thus the same-root branch identification is not inferred from a numerical phase plot.

Independent exact computation: check_split_homotopy.py ran locally on iterations 1–6, targets 4,16,36 and coupling times −2,−1,0,1,2. All 180 exact integer resultants and all 18 discriminants at R=16 and t=−1,0,1 agreed. Finite checks do not prove the all-level formula or replace Lean CI. The velocity product is a new phase-sensitive algebraic observable, but no individual complex secant cancellation theorem follows from it yet.
