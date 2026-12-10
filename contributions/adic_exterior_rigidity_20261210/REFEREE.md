# Referee report — arithmetic exterior coordinate

Date: 2026-12-10. Referee: OpenAI ChatGPT GPT-6.2, rechecking its own earlier contribution in a separate review pass. Human specialist review: none. This is not independent human peer review.

**Disposition: HOLD pending complete validation.** The written mathematical arguments survived the present line-by-line review and new adversarial finite checks. Do not promote MLC, H4, or any other ledger status. Do not merge this packet on the strength of these finite checks or written review alone. The full final-head weighted Lean build and transitive axiom audit, repository coverage/registration and contribution checks must pass; the novel general prime-power counting lemma and analytic identification are not yet Lean-verified. The quadratic arithmetic core has now passed its own full kernel and axiom audit (see §8). A green build of a smaller formal core does not certify a separate written theorem.

## 1. Precise claim and scope

The object is the actual normalized exterior logarithmic derivative germ, not the inverse Riemann map or its Laurent coefficients. The formal object is the stabilized rational series obtained from actual reciprocal critical polynomials. The distinction is essential: the inverse-map Taylor/Laurent coefficients may vanish and their denominator growth is a different problem.

The associated moments are **complex analytic moments** `integral z^k d mu(z)`, not mixed moments in z and its conjugate. The p-adic norm is on the rational coefficient of this complex germ, not a p-adic metric on the complex Mandelbrot boundary. No geometric multifractal conclusion, no new local-connectivity case, and no proof of an arithmetic-to-boundary estimate follows.

H4_RIGIDITY is a research context only. The obstruction excludes exact algebraicity of the full exterior uniformization as a germ at infinity, not every algebraic local chart, finite approximation, or named existing H4 route. The archive's previous no-Hölder boundary observation also makes algebraicity of the inverse exterior map implausible independently: a bounded algebraic branch has Puiseux expansions at its finitely many singularities and a Hölder boundary extension. Thus the arithmetic proof of transcendence should be valued for its mechanism, not asserted as a new priority claim.

## 2. Quadratic proof audit

* The reciprocal recurrence is exact, with degree 2^m. Each R_m has constant coefficient one. Formal division by R_m in the integer power-series ring is legitimate. Differentiating and clearing R_m R_(m+1) produces the stated jet step; no limiting argument enters.
* The digit-weighted class I is a subring (not assumed to be an ideal of all integer polynomials). Closure under multiplication follows from digit subadditivity. The three template invariants are essential: dividing a general element of I by two would not be legitimate. The expansions in DIGIT_LAW §2 were checked term by term, including m=0. The coefficient template has the prescribed value at every interior positive exponent and coefficient one at the endpoint.
* The shift by one in the binary carry bound is essential. In computing a+b=k-1, the trailing v_2(k) ones cannot generate a carry: the incoming carry starts at zero, and two input bits cannot sum to three without an incoming carry. No carry exits the top bit because k<2^m. This accounts for the strict extra factor of two in each nonlinear Newton term. The same argument applies at prime p, with each carry lowering digit sum by p-1.
* The reversal complement identity uses exactly m binary places and the index k-1; no leading zero ambiguity. The linear coefficient k*r_k has valuation m-s_2(k). Every nontrivial convolution term has valuation at least m+1-s_2(k). Thus their sum cannot cancel the odd normalized linear coefficient. The k=0 term is zero and the i=0 summand is exactly J_k. This proves the full all-index claim, not only the band maxima.
* Finite binomial distribution is a count of all m-bit strings, excluding the zero string. For real q the exact weighted sum follows by multiplying m independent factors (1+2^q). The Lean natural-q partition theorem is the corresponding discrete specialization.

## 3. Prime-power proof audit

The critical issue is not merely support modulo d-1, but the normalized leading unit of every nonzero coefficient after each intermediate p-th power. The written proof passes the following tests:

* In an intermediate step a=p^r, D=p^H with H congruent to r modulo e and 0<=r<e, the support is [a,D] in class a mod d-1. Its first positive representative is a because a<d-1 for d>2. The p-fold support bounds follow by summing p supported exponents. For an admissible power-of-p exponent (digit sum one), the diagonal term is supported and has unit one; every nonconstant cyclic orbit contributes a factor p.
* For digit sum S>1, the congruence class forces S>=p. A nonconstant ordered tuple orbit has length p, and its valuation is the target valuation exactly in the no-carry case. The diagonal valuation is strictly larger. Labelling digit units multiplies the contribution of a tuple by the multinomial count Delta_p(j)/product Delta_p(j_i), which is prime to p. Hence the normalization by N/p in (B) is legitimate.
* In the no-highest-unit case, the total is below D so the upper cutoff is vacuous; the positive residue forces nonempty boxes. In the characteristic-p^2 ring, the unique root lifts exist by the first-order binomial expansion with unit derivative, and the root filter is justified by the unit difference argument. Off-diagonal cyclic root orbits contribute p times a residue; that residue depends on the positive total only modulo d-1 by Frobenius. The single-unit reference has zero assignments. Its diagonal contribution is p times the group size, while the actual diagonal contribution vanishes mod p^2. Thus N=-p mod p^2. The proof compares unrestricted counts here, not a reference with an incorrect upper cutoff.
* In the highest-digit case each largest labelled unit must be alone in a separate box. The remaining t=p-b boxes have positive total below D. Their count modulo p depends on the residue via the finite-field root filter. At reference t*a there are exactly t labelled units and t forced nonempty boxes, giving t!. The factor p!/t! and Wilson's theorem give N/p=-1 mod p. This handles all boundary exponents except the already isolated diagonal endpoint pD.
* The argument explicitly excludes d=2 from the nonzero-residue box proof; the independent quadratic proof supplies it. Iterating e times and then adding x restores the genuine d-step critical polynomial, with the correct lowest exponent.
* In the reciprocal Newton recurrence, a nonzero nonlinear summand has the extra factor p by the general carry count, and the residue of k*r_k is the stated factorial unit. Complementing digits and using (p-1-b)! b!=(-1)^(b+1) mod p gives the sign (-1)^(w+1); at p=2 the sign is immaterial. No use of approximate real coefficients is needed.
* For p dividing a non-prime-power d, the first nonconstant coefficient already disproves the proposed rule. If d=p^e u, p not dividing u and u>1, the digit string of d-1 is that of u-1 followed by e digits p-1. The predicted exponent exceeds e, including when it is nonintegral. The classification concerns the specified rule, not all possible valuations at composite degrees.

These are written referee conclusions. The finite-field root-filter argument, the general carry induction and the general prime-power Newton theorem still need full Lean treatment; they must not be called formal theorems based on a compiled quadratic module.

## 4. Complex identification and transcendence

For a direct normalization check, use the degree-d critical polynomial and |c|>=4. If |P_j(c)|>=|c|, then

    |P_(j+1)(c)| >= |P_j(c)|^d-|c| >= 3 |P_j(c)|.

Consequently the analytic functions

    u_m(t)=t^(d^(m+1)-1)/R_m(t)^d

are well-defined on |t|<=1/4 (extend by zero at t=0) and satisfy |u_m|<=1/4. Recursively take the normalized logarithm of R_m using log(1+u_m); its power series is bounded uniformly by sum_(l>=1) (1/4)^l/l < 1. The normalized logarithm L_m=d^(-m) log R_m is a uniformly convergent telescoping sum on this disk. Its exponential is holomorphic, nonzero and equals one at zero. On the punctured disk its modulus is the normalized escape-rate limit. The classical parameter Böttcher uniformization identifies this modulus with |t Phi_d(1/t)|; the ratio of the two normalized holomorphic functions has constant modulus one and equals one at zero, hence is identically one. This supplies the analytic identification with the real external coordinate, without using a boundary extension. Cauchy's formula on any smaller circle justifies derivative and Taylor-coefficient limits. The formal coefficients stabilize exactly, so their limits agree.

The relevant published input is Ghioca–Krieger–Nguyen, *A Case of the Dynamical André–Oort Conjecture*, IMRN (2016), 738–758, §2 (parameter Böttcher coordinate and its normalization), DOI 10.1093/imrn/rnv143, arXiv:1404.6011. The logarithmic equilibrium potential and capacity normalization are also set out in Baker–DeMarco, *Preperiodic Points and Unlikely Intersections*, Duke Math. J. 159 (2011), 1–29, §2, arXiv:0911.0918; the harmonic-measure identification follows by differentiating the logarithmic potential on the exterior and expanding the uniformly convergent Cauchy kernel near infinity. The sign is negative in F=1-c Phi'/Phi. No boundary regularity is imported.

For the Gauss argument, the coefficient class with weighted magnitudes tending to zero is closed under multiplication: each convolution term has at least one index >=k/2, and the other factor has bounded weighted magnitude. Hence the product's weighted coefficients also tend to zero. Each nonzero member attains a maximum; at the sum of its least maximizing indices with another nonzero member, every other convolution summand has a smaller index in at least one factor, so is strictly smaller in weighted norm. This proves exact multiplicativity. The written dominance proof for algebraicity then holds. Clearing denominators and finite-dimensional rational row rank justify transfer from C(t) to Q(t); differentiating the minimal polynomial in characteristic zero justifies the implication for H and Phi.

The added QuadraticExteriorGauss.lean is a formalization candidate for the rational formal-series nonrelation, using finite attained peaks at rational radii; it does not formalize the classical complex uniformization, the field-extension argument, or the analytic harmonic-measure bridge. A separate kernel check of this module is required before any formal status.

D-finiteness is not inferred. As a check on the logical boundary, the analytic hypergeometric sequence 1/binom(2k,k) has v_2=-s_2(k) and positive complex radius, but its denominators need not be powers of two. Thus a valuation law alone cannot rule out analytic D-finite functions; the stronger dyadic-only coefficient question is not resolved here.

## 5. Reproduction and independent checks

The three original audit scripts were fetched from commit d59db0ca88ba3963ec09492ac77909d50b39e50b and copied into the local runtime. Their Git blob SHA-1 hashes matched the fetched source exactly:

* check_adic_exterior.py: fe11113e528beca33879df28f2b966d98ca42ec3
* check_digit_law.py: d863d54b21b8506dbd19ca241d0fb5c2eb217a8c
* check_prime_power_law.py: 51b815e85225f949570d996ec0028e0d16d9c460

All three executed successfully: 1,023 exact staircase coefficients and four radii; 4,095 modularly certified stabilized jets and 8,190 forward coefficients; ten prime-power degrees with leading units and four explicit non-prime-power first-index failures. Modular symmetry-zero checks certify residues only; exact support is proved by the recurrence and the new trace test below supplies actual exact zeros in its finite cases.

A genuinely different finite check is provided by `check_referee.py`. It uses the multiplication-by-z companion matrix on Q[z]/(P) and computes tr(C^k) by exact integer remainders. For a monic polynomial these traces count root powers with multiplicity, so -tr(C^k)/deg(P) independently checks the asserted moments, signs, units and actual zeros. It also directly counts labelled digit-unit assignments to p boxes with weight cutoff D, using a symmetric occupancy dynamic program that retains labelled multiplicities, rather than using a roots-of-unity filter. The second check independently attacks the most delicate step of the prime-power proof at intermediate stages.

Executed output:

    REFEREE_COMPANION_TRACE_PASS 335 exact moments including symmetry zeros
    REFEREE_CYCLIC_ASSIGNMENTS_PASS 352 intermediate exponents with exact N modulo p^2

These are finite checks, not proofs of unrestricted claims.

## 6. Literature and novelty

Related denominator results are substantial: Bittner–Cheong–Gates–Nguyen, *New Approximations for the Area of the Mandelbrot Set*, Involve 10 (2017), 555–572, DOI 10.2140/involve.2017.10.555, use binary digit sums for the inverse-map coefficients; Shimauchi, *Taylor Coefficients of the Conformal Map for the Exterior of the Reciprocal of the Multibrot Set*, IIS 25 (2019), 33–44, DOI 10.4036/iis.2019.A.03, studies denominator growth for the normalized reciprocal exterior map; Beretta et al. (2022), DOI 10.3390/fractalfract6100534, study related dyadic coefficients and statistics. The present series is instead the logarithmic derivative of the forward normalized map (equivalently, harmonic-measure moments). A targeted search did not identify the exact all-index moment valuation and prime-power leading-unit formula in those results, but this does not establish publication priority. The broader relationship of arithmetic dynamics and harmonic measure is well established in Baker–DeMarco.

## 7. Kernel and merge gate

The first weighted build failed; subsequent builds repaired several genuine Lean elaboration errors. On the f9fbb1d46d552db8b0512b0fae0590f87c3600ee build, the staircase, binary weights and forward coefficient modules compiled, but QuadraticExteriorDigitLaw failed on notation/coercion errors; the full transitive audit was therefore skipped. Those failures are not mathematical counterexamples, but they are decisive merge blockers. The subsequent source was patched and submitted separately. The integration branch preserves the concurrent main contribution (BlindInverseCloud and its registry rows); it adds the new formal Gauss candidate. No final merge approval is issued until the exact integrated revision passes all checks. The prime-power generalization and analytic proof boundary remain explicitly disclosed; any decision to merge a narrower kernel-verified packet must keep the unformalized results in a separate draft and not silently certify them.

No proof escape, new premise masquerading as a theorem, status promotion, or merge into main is authorized by this report.

## 8. Verified quadratic revision

Revision [d59db0ca88ba3963ec09492ac77909d50b39e50b](https://github.com/dovvnloading/loops-research-archive/commit/d59db0ca88ba3963ec09492ac77909d50b39e50b) passed all three push workflows: [weighted Lean](https://github.com/dovvnloading/loops-research-archive/actions/runs/48613706163), [research validation](https://github.com/dovvnloading/loops-research-archive/actions/runs/48613706242), and [model-to-geometry coverage](https://github.com/dovvnloading/loops-research-archive/actions/runs/48613706137).

The weighted build completed successfully (9460 jobs). The transitive audit reported allowed axioms only for QuadraticCriticalDigitCoefficients (45 declarations, 36 theorems), QuadraticExteriorArithmetic (88 declarations, 67 theorems), QuadraticExteriorBinaryWeights (73 declarations, 72 theorems), and QuadraticExteriorDigitLaw (45 declarations, 45 theorems). Its final line was `AXIOM_AUDIT_PASS weighted: 392 modules, 10377 declarations`. Counts are the audit's declaration counts, not a count of distinct mathematical results.

The four Lean source blobs on the integration branch at 033a59bfb3f67329c7143f96bd38286e2718055e match the verified core revision byte-for-byte. This confirms the earlier core evidence applies to those files, not that any later integrated revision has passed CI. The Gauss candidate and separate general-base carry/first-coefficient candidate require their own verification. The prime-power counting lemma and analytic identification remain outside the verified kernel scope. Disposition for the full packet remains HOLD.
