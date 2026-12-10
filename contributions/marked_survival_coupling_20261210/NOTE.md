---
ledger: H2_FORWARD_CONTRACTION_CALIBRATION
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="marked-survival-coupling-20261210"></a>

# Two-carrier survival coupling: a marked contraction certificate without identifying occurrences

## Claim

For arbitrary finite, separately typed occurrence carriers, a raw nonnegative
subtransport can be reweighted by **the minimum of the two normalized future
survival factors**. It remains a subtransport of the two conditional rows.
Its observable-specific matched reward subtracts directly from the full
oscillation budget. This is a conditional finite forward contraction tool,
not a universal calibration theorem.

Ledger statement being addressed: after identity chart steps are grouped with
dynamical steps, every complete forward upper entropy-clock block must have
homogeneous, uniformly strict, error-stable endpoint gauges, or an independently
proved backward lower transition. This packet explores a different finite
certificate: two-copy conditional transport without a global identification
of fine occurrence labels. It neither assumes nor supplies the physical
marked calibration.

## Evidence

### 1. The two-copy construction

Let I and J be finite (possibly different) occurrence types. Raw rows p_i and
q_j represent nonnegative transported mass, and h_i,k_j >= 0 represent future
survival weights. Let a=sum_i p_i h_i>0 and b=sum_j q_j k_j>0. The normalized
rows are P_i=p_i h_i/a and Q_j=q_j k_j/b. A candidate matching W_ij >=0 has row
sums <=p_i and column sums <=q_j. Do not identify the two occurrence types
or assume that their coarse marks determine their actual fine accesses.

Define

    T_ij = W_ij min(h_i/a, k_j/b).

Then sum_j T_ij <= P_i and sum_i T_ij <= Q_j, by bounding the minimum by
each of its two arguments. Both conditional rows sum to one. No uniform
lower bound for a or b, common surviving port, or bound on the number of
ports is used. The minimum formula is essential: applying just one side's
normalization to a cross-carrier coupling can overdraw the other side.

### 2. Matched reward, not exact descent

Let u_i,v_j lie in a common interval [l,H], of length D=H-l. For any pair
with W_ij>0 choose a certified reward R_ij satisfying

    |u_i-v_j| + R_ij <= D.

A useful reward is nonnegative; the theorem even allows a signed charge.
A pair that shares a coarse mark is not automatically rewarded: its actual
observable discrepancy must be bounded. Define G=sum_ij T_ij R_ij. Then

    |sum_i P_i u_i - sum_j Q_j v_j| + G <= D.             (1)

Proof: subtract the marginal masses of T from P and Q. Both residual rows
are nonnegative and have equal mass 1-m, where m=sum T. Their contribution
to the signed difference lies between -(1-m)D and (1-m)D. The matched
signed difference in either direction is at most mD-G by the pair
hypotheses. Adding proves (1). In particular, when a subtransport of
conditioned mass m matches pairs of discrepancy <=d<=D, its reward is
m(D-d). There is no need to erase repeated occurrences or descend to a
quotient. The certificate tests the transport that is actually proposed.

For a proposed identification of two different marked sheets this yields
a way to *price* a fiber defect rather than simply require zero defect.
This is not a proof that a source-faithful matching with positive reward
exists in any native KKL block.

### 3. Composition and multiscale debt

The Lean composition lemma verifies cancellation of nonzero intermediate
survival factors in a genuine kernel product:

    sum_i (p_i H_i/a)(q_i z/H_i) = (sum_i p_i q_i) z/a.

It does not assert that an untyped chart change composes or that an
arbitrary finite aggregation is Markov. Zero-survival intermediate
occurrences must be discarded with justification or retained with an
explicit charge; the cancellation lemma does not cover division by zero.

If the two expectations in (1) are perturbed by absolute errors e,f, the
right side increases by e+f. If actual blocks yield a sequence of ranges
D_n, gains G_n and errors E_n satisfying D_(n+1)+G_n<=D_n+E_n, then

    D_N + sum_(n<N) G_n <= D_0 + sum_(n<N) E_n.          (2)

This is an exact finite telescope; no infinite limit theorem or uniform
one-step gap is assumed. If G_n >= c_n D_n with c_n>=0, a persistent floor
D_n>=delta for n<N and D_N>=0 must pay

    delta sum_(n<N) c_n <= D_0 + sum_(n<N) E_n.           (3)

In particular a persistent floor can be contradicted by a finite
certificate with cumulative gain exceeding the error budget. Equation (3)
does not say that a floor cannot recur intermittently. Absolute
oscillation also does not control a constant mode or absolute width scale.

### 4. An adversarial control: survival can erase a strong raw overlap

Consider the two three-port rows p=(1/2,1/2,0) and q=(1/2,0,1/2), with
future weights (t,1,1), t>0. Their raw overlap is 1/2. After conditioning,
the rows are (t,1,0)/(t+1) and (t,0,1)/(t+1); the common mass is exactly
t/(t+1). For every epsilon>0 there exists t>0 for which that common mass
is smaller than epsilon (take t=epsilon). For t<=1 the weights can be
literal survival probabilities; for arbitrary epsilon choose
t=min(epsilon,1)/2 if that interpretation is required. Thus a fixed raw
overlap alone gives no strictly positive conditional overlap floor. This
is a finite model, not an assertion of physical realization.

The same obstruction explains why one cannot use merely unconditioned
coarse incidence to force contraction through a killed block.

### 5. Formalization and verification

Source: [MarkedSurvivalCoupling.lean](../../formalization/weighted/MarkedSurvivalCoupling.lean).
It contains the normalized marginal inequalities, the weighted two-carrier
reward estimate, their composition into the survival reward estimate,
the intermediate-factor cancellation, the absolute error estimate, the
finite telescope and persistent-floor inequality, and exact scalar
normalization and overlap counterexample.

Run:

    cd formalization/weighted
    lake build MarkedSurvivalCoupling

The authoring environment has neither Lean nor network access for a local
toolchain installation. This source has been manually scrutinized, but its
kernel/build and repository-wide checks have not been observed passing
at submission time. Keep the PR in draft until actual CI results and
specialist review are available. The companion exact rational regression
is independent of Lean elaboration.

## Dependencies

No unproved archive obligation is used as a premise in the finite algebra.
The administrative target is H2_FORWARD_CONTRACTION_CALIBRATION. Its
dependencies (FORWARD_CONTRACTION_REDUCTION,
GROUPED_BLOCK_CONTRACTION_REDUCTION, H2_CALIBRATION,
CHART_CYCLE_OBSTRUCTION and H2_CHART_CYCLE_EXPANSION) are not asserted
closed here. Their physical premises are not inferred from (1).

The classical background is Dobrushin contraction and normalized
Feynman-Kac transport. See S. Gaubert and Z. Qu, *Dobrushin's ergodicity
coefficient for Markov operators on cones*, Integral Equations and
Operator Theory 81 (2015), 127–150, DOI 10.1007/s00020-014-2193-2;
P. Del Moral and L. Miclo, *On the stability of nonlinear Feynman-Kac
semigroups*, Annales de la Faculté des sciences de Toulouse 11 (2002),
135–175, DOI 10.5802/afst.1021. Neither result is imported as an
unproved theorem in the finite algebra.

## Boundary

This packet does not prove the required common homogeneous geometric
gauge, harmonic-measure disintegration into exact source-faithful rows,
complete stopping interfaces, positive conditioned matched reward,
uniform strictness, or a summable physical error bound. A proposed
physical application would have to exhibit those objects and show that
the ranges being contracted control the actual marked response rather
than only an auxiliary observable. Absorbed or bypassing trajectories
and unresolved fiber discrepancies must not be silently deleted.
A Brownian/harmonic interpretation is a research direction, not an
established analytic bridge. No MLC, H1–H4, rigidity, coercivity,
or ledger status promotion is claimed. The source is registered as
METADATA (finite algebra only).

## Attribution

The classical ingredients are not claimed as original. The proposed
archive-specific synthesis is to use a two-carrier survival-weighted
subtransport and per-pair defect reward as a proof object, retaining
fine occurrence identity and charging unmatched mass rather than
postulating a global faithful quotient. Literature priority and
exhaustive archive novelty are not established. Human review: none.


## Continuation: projective circular relays and a cumulative forgetting theorem

The next step uses projective likelihood-ratio control, not a lower bound
on the absolute survival probability. Cohen and Fausti's *Hyperbolic
contractivity and the Hilbert metric on probability measures* (2023,
arXiv:2309.02413, sharp total-variation comparison) supplies the classical
context; the elementary split-mass proof here is self-contained.

### A. The four-mass bound

For nonnegative a,b,c,d with positive totals a+b and c+d, suppose
L c <= a <= U c and L d <= b <= U d, with U <= s^2 L and s>=1.
Then

    |a/(a+b) - c/(c+d)| <= (s-1)/(s+1).

Put x=a/(a+b), y=c/(c+d). The sandwich implies both normalized cross
inequalities x(1-y)<=s^2 y(1-x) and y(1-x)<=s^2 x(1-y).
For d0=x-y>=0, 4y(1-x)<=(1-d0)^2 by a square.
The first inequality therefore implies
4d0 <= (s^2-1)(1-d0)^2. Factoring the difference yields
[(s-1)-(s+1)d0][(s+1)-(s-1)d0]>=0. The second factor is strictly
positive, proving the upper bound; reverse the roles for the lower.
Equality is attained for x=s/(s+1), y=1/(s+1). The normalized finite
edge-law version applies this to the event a_i>=b_i to obtain
sum min(a_i,b_i)>=2/(s+1).

### B. A genuine continuum circular-gate estimate

For z in the unit disk and |ζ|=1, the classical disk Poisson kernel
relative to normalized arclength is K_z(ζ)=(1-|z|^2)/|ζ-z|^2.
The triangle inequality gives the two pointwise bounds
(1-r)/(1+r)<=K_z<=(1+r)/(1-r), r=|z|.

Let μ be a nonnegative measure supported on the unit circle, with the
integrability and positive-total assumptions stated in the Lean theorem.
It may incorporate any common nonnegative future weight, including a
weight supported on a tiny surviving arc. For every measurable f in [0,1]
under these assumptions, define normalized Poisson expectations at z and
the center using μ. Then

    | ∫K_z f dμ / ∫K_z dμ - ∫f dμ / ∫1 dμ | <= |z|.

This is a continuum integral theorem, not an angular discretization.
Proof: split both integrals by f and 1-f, integrate the same likelihood
bounds on each split, and apply A with s=(1+r)/(1-r), L=1/s, U=s.
The ratio (s-1)/(s+1) simplifies to r. The classical Poisson
representation identifies the reference normalized arclength with the
center's harmonic measure; this interpretation is an explicitly imported
classical result (e.g. Axler, Bourdon and Ramey, *Harmonic Function Theory*,
2nd ed., Chapter 1). Lean proves the actual kernel inequality and Bochner
integral comparison; it does not establish the Brownian stopping or
native KKL identification.

A conformal disk chart centered at one entrance therefore yields a
survival-uniform contraction for scalar observations of its common exit
boundary. The size of the survival mass cancels completely. To use this
as a relay in a physical marked tower one must prove that the two
entrances have a common genuine disk gate, that the same downstream
weight applies to the same marked exit occurrences, and that no omitted
paths are silently assigned to that gate. This is the new geometric
obligation. A disk chart in an abstract model does not supply it.

### C. A quantitative cumulative clock, not just a persistent-floor test

Assume nonnegative D,c,E and D_(k+1)+c_k D_k<=D_k+E_k.
For every finite window starting at zero let B_n=sum_(k<n)E_k and
C_n=sum_(k<n)c_k. Then

    D_n <= B_n + D_0/(1+C_n).

Indeed D_n-B_n<=D_k for every k<n, since the prefix-error-corrected
range is nonincreasing. Hence C_n(D_n-B_n)<=sum c_k D_k.
The finite debt identity gives D_n+sum c_k D_k<=D_0+B_n.
Combining proves (1+C_n)(D_n-B_n)<=D_0. The same estimate applies
to every shifted window.

Consequently if gains have divergent partial sums from every starting
index and error tails vanish uniformly over finite windows (in
particular if nonnegative errors are summable), then D_n -> 0.
The Lean theorem cumulative_forgetting proves the explicit epsilon
statement for all sufficiently late indices, not merely a liminf.
No lower bound on a single c_k is required.

The continuum disk estimate and the cumulative clock are stronger than
the initial finite packet, but still do not identify the native physical
marked-width gauge or prove a global Mandelbrot theorem. In particular
an oscillation estimate cannot detect a constant-mode width defect.

### D. Verification status of the continuation

The first weighted CI run reported two missing noncomputability
annotations and a simplification goal in the rare-port lemma; the
following commit repairs those exact diagnostics. New theorems are
submitted with kernel proof scripts, pending the weighted CI and
transitive-dependency audit. No proof status is promoted until those
checks pass.
