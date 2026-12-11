# Spectral clock correspondence and exact energy conservation

Continuation of NOTE.md, with all calculations about the same genuine family. Let
a=1/n, r=1-2^-n, d_j=-(-1)^j binom(a,j) and b_k=d_(k+1) r^(k+1).
Let P_N=sum_(0<=k<N)b_k, S_N=1-P_N, and E_N=sum_(0<=k<N) k b_k^2.
These finite observables are defined in the Lean module itself.

## 1. Uniform sharp-cutoff / Abel correspondence

For any 0<=a<=1, 0<=r<1, integer N>=1 and t=1-1/N, the binomial recurrence gives
0<=b_k and (k+1)b_k<=a. The exact Abel sum is
A(t)=sum b_k t^(k+1)=1-(1-rt)^a.

The low-frequency loss satisfies
sum_(k<N)b_k(1-t^(k+1)) <= a N(1-t)=a
by Bernoulli's inequality. The high-frequency leakage satisfies
sum_(k>=N)b_k t^(k+1) <= (a/N) sum_(j>=0)t^j = a.
Both are nonnegative, and P_N-A(t) is their difference. Therefore

    |P_N - [1-(1-rt)^a]| <= a.

The estimate does not deteriorate at exponentially large cutoffs. Moreover the
Abel complement (1-rt)^a is the actual normalized radial chart readout
t G(1/t) for t>0. This is not a comparison between two abstract models.

## 2. The all-dyadic law

For integer m>=0 choose N=2^m, t=1-2^-m. Write D=2^-min(n,m).
Then D <= 1-rt <= 2D, and C=D^(1/n)=2^-min(m/n,1).
Since 2^(1/n)<=1+1/n (Bernoulli's inequality), the finite estimate becomes

    |P_(2^m) - (1-C)| <= 2/n.

For arbitrary real beta>=0, squeeze the cutoff floor(2^(beta*n)) between the
dyadic cutoffs m=floor(beta*n) and m+1. Monotonicity and the displayed bound
give P_floor(2^(beta*n)) -> 1-2^-min(beta,1).

Equivalently, placing mass b_k at x=log_2(k+1)/n defines finite positive
measures of total mass 1/2. They converge weakly to the measure with density
(log 2) 2^-x on 0<x<1 and zero outside [0,1]; the continuous distribution
function has no endpoint atoms. This is the spectral counterpart of the
physical logarithmic-clock profile in NOTE.md. The limiting measure statement
follows from the continuous distribution functions; the Lean certificate
targets the finite, uniform inequalities.

## 3. A stronger energy law: conservation with sign-definite defects

Define p_k=(k+1)b_k, delta_k=a S_k-p_k,
Q_N=sum_(k<N)b_k^2, and D_N=sum_(k<N)delta_k b_k.
The coefficient recurrence yields
p_0=ar, p_(k+1)=r(p_k-a b_k), S_(k+1)=S_k-b_k.
Hence

    delta_0=a(1-r),
    delta_(k+1)=delta_k+(1-r)(p_k-a b_k),
    0<=delta_k<=a(k+1)(1-r).

The last inequality follows from 0<=p_k-a b_k<=a. Telescoping
S_k^2-S_(k+1)^2=2 S_k b_k-b_k^2 gives the exact identity

    E_N = (a/2)(1-S_N^2) - (1-a/2) Q_N - D_N.

Both subtracted terms are nonnegative. This improves the global bound to
E_N <= 3/(8n) for every N, because S_N>=1/2. In particular the full
homogeneous energy E_infinity obeys that bound.

For quantitative sharpness, Q_N<=a^2 sum_(j>=1)1/j^2<=2a^2
(the elementary comparison 1/j^2 <= 1/(j-1)-1/j for j>=2 suffices)
and D_N<=a^2 N(1-r). Thus for N<=2^n the total correction is <=3a^2.
For N=2^m with m<=n, |S_N-C|<=2a and S_N,C in [0,1],
so |S_N^2-C^2|<=4a. For m>=n monotonicity bounds E_N between
E_(2^n) and 3a/8. In both cases:

    |E_(2^m) - (1/(2n))(1-2^(-2 min(m/n,1)))| <= 5/n^2.

Consequently

    n E_infinity -> 3/8.

The finite estimates give the stronger cumulative energy distribution after
multiplying by n:

    n E_floor(2^(beta*n)) -> (1/2)(1-2^(-2 min(beta,1))).

The density of this energy measure is (log 2) 2^(-2x) on 0<x<1.
Its relation to the mass density is multiplication by 2^-x, the limiting
physical radius itself. In this specific family the spectral/physical
clock is therefore a mass-energy conservation law, not just a resemblance
between curves.

These asymptotic consequences are written derivations from the finite
inequalities; do not describe the measure-theoretic convergence itself as
a Lean theorem.

## 4. Verification and boundary

The Lean module now contains the exact Abel comparison, dyadic spectral law,
actual radial readout, recurrence-defect identity and quantitative energy
profile as proof candidates, pending final-head CI. The exact-rational
regression test checks roots by integer powers, rather than approximate
exponentials. It passed locally: 2,115 coefficients, 107 Abel cutoffs,
56 dyadic profiles and 56 energy-clock estimates. The telescoping identity
was checked at every prefix. These finite checks are not a substitute for
kernel proof checking. No source or theorem status has been promoted.
The previous kernel failure was used to repair derivative elaboration and
the Abel leakage proof; final-head status must be read from Actions.

This is a specific conformal exterior family, not a family of quadratic
puzzle carriers. Positivity and the binomial recurrence are essential to
the sharp mass-energy identity. In particular the result does not prove
that true quadratic marked carriers have the same frequency distribution.
A sufficient new analytic task is to derive a source-licensed signed/complex
coefficient analogue of the uniform cutoff/Abel comparison or obtain a
physical estimate that controls the corresponding logarithmic-scale
distribution. No claim of worldwide novelty, human review, H3 closure,
or MLC progress beyond the explicitly stated analytic obstruction.

AI contributor: OpenAI GPT-6.2. Human review: none.


## 5. Phase-independent analytic interface (no positive-coefficient hypothesis)

The special family has an O(1/n) sharp/Abel mass estimate. A different
argument makes a slightly weaker estimate completely phase-independent.
For arbitrary complex coefficients c_k indexed by k>=0, set

    H = sum_(k>=0)(k+1)|c_k|^2,
    t = 1-1/N.

On the normalized exterior readout t G(1/t) the Laurent correction is
a positive-frequency power series with indices k+1. The signed/complex
sharp-cutoff sum P_N=sum_(k<N)c_k and its actual Abel value
A(t)=sum_(k>=0)c_k t^(k+1) satisfy

    |P_N-A(t)|^2 <= 2 H.

Proof: subtract the two sums and separate the low-frequency loss from
the high-frequency leakage. Weighted Cauchy-Schwarz applies to each,
without sign or phase assumptions. The low kernel has squared dual norm

    sum_(k<N) (1-t^(k+1))^2/(k+1)
      <= sum_(k<N) (k+1)(1-t)^2 <= N(1-t)=1.

The high kernel has squared dual norm

    sum_(k>=N) t^(2(k+1))/(k+1)
      <= (1/N) sum_(j>=0)t^j=1.

By the triangle inequality and (sqrt(X)+sqrt(Y))^2<=2(X+Y),
the displayed estimate follows. The sharper single joint Cauchy-Schwarz
argument gives the same constant. The finite two-block theorem does not
require convergence; the infinite theorem assumes the displayed Abel and
energy sums, and obtains its conclusion by taking finite-tail limits.
For a Laurent expansion of a holomorphic exterior chart these are
ordinary Abel sums; finite H also ensures convergence inside the unit
disk by Cauchy-Schwarz. An angular rotation multiplies each coefficient
by a unit-modulus phase and leaves H invariant, so the estimate applies
at any marked direction.

Therefore a sequence of normalized physical charts whose inhomogeneous
H^(1/2) difference energy tends to zero has uniformly matching radial and
sharp spectral microscope profiles, for **every** integer cutoff and
mark. This is an actual reusable sufficient implication and is not
restricted to the binomial example. It identifies the physical
obstruction as a failure of uniform spectral partial-sum control, not
necessarily a failure of a positive coefficient mass bound.

No claim is made that the source-defined KKL carrier charts have such
vanishing difference energy, or that their physical charts can be
compared in one normalized exterior Laurent coordinate. Those are
explicit remaining geometric interfaces. The logarithmic-clock limit
of general signed/complex spectra need not be monotone, and the
3/8 asymptotic constant is not universal.

Lean: weighted_kernel_norm_sq, low_kernel_budget, high_kernel_budget,
arbitrary_complex_abel_defect, complex_abel_limit. These declarations
are proof candidates until final-head CI confirms them.


## 6. Connection to the actual Mandelbrot exterior, without assuming MLC

The existing mlc_boundary_spectral_program_20261111.md already gives a
Fejer-polynomial uniform-Cauchy criterion for MLC, and
mlc_logarithmic_area_tail_barrier_20261112.md already proves an
inverse-logarithmic area-tail obstruction from imported ray landings.
The following consequence is a different, phase-preserving sharp-cutoff
bridge. It does not assume the boundary extension that it is testing.

Use the actual Laurent expansion and classical Gronwall area theorem
exactly as in the existing spectral program:

    Psi(w)=w-1/2+sum_(j>=1)b_j w^(-j), |w|>1,
    H=sum_(j>=1)j |b_j|^2 < infinity.

Let P_N(z)=sum_(1<=j<=N)b_j z^j and F(z)=sum_(j>=1)b_j z^j.
For t_N=1-1/N, apply the phase-independent Abel estimate with
c_k=b_(k+1) exp(i(k+1) theta). For any K<=N, split the coefficients
at K and apply the same estimate to the zero-padded tail. This gives

    sup_theta |P_N(exp(i theta))-F(t_N exp(i theta))|
       <= (1/N) sum_(j<=K)j |b_j| + sqrt(2 sum_(j>K)j |b_j|^2).

The finite head bound uses 1-t_N^j<=j/N. With fixed K the first term
tends to zero, and then K can be increased because H is finite. Thus
the discrepancy tends to zero uniformly in angle, without any
continuity or landing assumption. This is the crucial extra use of
the finite energy theorem, rather than merely invoking bounded H.

For t_N<=t<=t_(N+1), the derivative bound obtained by Cauchy-Schwarz,

    |F'(t exp(i theta))| <= sqrt(H)/(1-t^2),

implies |F(t exp(i theta))-F(t_N exp(i theta))|<=sqrt(H)/N.
For 2^m<=N<2^(m+1), weighted Cauchy-Schwarz also gives

    sup_theta |P_N(exp(i theta))-P_(2^m)(exp(i theta))|
       <= sqrt(sum_(j>2^m)j |b_j|^2).

The last inequality uses sum_(2^m<j<=N)1/j<=1. Hence as t tends to
one, the dyadic sharp spectral readout at the corresponding frequency
scale differs uniformly by o(1) from the physical radial readout.

In particular, put Q_m(theta)=exp(i theta)-1/2+P_(2^m)(exp(-i theta)).
For each angle theta the full exterior prime-end impression is the set

    intersection_(ell>=1) closure(
      union_(m>=ell) {Q_m(phi): angular_distance(phi,theta)<1/ell}).

Indeed both sides are sequential cluster sets in the plane: use the
uniform matching estimate above in the forward direction and the
specific positive heights t_(2^m) in the reverse direction. The
explicit leading term of Psi(1/(t exp(-i phi))) also tends uniformly
to exp(i phi). Fixed phi=theta gives the analogous radial cluster
set statement. In particular a singleton radial cluster set is not
silently identified with a full impression.

It follows, with the same classical Caratheodory input as the prior
spectral program, that MLC is equivalent to uniform Cauchy convergence
of the unsmoothed dyadic sharp Laurent truncations Q_m. This is not a
new solution: the angle-uniform infinite Cauchy condition is still
open. The impression identity additionally preserves all cluster
points even at nonlanding angles, unlike a criterion restricted to
continuous boundary extensions.

The analytic/area/prime-end inputs and cluster-limit corollaries are
written mathematics, not claimed as completed Lean formalizations.
The formalized phase-independent kernel inequality is the new
quantitative ingredient. The exact Gaussian-rational regression
check_complex_abel.py passed 315 coefficient sequences (45 exact
weighted Cauchy-Schwarz saturators). No assertion of priority for
these classical Fourier/Abel tools, no changes to the earlier ledger
or claims of actual tower construction.
