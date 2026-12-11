# Dyadic Grunsky sidebands: an actual Mandelbrot–Julia spectral transfer

## Claim

This is a separate analytic result for the actual quadratic family, not a
model for an assumed KKL response. Write P_0=0, P_{n+1}=P_n²+c, M for the
Mandelbrot set, Phi for its normalized exterior uniformization and Psi=Phi^{-1}.
Let d=2^n (n>=1). Define A_{d,m} by

    P_{n+1}(Psi(w)) = w^d + sum_{m>=1} A_{d,m} w^{-m}.

This is the dyadic Faber polynomial. Write the normalized inverse dynamical
Böttcher germ as psi_c(W)=W+sum_{k>=1} h_k(c) W^{1-2k}, and let omega be
harmonic probability measure on the parameter boundary. Then:

1. Each h_k is a rational polynomial of degree k. Set H_k(w)=h_k(Psi(w))
   and a_{k,j}=[w^{-j}]H_k(w), j in Z. For each fixed k>=1 and integer j,

       lim_{n->infty} A_{d,(2k-1)d+j} = a_{k,j}.

2. The finite positive measures nu_d=sum_{m>=1}(m/d)|A_{d,m}|² delta_{m/d}
   converge weakly to the probability measure sum_{k>=1}p_k delta_{2k-1}, where

       p_k=(2k-1) int |h_k(c)|² d omega(c).

   This uses the published almost-everywhere zero-area theorem for dynamical
   filled Julia sets, NOT zero area or local connectivity of M.

3. Every band has quantitative positive mass: p_k >= 1/(8 k²).
   Hence sum_{k>K} p_k >= 1/[8(K+1)], and the first moment of the limiting
   measure is infinite. For every fixed finite frequency-ratio cutoff, a
   positive amount of energy survives outside it.

4. The full normalized exterior Grunsky operator has essential norm one.
   No compact perturbation of that operator can yield a strict contraction.
   This conclusion applies to the raw exterior operator, not automatically
   to any marked or renormalized KKL response operator.

5. Let M_r be the compact region bounded by Psi(|w|=r), r>1, and M_1=M.
   Let K_c(R) be the dynamical compact equipotential region bounded by
   psi_c(|W|=R), R>1, and K_c(1)=K_c. For every fixed T>=0,

       lim_{n->infty} (1/(pi d)) int_{M_{exp(T/d)}} |P'_{n+1}(c)|² dA(c)
          = int area(K_c(exp(T)))/pi d omega(c).

   At T=0 this tends to zero; at positive T the limit is the full averaged
   dynamical equipotential area profile.

## Evidence

### A. Quadratic coefficient algebra

Oddness follows by uniqueness of the normalized inverse Böttcher germ.
Putting B_c(t)=1+sum_{k>=1}h_k(c)t^k gives

    B_c(t²)=B_c(t)^2+c t.

The coefficient recursion is h_0=1 and

    2h_{n+1}=1_{2|(n+1)} h_{(n+1)/2}
              -sum_{i=0}^{n-1} h_{i+1}h_{n-i}-1_{n=0}c.

Thus h_1=-c/2, h_2=-c/4-c²/8, and induction gives deg h_k<=k.
For l_k=[c^k]h_k, all lower-degree terms disappear in the leading
coefficient recurrence: L(t)=sum l_k t^k satisfies L²=1-t and L(0)=1.
Therefore 2(1-t)L'=-L, l_1=-1/2, and

    2(k+1)l_{k+1}=(2k-1)l_k, k>=1.

All l_k are nonzero. Put Q_k=k²(2k-1)l_k². Then Q_1=1/4 and

    Q_{k+1}=(1-1/(4k²)) Q_k.

By induction Q_k >= (1+1/k)/8. Indeed

    (1+1/k)(1-1/(4k²))-(1+1/(k+1))
      = (3k+1)(k-1)/(4k³(k+1)) >= 0.

In particular (2k-1)l_k²>=1/(8k²). This entire algebraic argument has
a Lean implementation in formalization/weighted/DyadicGrunskySidebands.lean.

### B. Exact parameter/dynamical identity at infinity

The classical quadratic parameter uniformization is Phi(c)=phi_c(c),
where phi_c is the normalized dynamical Böttcher coordinate. The functional
equation gives phi_c(P_{n+1}(c))=Phi(c)^d for c sufficiently large.
Consequently as Laurent germs at infinity,

    P_{n+1}(Psi(w))=psi_{Psi(w)}(w^d)
                  = w^d+sum_{k>=1}w^{-(2k-1)d} H_k(w).

To justify the substitution with variable c, the normalized inverse germ
is jointly holomorphic for |c|<=1 and sufficiently large |W| (the
standard Böttcher construction converges uniformly on this compact
parameter disk). Cauchy's estimates on the two variables give
|h_k(c)|<=C(k+1)R^{2k} max(1,|c|)^k for some C,R. Because deg h_k<=k,
the same polynomial bound holds for all c. With c=Psi(w)=w+O(1)
and W=w^d, d>=2, the resulting expansion converges absolutely and
locally uniformly for sufficiently large |w|. More explicitly, its
functional equation and leading term identify it with the unique
normalized germ in W for each fixed c. On the region of sufficiently
large |c|, |W|=|Phi(c)|^d, that branch is the inverse of phi_c:
the usual Böttcher inverse is univalent outside the circle
|W|=|Phi(c)|^{1/2}, and the convergent expansion agrees there wherever
both are defined by continuation from infinity. In particular the
identity holds in a neighborhood of parameter infinity. The bound
k-(2k-1)d<=-1 proves the dyadic Faber assertion too.

The exact coefficient identity is

    A_{d,m}=sum_{l>=1} a_{l,m-(2l-1)d}.

This sum is finite, since a_{l,j}=0 for j<-l. For m=(2k-1)d+j,
all terms l>k vanish once 2d>j+k+1. Indeed
2(l-k)d>j+l, using d>=1. The l=k term is a_{k,j}. All earlier terms
tend to zero: H_l has a bounded boundary function after subtracting
its finite positive Laurent part, and its negative Fourier coefficients
tend to zero by Parseval. The boundary functions exist almost everywhere
by Fatou's theorem, with Psi(e^{i theta}) interpreted only as a radial
limit. No continuity is assumed.

For a quantitative version, apply the polynomial area identity in
part C to the fixed polynomial h_l instead of P_{n+1}. It gives

    sum_{j>=1} j |a_{l,j}|² <= sum_{s=1}^l s |a_{l,-s}|² < infinity.

Thus every fixed earlier sideband leaks at most O(d^{-1/2}) into a
fixed offset of the k-th sideband; constants may depend on k,j.
This strengthens convergence without assuming uniform boundary regularity.

### C. Area identity and the full row energy

For r>1 the positively oriented analytic Jordan curve Psi(r e^{i theta})
bounds M_r. Green's theorem for a polynomial P gives

    int_{M_r}|P'|² dA = (1/(2i)) int_{partial M_r} conjugate(P) dP.

Orthogonality of the Laurent modes yields exactly

    (1/(pi d)) int_{M_r}|P'_{n+1}|² dA
       = r^{2d}-sum_{m>=1}(m/d)|A_{d,m}|² r^{-2m}.

As r decreases to 1, M_r decreases to M, and the polynomial Jacobian is
bounded on a fixed M_r. Monotone convergence on the series and continuity
from above on the integral give

    sum_{m>=1}|G_{d,m}|² = 1-(1/(pi d))int_M |P'_{n+1}|² dA <= 1,

where G_{d,m}=sqrt(m/d)A_{d,m} is the normalized Grunsky row.
For arbitrary finite combinations of Faber polynomials F_q/sqrt(q),
the same area argument gives the contraction inequality for the full
normalized Grunsky row operator, with no dyadic restriction. One may
define the operator by taking these rows as images of basis vectors;
this avoids a convention about transpose/conjugation.

### D. Saturation by the actual dynamical spectrum

Parseval applied to H_k yields

    sum_{j in Z}|a_{k,j}|²=int |h_k(c)|² d omega(c).

For c in M the normalized dynamical map is univalent on |W|>1, and
the same area identity with P(z)=z gives

    sum_{k>=1}(2k-1)|h_k(c)|²=1-area(K_c)/pi.

The parameter harmonic measure equals the quadratic bifurcation
probability measure. By Dujardin–Favre, Theorem 8, Theorem 10 and
Corollary 11, K_c=J_c with Hausdorff dimension <2 for omega-a.e. c.
In particular area(K_c)=0 omega-a.e. Tonelli therefore gives sum p_k=1.

To see that nothing escapes the sidebands, choose a finite packet of
indices (k,j) whose limiting mass sum (2k-1)|a_{k,j}|² exceeds 1-eps.
For sufficiently large d the corresponding m=(2k-1)d+j are distinct
and positive. Part B gives convergence of the mass of the finite
packet to that sum, and the total row budget is at most 1. Hence the
complement has limsup mass at most eps. Against any bounded continuous
test function, each finite packet converges to the appropriate odd
integer point masses, while the complements of both measures have
arbitrarily small mass. This proves the full weak convergence, including
tightness, not merely coefficientwise convergence.

In particular row norms tend to one. The basis vectors e_{2^n} tend
weakly to zero, so every compact operator sends them to zero in norm.
The Grunsky contraction thus has essential norm exactly one.

Since a_{k,-k}=l_k (Psi has leading coefficient one), Parseval and
part A yield p_k>=(2k-1)|l_k|²>=1/(8k²). Integral comparison gives
sum_{k>K}p_k>=1/[8(K+1)] and the harmonic-series comparison gives
sum_k(2k-1)p_k=infinity. This proves also
liminf_{d=2^n->infty} int x d nu_d(x)=infinity, by finite packets
(or bounded continuous truncations of x).

For example p_1=(1/4)int |c|² d omega.
Writing Psi(w)=w-1/2+sum_{j>=1}b_j w^{-j}, Parseval gives
p_1=(5/4+sum |b_j|²)/4. The disk |c|<=1/4 lies in M by the
invariant-disk test, so the area theorem gives sum j|b_j|²<=15/16.
Thus 5/16<=p_1<=35/64; at least 29/64 of the limiting row energy
lies outside the first band.

### E. The two-scale Jacobian transfer

For T>0 substitute r=exp(T/d) in the exact identity of part C:

    (1/(pi d))int_{M_r}|P'_{n+1}|² dA
      = exp(2T)-int exp(-2Tx) d nu_d(x).

Weak convergence applies to the bounded continuous test function on
[0,infty). The limit equals

    exp(2T)-sum_k p_k exp(-2(2k-1)T)
      = int area(K_c(exp(T)))/pi d omega(c),

again by the dynamical area identity and Tonelli. At T=0 use the row
identity directly and sum p_k=1. This is a parameter-space/dynamical-space
identity on actual regions, without a prime-end landing assumption at
all angles. It does not imply that M has area zero.

## Dependencies

Classical quadratic Böttcher uniformization and Faber polynomials
(in particular the parameter coordinate Phi(c)=phi_c(c)); Green's theorem,
Fatou radial limits and Parseval, classical Grunsky normalization.
R. Dujardin and C. Favre, Distribution of rational maps with a
preperiodic critical point, American Journal of Mathematics 130 (2008),
979–1032, https://arxiv.org/abs/math/0601612, Theorems 8 and 10,
Corollary 11. The almost-everywhere dynamical zero-area input is essential
to the total-mass equality. Without it one still obtains the coefficient
limits, finite-packet lower bounds and a lower bound on asymptotic row
energy by the averaged dynamical area deficit.

Existing archive: Ewing–Schober/Jungreis coefficient machinery in
research/independent_audits/verify_mlc_spectrum_extended.py. The active
phase-locked shell and necklace contributions concern a different problem;
this result does not assume them.

## Boundary

Partial contribution to H2_RESPONSE_REALIZATION: a new analytic constraint
on the full exterior Grunsky state. No equality with the marked KKL
response, no MLC proof, no implication that finite-dimensional marked
response calibration is impossible. Essential norm one rules out only
strict contraction in this *unmodified full exterior operator* up to
compact perturbation. One can still investigate genuinely noncompact
preconditioning or a different geometric state.

Lean formalization covers the coefficient recursion, degree bounds,
leading coefficient recurrence and lower floor, band separation,
finite readout limits and finite energy accounting. The analytic
uniformization, harmonic measure, Green/Parseval identities, weak
measure limit and essential norm theorem above are written proofs
using the stated classical imports; they are not claimed kernel-proved
in Lean. See the PR checks for actual verification status. No claim of
worldwide priority is made.

## Attribution

Research synthesis and Lean development: OpenAI GPT-6.2.
