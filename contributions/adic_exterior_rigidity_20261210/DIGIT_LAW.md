# The binary denominator law and the arithmetic moment spectrum

Follow-up to [NOTE.md](NOTE.md). Date: 2026-12-10. AI: OpenAI ChatGPT GPT-6.2. Human review: none. The new result is an exact all-index written arithmetic proof, with a kernel-verified Lean arithmetic proof at the recorded revision and an independently executed finite audit. The analytic identification still uses the exterior-uniformization argument in NOTE.md. No MLC case or ledger promotion is asserted.

## 1. Full digit law

Let s(k) count the ones in the ordinary binary expansion of k. With the notation of NOTE.md, for every integer k>=1,

    a_k = odd integer / 2^s(k),   |a_k|_2 = 2^s(k).

The preceding Mersenne staircase is the maximum of this entire binary spectrum. In fact the proof identifies exact 2-adic valuations of every nonconstant coefficient of every forward critical-return polynomial as well. The proof below is independent of the finite checks.

## 2. A binary-weighted congruence ring

Write P_(m+1)(x) for the actual critical-return polynomial, and let I be the set of integer polynomials whose coefficient of x^k is divisible by 2^s(k). Binary carries give s(i+j)<=s(i)+s(j), hence I is closed under addition, subtraction and multiplication. (It is a subring, with integer constants allowed.)

Let

    T_m=(product_(0<=j<m)(1+2*x^(2^j))-1)/2,
    B_m=T_m+x^(2^m).

These are integer polynomials. The distinct binary subset sums give

    [x^k]T_m = 2^(s(k)-1) for 0<k<2^m,

and zero otherwise. Thus [x^k]B_m=2^(s(k)-1) for 0<k<=2^m.

The crucial point is P_(m+1)-B_m in I. Here is an induction avoiding any parity count over set partitions. For y=x^(2^m),

    T_(m+1)=T_m+y+2*y*T_m.

Simultaneously maintain

    2*T_m in I,
    2*T_m^2 in I,
    D_m=T_m^2-T_m+x-x^(2^m) in I.

All three hold at m=0. Since 2*y and 2*y^2 are in I, the recurrence maintains the first two via the expansions

    2*T_new = 2*T+2*y+(2*y)*(2*T),
    2*T_new^2 = 2*T^2+2*y^2+(2*y)*(2*T)
                +(4*y)*(2*T^2)+(4*y^2)*(2*T^2)+(4*y^2)*(2*T).

The third follows from

    D_new = D_m+(2*y)*(2*T^2)+(2*y^2)*(2*T^2)+(2*y^2)*(2*T).

Here T=T_m. All terms are products and sums in I, and factors with 4 in place of 2 are also in I. Since 2*B_m lies in I and

    B_m^2+x-B_(m+1)=D_m,

the error E_m=P_(m+1)-B_m satisfies

    E_(m+1)=E_m^2+(2*B_m)*E_m+D_m.

The base E_0=0 establishes the claim. For every 0<j<=2^m, therefore,

    [x^j]P_(m+1) = 2^(s(j)-1) * odd integer.              (A)

The critical polynomial is the genuine one from the quadratic recurrence, not a surrogate.

## 3. Strict carry inequality

For a+b+1<2^m,

    s(a)+s(b)+2 <= m+s(a+b+1).                            (B)

For a direct proof, put k=a+b+1. In adding a and b to obtain k-1, the first v_2(k) output bits are ones, so no carry can start there. There is no carry out of the m-th bit. At most m-1-v_2(k) carries occur. The digit-sum loss of adding two integers equals the number of binary carries (including each propagation). Since s(k-1)=s(k)-1+v_2(k), the displayed bound follows. The Lean source alternatively proves (B) together with the weaker unshifted bound s(a)+s(b)<=m+s(a+b), by induction on m and the four low-bit parity pairs.

## 4. Strict Newton dominance

Fix m and 0<k<2^m. Set r_i=[t^i]R_m and J_i=[t^i]J_m. Reversing (A) and using the m-bit complement identity s(2^m-i)=m-s(i-1) gives, for 0<i<2^m,

    v_2(r_i)=m-1-s(i-1).                                 (C)

The identity R_m J_m=t R'_m, with r_0=1 and J_0=0, gives

    J_k=k*r_k-sum_(1<=i<k) r_i J_(k-i).

We prove by strong induction on k that v_2(J_k)=m-s(k). The linear term has exactly this valuation by (C) and s(k-1)=s(k)-1+v_2(k). Each nonlinear term has valuation

    (m-1-s(i-1))+(m-s(k-i))
      >= m+1-s(k),

by (B) with a=i-1,b=k-i. Every summand is thus divisible by one more power of two than the linear term. There can be no cancellation of its odd normalized numerator. This proves the induction.

For any k>=1 choose m with k<2^m; stabilization gives a_k=J_k/2^m, so v_2(a_k)=-s(k). This proves the full law without a bound on k, and implies a_k is nonzero at every positive index.

## 5. The harmonic-measure interpretation

For the actual compact full Mandelbrot set M of logarithmic capacity one, let mu be its equilibrium probability measure (harmonic measure from infinity). The standard logarithmic-potential representation gives, outside M,

    Phi'(c)/Phi(c) = integral_M (c-z)^(-1) d mu(z).

For sufficiently large |c|, expand the Cauchy kernel uniformly in z and use F(t)=1-c Phi'(c)/Phi(c), t=1/c. It follows that

    a_k = - integral_M z^k d mu(z),  k>=1.

This is a direct written physical interpretation, using the classical equilibrium-potential identity; no boundary extension of Phi or landing of rays is assumed. Every complex analytic moment of the Mandelbrot equilibrium measure is a nonzero dyadic rational with exact denominator 2^s(k). In particular

    |integral_M z^k d mu(z)| >= 2^(-s(k)).

The inequality follows from the nonzero odd integer numerator, not from a complex estimate of geometric size. Neither the measure identity nor its Archimedean corollary is claimed Lean-checked here. The separate QuadraticExteriorAnalytic module is a Taylor transfer from locally uniform limits of the actual normalized jets; it has its own final-head verification gate.

## 6. Exact arithmetic moment spectrum

Among k=1,...,2^m-1, precisely binom(m,j) indices have 2-adic norm 2^j, for j=1,...,m. The distribution is the binomial distribution of independent fair binary digits (with the zero index omitted). For any real q,

    sum_(1<=k<2^m) |a_k|_2^q = (1+2^q)^m-1.

The natural-q partition function is included in Lean for the binary weights. This is an exact multiplicative cascade over the index digits, not a claimed multifractal dimension of the geometric Mandelbrot boundary. In particular the norm sum is 3^m-1, and the squared norm sum is 5^m-1. The exact Gauss envelope of NOTE.md follows by maximizing over the same digit law.

## 7. Validation and boundaries

The exact modular audit check_digit_law.py was executed with m=12. It independently verified all 8,190 nonconstant forward coefficients in twelve generations, all 4,095 stabilized positive logarithmic-derivative coefficients, the exact binomial histogram, and the norm sum. Modulus 2^13 exceeds every valuation needed for these checks. Output:

    EXTERIOR_BINARY_DIGIT_LAW_PASS: m=12; 4095 stabilized jets; 8190 forward coefficients; exact binomial histogram and norm sum
    histogram: [(1, 12), (2, 66), (3, 220), (4, 495), (5, 792), (6, 924), (7, 792), (8, 495), (9, 220), (10, 66), (11, 12), (12, 1)]

Lean source modules: QuadraticExteriorBinaryWeights (actual binary weight, complement, strict carries); QuadraticCriticalDigitCoefficients (weighted polynomial congruence and (A)); QuadraticExteriorDigitLaw (Newton dominance, stabilized exact denominator and partition function). After repairs, all three modules and QuadraticExteriorArithmetic compiled at revision d59db0ca88ba3963ec09492ac77909d50b39e50b, and the complete transitive proof-trust audit passed ([weighted CI](https://github.com/dovvnloading/loops-research-archive/actions/runs/48613706163); REFEREE §8). The first sharp-clock CI failure and subsequent repair history are retained in git. The analytic identification is not included in this kernel result.

This is not a proof of a connection between the non-Archimedean moment spectrum and local connectivity, nor an obstruction to D-finite differential equations: e.g. the analytic hypergeometric sequence 1/binom(2k,k) has the same digit-sum valuations but need not have exclusively dyadic denominators, so the valuation law alone cannot imply that obstruction. See REFEREE.md. It does not close H4_RIGIDITY. A bridge to uniform complex boundary oscillation is still open.

The closest literature located treats dyadic valuations of coefficients of the inverse exterior mapping (e.g. Bittner, Cheong, Gates and Nguyen, New approximations for the area of the Mandelbrot set, Involve 10 (2017), 555–572; Beretta et al., Fractal Fract. 6 (2022), 534). The present proof concerns logarithmic-derivative/harmonic-measure moments, a different sequence. The exact all-index law is derived above; external priority has not been established. For the physical interpretation use standard logarithmic potential theory (e.g. T. Ransford, Potential Theory in the Complex Plane, Cambridge, 1995, chapter 5). Released under the archive CC0 terms.
