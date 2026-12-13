---
ledger: H4_RIGIDITY
result: obstruction
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="adic-exterior-rigidity-20261210"></a>

# Exact arithmetic of the quadratic exterior logarithmic derivative

This narrowed packet is a separate arithmetic direction relevant to the rigidity question, not a proof of H4, any marked-width gate, or MLC. The exact all-index law is about the stabilized formal rational series of actual critical polynomials. The analytic identification with the exterior logarithmic derivative uses the classical parameter Böttcher construction and is explicitly separated below.

## Claim

Let P_0(c)=0, P_(m+1)(c)=P_m(c)^2+c, and R_m(t)=t^(2^m)P_(m+1)(1/t), with R_m(0)=1. Define the integer formal series J_m=tR'_m/R_m and let a_k be the stabilized coefficient [t^k]J_m/2^m.

For every positive k, writing s_2(k) for its binary digit sum,

    a_k = odd integer / 2^s_2(k),   |a_k|_2=2^s_2(k).

In particular |a_(2^n-1)|_2=2^n for n>=1, and |a_k|_2<=2^n on 2^n-1<=k<2^(n+1)-1. For 0<r<1 the exact Gauss envelope is

    max_(k>=1)|a_k|_2 r^k = max_(n>=1)2^n r^(2^n-1).

The complex scalar extension of the stabilized formal series admits no nonzero polynomial relation with coefficients in C[t]. The same obstruction applies to any locally uniform holomorphic limit of the actual normalized reciprocal critical-polynomial logarithmic derivatives near zero, by the analytic Taylor transfer in the Lean module. Under the classical exterior uniformization and normalized-root limit this function is F(t)=tH'(t)/H(t), H(t)=t Phi(1/t), where Phi is the normalized exterior map of the actual Mandelbrot set. These statements do not assume a boundary extension.

**Scope split:** The broader prime-power Multibrot valuation/unit theorem remains a separate draft on [the prime-power research branch](https://github.com/dovvnloading/loops-research-archive/tree/research/adic-exterior-prime-power-formalization-20261210). Its full counting lemma is not included in this proposed merge. The general-base carry and first-coefficient arithmetic already passed independent CI; the newer pinned-unit counting approach is still being formalized.

## Evidence

### 1. Arithmetic proof

The recurrence R_0=1, R_(m+1)=R_m²+t^(2^(m+1)-1) gives, for g=2^(m+1)-1,

    J_(m+1)-2J_m=t^g(g R_m-2tR'_m)/(R_m R_(m+1)).

The inverse factors exist over the integers. Their constant coefficients give an odd numerator at each new clock. All coefficients below g stabilize on division by 2^(m+1). This proves the staircase.

The full proof is in [DIGIT_LAW.md](DIGIT_LAW.md). A weighted congruence subring controls the forward critical coefficients:

    [c^j]P_(m+1)=2^(s_2(j)-1) * odd integer, 1<=j<=2^m.

On reversal, [t^i]R_m has valuation m-1-s_2(i-1). The carry inequality s_2(a)+s_2(b)+2<=m+s_2(a+b+1) for a+b+1<2^m forces every nonlinear Newton summand to have one extra factor of two. The linear term in R_m J_m=tR'_m then gives v_2([t^k]J_m)=m-s_2(k) for 0<k<2^m, yielding the stabilized law. The same argument gives the exact finite arithmetic norm moment spectrum; for real q, the sum over 1<=k<2^m is (1+2^q)^m-1.

### 2. Formal algebraicity obstruction

At positive rational radius r<1 the coefficients' weighted norm tends to zero, since |a_k|_2<=k+1. The maximum is attained. Choose the least maximizing index of each of two series; at their summed index the product has one strictly largest weighted summand. The ultrametric inequality gives exact multiplication of maxima. As r increases to one the dyadic peaks are unbounded. Any nonzero polynomial relation over Q[t] would have a highest degree term whose weighted norm strictly exceeds the bounded lower terms, a contradiction. QuadraticExteriorGauss.lean formalizes this nonrelation directly for finite polynomial coefficient families.

To pass to complex coefficients, choose a rational linear functional L:C→Q sending a specified nonzero coefficient of the highest-degree polynomial to one. Such a functional exists by the vector-space dual separation theorem. Apply it coefficientwise to the alleged complex formal-series relation. Multiplication by the rational-coefficient exterior series commutes with the projection, so the resulting rational relation retains a nonzero top polynomial. QuadraticExteriorComplex.lean formalizes this exact argument.

### 3. Analytic identification: classical input and formal transfer

For sufficiently small complex t, the normalized holomorphic roots H_m=R_m^(1/2^m) with H_m(0)=1 converge locally uniformly to H(t)=t Phi(1/t) by the classical parameter Böttcher construction. A direct written convergence argument: for |c|>=4, all |P_j(c)|>=|c| and grow at least geometrically; thus |c/P_j(c)^2|<=1/4. The normalized logarithms telescope via the uniformly bounded logarithms of 1+c/P_j(c)^2, with summable weights 2^(-m-1). They converge uniformly on |t|<=1/4; the normalized escape-rate identity identifies the exponential with H. Differentiation on smaller disks and nonvanishing imply local uniform convergence of the actual normalized jets J_m/2^m to F=tH'/H. No local connectivity hypothesis is used.

QuadraticExteriorAnalytic.lean proves the finite Taylor identity for the actual normalized reciprocal-polynomial logarithmic derivative and the general local-uniform holomorphic limit transfer (Taylor_limit). Its analytic nonrelation endpoint uses the limit hypothesis, not an assumption about the Taylor coefficients. Existence of the exterior map, its classical normalized-root identification, and the written convergence argument above are not themselves formalized as a Mandelbrot uniformization construction in Lean. Thus the physical analytic application uses a named classical input. The statement that algebraicity of H would imply algebraicity of tH'/H, by differentiating a minimal polynomial in characteristic zero, is a standard written corollary; swapping coordinates gives the inverse-map obstruction.

The harmonic-measure application is also a written classical corollary: the normalized exterior Cauchy transform is the Cauchy transform of the equilibrium probability measure, and expansion at infinity identifies a_k=-integral z^k dmu. This is about complex analytic moments, not mixed moments or boundary multifractal dimensions. The measure identity itself is not kernel-formalized here.

### 4. Verification

See [REFEREE.md](REFEREE.md) for the separate AI self-referee review, previous full successful checks and exact verification boundaries. The five arithmetic/Gauss modules compiled and passed the full axiom audit on PR head 7b60c06f42dcbec13b8515dfd04e4d3f85d1980d (weighted run 48617759095). The added complex coefficient nonrelation module compiled and passed its full audit on 160b19c6e817daa216d6343c6000f87252d4339f (weighted run 48629024885). The analytic module has its own final-head verification gate; proof source is not evidence of kernel success by itself.

The narrow packet keeps the exact finite arithmetic scripts, plus a companion-matrix trace check independent of the logarithmic derivative recurrence. The prior ten-degree prime-power tests and broader referee checks are retained on the separate branch. All checks on the actual narrowed head must succeed before merger.

## Dependencies

- Existing `QuadraticCriticalTransversality.lean` for the genuine critical orbit.
- Douady–Hubbard, *Étude dynamique des polynômes complexes*, Orsay notes (1984–85), Exposé VIII; also Ghioca–Krieger–Nguyen, *A Case of the Dynamical André–Oort Conjecture*, IMRN (2016), §2, DOI 10.1093/imrn/rnv143, for the normalized parameter Böttcher coordinate.
- Baker–DeMarco, *Preperiodic Points and Unlikely Intersections*, Duke Math. J. 159 (2011), §2, for the equilibrium potential; Ransford, *Potential Theory in the Complex Plane*, chapter 5, for the classical Cauchy transform interpretation.
- No open ledger row is used as a mathematical premise.

## Boundary

No new MLC case, no H4 status promotion, no geometric multifractal or uniform complex boundary modulus conclusion. Algebraicity of the full exterior germ is excluded under the specified classical analytic identification; this does not exclude approximate algebraic charts or other H4 routes. The general prime-power theorem is kept outside this proposed merge. Publication priority is not established. No human specialist review is claimed.

## Attribution

Related prior denominator work: Bielefeld–Fisher–von Haeseler (1993), Bittner–Cheong–Gates–Nguyen (2017), Shimauchi (2019), Beretta et al. (2022). The exact all-index law here concerns the logarithmic derivative, not the inverse mapping coefficients. Released under the repository CC0 terms.
