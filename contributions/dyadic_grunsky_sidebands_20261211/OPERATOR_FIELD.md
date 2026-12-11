# The multiple-clock Grunsky field and resonant calibration obstruction

Continuation of NOTE.md. All maps and polynomials in this argument refer to the actual quadratic family. The target is the unmodified exterior Grunsky operator, not an assumed identification with the KKL marked response.

## 1. The exact Faber lift at every fixed multiple of the clock

Let d=2^n, P=P_(n+1), and let F_q^c denote the monic dynamical Faber polynomial of the inverse Böttcher germ psi_c. Put B_c(t)=t psi_c(1/t)=1+sum_(k>=1)h_k(c)t^(2k). The recurrence in NOTE.md is precisely B_c(t^2)=B_c(t)^2+c t^2, and deg h_k<=k.

Work over Q[c], with formal parameter t. Call a series B graded when every coefficient at t^j has parameter degree at most floor(j/2). The graded series form a subring. A shift t^s a(c) preserves the grade when 2 deg(a)<=s.

A constructive Faber recursion avoids any unproved analytic coefficient identity:
F_0^c(z)=1, and for q>=1 put a_(q,i)(c)=[t^(q-i)] B_c(t)^q, 0<=i<q, and

    F_q^c(z)=z^q-sum_(0<=i<q) a_(q,i)(c) F_i^c(z).

Writing S_q(t)=t^q F_q^c(psi_c(1/t)) gives exactly

    S_q=B_c^q-sum_(i<q) t^(q-i) a_(q,i) S_i.

Induction proves S_q=1+O(t^(q+1)); at t^r, 1<=r<=q, only i=q-r has a nonzero contribution from the sum, and cancels the corresponding coefficient of B_c^q. The same recurrence preserves the grade. It follows that the coefficients in

    F_q^c(psi_c(W))=W^q+sum_(m>=1) C_(q,m)(c) W^(-m)

are rational polynomials satisfying 2 deg C_(q,m)<=q+m. In addition the coefficient of z^i in F_q^c has parameter degree at most (q-i)/2, and F_q^c is monic of degree q. These are actual polynomial statements, not arbitrary coefficient arrays.

The exact parameter/dynamical identity from NOTE.md says P(Psi(w))=psi_(Psi(w))(w^d). For fixed q and d with 2d>q+1, every negative term of the substituted row has maximal Laurent exponent at most (q+m)/2-md<0. The substitution is legitimate as a convergent Laurent germ: on a fixed parameter disk the normalized inverse Böttcher germ is jointly analytic for sufficiently large W, and Cauchy's estimates bound its row coefficients exponentially in m. Polynomial degree bounds extend the estimates to |c| growing like |w|, so the terms w^(-md)C_(q,m)(Psi(w)) converge normally near infinity. Therefore the monic polynomial F_q^c(P(c)) has exactly the Faber principal part w^(qd). By uniqueness:

    F_(qd)^M(c)=F_q^c(P_(n+1)(c)).

In particular the threshold 2d>q+1 is explicit. The weighted polynomial degree proof also gives degree qd and leading coefficient one directly. This is an identity of polynomials in the parameter, not an evaluation only at boundary parameters.

For a_(q,m,j)=[w^(-j)] C_(q,m)(Psi(w)) we obtain

    A^M_(qd,md+j) -> a_(q,m,j)  (d=2^n -> infinity).

Indeed the exact coefficient sum is sum_(l>=1) a_(q,l,j+(m-l)d). For l>m all terms vanish when 2d>2j+q+m+1, by the support bound 2j'<-(q+l). For l<m the arguments tend to +infinity, and the fixed polynomials C_(q,l)(Psi) have bounded radial boundary values after subtraction of their finite positive Laurent parts. Parseval gives decay of these Fourier coefficients. The proof uses no continuous boundary extension of Psi.

## 2. An exact self-similar operator in dynamical space

For each connected quadratic filled Julia set the functional equation gives

    F_(2q)^c(z) = F_q^c(z^2+c).

Both sides are monic, and after evaluation on psi_c the right hand side is W^(2q)+O(W^-2), so the identity follows from Faber uniqueness. For normalized dynamical Grunsky entries G_c(q,m)=sqrt(m/q) C_(q,m)(c) this gives

    G_c(2q,2m)=G_c(q,m),  G_c(2q,2m+1)=0.

The normalized Grunsky matrix is symmetric (the log difference quotient has symmetric coefficients), hence indices with different powers of two dividing them do not interact. Partition positive integers as 2^v times an odd integer. The corresponding Hilbert decomposition is an exact orthogonal direct sum, with each block a copy of the odd-odd block.

For harmonic-measure-almost every parameter, the filled Julia set has zero planar area by Dujardin–Favre, Distribution of rational maps with a preperiodic critical point, Theorems 8 and 10 and Corollary 11 (https://arxiv.org/abs/math/0601612). The area identity applied to arbitrary finite linear combinations of normalized Faber polynomials makes G_c an isometry for such c. Symmetry makes it unitary: if J is complex conjugation then G_c^*=J G_c J, so the adjoint is also an isometry. This gives GG^*=G^*G=I. The exceptional parameters are not assumed to have zero area.

There is a different exact dyadic identity for the Mandelbrot operator. From NOTE.md, A_(d,m)=0 for m<d-1 and A_(d,d)=1/4 (h_1(c)=-c/2 and the constant coefficient of Psi is -1/2). By Grunsky symmetry, on the closed span D of basis vectors indexed by d=2^n, n>=1, we therefore have

    projection_D G^M|_D = (1/4) I_D.

Indeed for distinct dyadic indices the smaller index is strictly less than the larger minus one. As the full dyadic row norm tends to one, the squared norm leaking out of D tends to 15/16. Restriction to the dyadic coordinates alone is thus highly lossy, even though the full operator asymptotically saturates the energy bound.

## 3. Strong, rather than merely coefficientwise, operator transfer

Use the row convention that G^M sends e_N to its normalized Faber row, and similarly for G_c. By symmetry this agrees with the ordinary column convention. Both are contractions by the area identity.

Let H=ell^2({0,1,2,...} x Z). For each even d reindex a positive frequency N uniquely as N=md+j, -d/2<=j<d/2, m>=0. This defines an isometric embedding J_d of the original frequency Hilbert space into H. Let V_d send e_q to e_(qd) for q>=1. Let c(theta) be the a.e. radial value of Psi(exp(i theta)). Normalized angle measure pushes forward to omega_M.

For every finitely supported x on the positive integers, J_d G^M V_d x converges in every fixed coordinate to the Fourier coefficient array of

    Lx(theta,m)=(G_(c(theta)) x)_m, m>=1,

with the m=0 channel set to zero. The m>=1 assertion is the preceding coefficient limit and the factor sqrt((md+j)/(qd)); the fixed m=0 frequencies are eventually outside the negative support of every fixed row. Each G_c entry is a polynomial in c times a real normalization, so the field is measurable on finite vectors and extends by its contraction bound.

Parseval and the a.e. isometry give norm(Lx)=norm(x). The approximating maps are contractions. Coordinate convergence together with saturation of the norm budget therefore implies norm convergence: take a finite set of coordinates carrying all but epsilon of the limiting energy; convergence holds on the set, and the total bound controls the squared norm outside it. Density of finite vectors and the common contraction bound extend this to all x in ell^2. Thus

    J_d G^M V_d -> L strongly.

The limit is an isometry into L^2(S^1;ell^2(N+)), represented in Fourier coordinates, not a statement of operator-norm convergence, nor a strong limit of G^M itself without reindexing.

## 4. Phase modulation: embedding a noncompact local field into actual parameter polynomials

For a finite set of clock indices q and fixed parameter polynomials R_q(c), form the actual polynomial

    U_d(c)=sum_q (1/sqrt(q)) R_q(c) F_(qd)^M(c).

Define an input vector x_d by the positive Laurent coefficients of U_d(Psi):

    x_(d,N)=sqrt(N/d) [w^N] U_d(Psi(w)), N>=1.

The expansion of U_d in parameter Faber polynomials is obtained by its positive Laurent coefficients (with a possible irrelevant constant term); hence the actual operator output is exactly

    (G^M x_d)_M=sqrt(M/d) [w^(-M)] U_d(Psi(w)).

For d sufficiently large (depending only on the degrees of the finite R_q), multiplication by R_q(Psi) does not turn any term of the dynamical negative row into a nonnegative Laurent term. Thus the input is just the shifted Fourier coefficients of R_q(Psi)w^(qd)/sqrt(q). For one q, the weight sqrt(N/(qd)) is uniformly bounded on its positive support N<=qd+deg R_q, and tends to one on each fixed offset. Parseval gives uniform control of its offset tails. Distinct fixed q have disjoint finite-offset packets eventually. By approximating each R_q(Psi) by finitely many Fourier coefficients, we obtain

    ||x_d||^2 -> sum_q int |R_q(c)|^2 d omega(c).

Each x_d is finitely supported and weakly tends to zero in the original Hilbert space: the norm is bounded and each fixed original coordinate tends to zero by the shifted Fourier representation.

For an output channel m>=1 and fixed offset j, the limiting normalized coefficient is the j-th Laurent/Fourier coefficient of

    sum_q G_c(q,m) R_q(c).

In fact apply the same finite sideband separation to the fixed polynomials R_q C_(q,l). The extra polynomial factor increases the support bound by its fixed degree. The contribution of R_q(Psi)w^(qd) at negative frequency md+j goes to zero by Fourier decay. At fixed low output frequencies m=0 the dynamic part eventually vanishes and the leading part goes to zero after normalization. Parseval and the pointwise isometry again exhaust the input norm budget, so J_d G^M x_d converges strongly to this modulated field.

For the input coordinates the limiting phase convention is the coefficient of w^j at carrier qd+j; for output coordinates it is the coefficient of w^-j at md+j. These conventions correspond to opposite Fourier orientations. No conjugation is inserted into the linear operator; the norm assertions are independent of this Fourier convention. The asserted phase space is the closure of polynomial amplitudes R_q(c(theta)), not all of L^2(S^1) unless a separate density theorem is supplied.

This upgrades the spectral row law to localized wave packets in actual parameter polynomials, with a norm-exact limiting response.

## 5. No resonance-preserving ratio filter can give strict essential contraction

Let s:(0,infinity)->C be continuous at 1, and suppose the entrywise filtered matrix

    T_(M,N)=s(M/N) G^M_(N,M)

defines a bounded operator in the row convention. No assertion is made that every bounded scalar function is a bounded Schur multiplier. If s(1)=1, then

    ||T||_ess >= 1.

Proof uses only q=1 in section 4. For any nonzero polynomial R, use U_d=R P_(n+1). Write r_j=[w^-j]R(Psi(w)). Its input at N=d-j is sqrt(N/d) r_j. On every fixed finite offset set, the entries of T differ from those of G^M by a factor tending uniformly to zero because s(M/N)->1 when N=d+i and M=d+j. On the input offset complement, boundedness of T and G^M gives a norm bound by (||T||+1) times the input tail. By first increasing the finite input offset window, then increasing d, the limiting output at M=d+j is unchanged. It is [w^-j](R(Psi) h_1(Psi))=[w^-j](-R(Psi) Psi/2). The finite output packet norm inequality followed by Parseval yields

    liminf_d ||T x_d|| >= (int |R(c)|^2 |c|^2/4 d omega(c))^(1/2).

Divide by the limiting nonzero input norm. Any compact K sends the bounded weakly-null x_d to zero in norm, so the same lower bound applies to ||T+K|| and thus to the essential norm.

Take R=R_L(c)=((2-c)/4)^L. On M, which lies in |c|<=2, the modulus of (2-c)/4 is at most one, with equality only at c=-2. The latter follows from equality in the Euclidean norm bound (or its squared real/imaginary expansion). The point -2 belongs to the boundary. Harmonic measure has full support on the boundary of the full continuum: every open neighborhood meeting the boundary has positive harmonic measure (for this regular exterior Green function this also follows from the support of its distributional Laplacian; a neighborhood where the Laplacian vanishes would extend the nonnegative Green function harmonically across a zero, contradicting the strong minimum principle).

For every neighborhood U of -2 choose 0<=r<s<1 such that the peak modulus on M\U is at most r and is at least s on some smaller neighborhood of -2. The smaller neighborhood has positive harmonic measure. Then the normalized mass outside U is bounded by a constant times (r/s)^(2L), and tends to zero. By continuity of |c|^2/4, the above lower bound on the squared norm ratio tends to one. Since K was arbitrary, this proves the claim.

More generally the same argument gives ||T||_ess >= |s(1)| when the value at one is arbitrary. For contractive filters with s(1)=1, equality holds. Genuine examples of such noncompact ratio masks are s(t)=exp(-alpha*(log t)^2) with alpha>=0: they are averages of unitary diagonal phase conjugations of G^M, using the characteristic function of a centered real Gaussian. Thus this is not a vacuous class of bounded filters.

The dynamical endpoint explains the obstruction: at c=-2, the actual inverse Böttcher map is W+W^-1, since its quadratic image under z^2-2 is W^2+W^-2. The Chebyshev recurrence gives F_q(W+W^-1)=W^q+W^-q for q>=1, so G_-2=I. The polynomial amplitudes are a way to expose that resonant endpoint in the actual parameter operator, not merely in a limiting abstract field.

A strict calibration of the full exterior operator up to compact error must therefore modify resonant channels, or use more information than frequency ratios. It is not enough to remove distant frequency interactions or discard compact errors. This does NOT imply a no-go for the actual KKL Value state: that state may have a different norm, a different domain, phase restrictions, or a separate analytic realization. In particular a scalar contraction is trivial if one is free to rescale the entire operator; the open question is what rescaling preserves the physical observables and composition.

## 6. Matrix-valued local Jacobian transfer

The preceding row limits also extend the spatial Jacobian theorem of NOTE.md. For q,r fixed positive integers, T>0 and d=2^n, put

    mu_(d,T)^(q,r) = 1_(M_exp(T/d)) (F_(qd)^M)' conjugate((F_(rd)^M)') dA/(pi*d*sqrt(q*r)).

These finite complex measures converge weakly to

    [ int_(K_c(exp(T))) (F_q^c)' conjugate((F_r^c)') dA / (pi*sqrt(q*r)) ] d omega(c).

The matrix is positive semidefinite in the Dirichlet sense. For a proof, repeat the Stokes calculation in NOTE.md with F_(qd)^M and F_(rd)^M in place of the same P. The positive modes in the boundary expression have carriers q and r; they contribute only when q=r. The negative modes with common carrier m contribute

    - (m/sqrt(q*r)) exp(-2mT) C_(q,m)(c) conjugate(C_(r,m)(c)).

Mixed carriers vanish against a bounded limiting angular multiplier by the Riemann–Lebesgue lemma. The row support bound implies that contributing negative frequencies have m_actual/d bounded away from zero for each fixed q and sufficiently large d. The norm saturation and exp(-T m_actual/d) weights give the same finite-packet L^2 approximation for the boundary value and its derivative divided by d as in NOTE.md; Cauchy–Schwarz controls the mixed product. The resulting expression is exactly the dynamical mixed Faber Dirichlet area identity, by Green's theorem. The Stokes correction against the derivative of a smooth parameter test is O(d^-1/2): F_(qd)^M equals F_q^c(P) and P is uniformly bounded on the contour at fixed T, so all fixed polynomials F_q^c(P) are uniformly bounded there and inside by the maximum principle; the full Dirichlet energies are O(d) by the area identity. All supports lie in a fixed compact set. Smooth-test density completes the proof. At T=0 the mixed measure tends to zero in total variation by Cauchy–Schwarz and vanishing normalized diagonal integrals.

Thus the limit transports not just energy distributions but mixed response forms on each finite family of actual Faber observables. It remains a harmonic-measure field, not a pointwise description at every exceptional prime end.

## 7. Formalization and exact regression

DyadicFaberOperator.lean develops the graded series ring, the triangular polynomial Faber construction, weighted parameter degrees, normalized evaluation and vanishing principal coefficients, the explicit lift-gap inequality and multiple-clock sideband limits, abstract exact valuation blocks, Chebyshev evaluation, and the unique disk peak at -2.

GrunskyResonance.lean connects the composed polynomial to the actual quadratic orbit polynomials, proves the formal dynamical functional equation, and gives Hilbert-space coordinate saturation, norm lower bounds from finite output packets, finite multiplier stability, and measure peaking inequalities.

The exact rational regression check_faber_lift.py is independent of the Lean proof. It checked 584 normalized dynamical coefficients, 4 doubled polynomial/row identities, 8 Chebyshev rows, and 1,460 normalized coefficients across 20 parameter-clock compositions. The same test independently constructs the parameter series by the Jungreis/Ewing–Schober recursion.

The analytic identification of the two uniformizations, Grunsky area formula, harmonic-measure zero-area input, radial boundary/Parseval and Stokes arguments are explicitly imported classical analysis or written proofs; they have not been fully kernel-formalized. No proof of MLC, no claimed identification with a KKL marked response, no ledger promotion, no claim of worldwide priority. The new Lean source is subject to actual final-head CI; earlier compiler errors in DyadicGrunskySidebands were used to repair that source. No independent human referee review.


## 8. An exact discontinuity law at positive-area Julia sets

There is a distinct obstruction to strong operator compactness in the field
itself. The map c -> G_c is weak-operator continuous on M: each fixed entry
is a polynomial in c times a normalization, and the common contraction
bound extends finite-vector convergence to weak operator convergence.
If area(K_c*)=0, G_c* is isometric, so the coordinate-saturation argument
gives strong convergence G_c_i -> G_c* for every c_i -> c* in M, not
only for zero-area approximants. By symmetry the adjoints converge
strongly too.

Conversely, the full support of omega and the Dujardin–Favre theorem
give zero-area parameters c_i -> c* at every boundary point c*.
For these isometries, for each fixed vector x,

    ||G_c_i x-G_c* x||^2 -> ||x||^2-||G_c* x||^2.

This is the inner-product identity for the squared norm of a difference
and weak convergence. For finite x the right side equals

    (1/pi) int_(K_c*) |sum_q x_q (F_q^c*)'/sqrt(q)|^2 dA.

In particular the defect for x=e_1 is area(K_c*)/pi. If area is positive
there cannot be strong continuity at c*. This proves that the
strong-operator (and strong-adjoint) continuity locus of the field on
the actual parameter boundary is precisely the zero-area filled Julia
locus. This is not a claim about local connectivity of parameter space.

There is also an exact frequency escape interpretation. For a finite
output cutoff J, use norm one of the approximating rows and coefficient
convergence to obtain

    lim_i sum_(m>J)|G_c_i(1,m)|^2
       = 1-sum_(m<=J)|G_c*(1,m)|^2.

Then let J tend to infinity. The resulting iterated limit is exactly
area(K_c*)/pi. The lost mass does not vanish with increasingly large
fixed observation windows; it migrates to unbounded frequencies.

The doubling identity repeats the norm defect at every dyadic dilation.
If K is any compact operator on the dynamical frequency Hilbert space,
the vectors e_(2^n) are weakly null, and for each fixed i,

    ||G_c_i-G_c*+K|| >= ||(G_c_i-G_c*) e_1||.

Hence

    liminf_i ||G_c_i-G_c*||_ess >= sqrt(area(K_c*)/pi).

The same argument with repeated dilation of finitely supported x
gives the stronger bound sqrt(||I-G_c*^*G_c*||) in place of the
first-row bound. Indeed the exact repeated block identity shows
||G_c-G_c'||_ess=||G_c-G_c'|| for all connected c,c'.
The difference decomposes into identical blocks at every valuation,
so compact perturbations cannot reduce its norm.

Positive-area quadratic Julia sets are actual, not hypothetical:
X. Buff and A. Chéritat, Quadratic Julia sets with positive area,
Annals of Mathematics 176 (2012), 673–746,
https://doi.org/10.4007/annals.2012.176.2.1, constructs examples
with Cremer fixed points and infinitely satellite-renormalizable
examples on the boundary. Thus the field really has strong-operator
discontinuities, even though all its finite entries are continuous.

The lost norm is an explicit Dirichlet-area defect. A compactification
using only weak matrix entries would lose it. The Lean declarations
weak_norm_defect and tail_defect_limit give the Hilbert norm identity
and finite-window limiting mass transfer; the actual area formula,
boundary density and operator interpretation are the written analytic
bridges.

The same independent regression also checks 64 exact Grunsky symmetry entries, all their cross-parity zeros, and 16 exact parameter dyadic compression entries.
