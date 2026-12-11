# The algebraic genealogy: an entropy barrier for mesoscopic concentration

This is a further mathematical advance on the necklace reduction, not a claim of MLC. The actual polynomial secant identity, three-visit physical area bank and finite dyadic counting/Cauchy–Schwarz theorem have explicit Lean proof sources in NecklaceGenealogy.lean. The conformal coordinate existence and disk-mean energy charge are written analytic arguments; final kernel and human specialist verification are separate.

## 1. Exact parent–child relation (no boundary landing premise)

Use P_n=f_c^n(0), d=2^(n-1), and, **for this construction only**, the new target R=16. The actual integer polynomial Q_n=P_n−16 has d simple roots b_(n,j), j=0,...,d−1, indexed counterclockwise by the normalized exterior root coordinate of the lemniscate (the argument from NOTE.md works at any R>2). Thus Q_n is not a toy tree polynomial. A child b_(n+1,k) is assigned to b_(n,floor(k/2)) by its exact finite cyclic order.

Write ψ_n for the normalized inverse of φ_n=(P_n/16)^(1/d), on |P_n|>2 with φ_n positive near positive infinity. If |P_(n+1)(c)|≥16 then |P_n(c)|>3: otherwise |c|≤3 (by the elementary large-parameter orbit inequality) and |P_(n+1)|≤12. Hence |c|≤|P_n| and |c/P_n²|≤1/3. Put ℓ=Log(1+c/P_n²), so |ℓ|≤1/2. The normalized holomorphic roots obey

    φ_(n+1)(c) = φ_n(c) exp((log16+ℓ(c))/(2d)).

Indeed their 2d-th powers agree on the connected child exterior; the quotient is a constant root of unity and the positive normalization at infinity fixes it to 1. Continuity extends the identity to its analytic boundary.

In the logarithmic parent coordinate ζ=d log φ_n, lifted to the appropriate strip, the parent is ζ_p=2πij and the two children have the exact positions

    ζ_q=2πij + πi s − (log16+ℓ(q))/2,    s=0,1.

Thus the dyadic relation is actually realized inside the **parent's polynomial chart**, without appealing to an unknown continuous boundary map or choosing unrelated square-root signs. The horizontal phase error is at most 1/4 radian in this scaled coordinate.

For a child q with P_(n+1)(q)=16, |q|≤5 and 11≤|P_n(q)|²≤21: |q|≤|P_n(q)| and |P_n(q)|²=|16−q|≤16+|q|. This gives the upper bound on |q|; the lower and upper norm bounds follow. In particular |P_n(q)|≥16/5.

Lean: transport_root_iff, transport_monic_degree, child_predecessor_gt_three, child_parameter_bound, child_predecessor_squared_bounds, transition_log_argument, transition_log_bound, transition_log_exact. The normalized holomorphic root branch identification is written above.

## 2. The secant is the actual displacement clock

Define the division-free two-parameter polynomial secant by S_0(p,q)=0 and

    S_(m+1)(p,q)=(P_m(p)+P_m(q)) S_m(p,q)+1.

Induction gives P_m(p)−P_m(q)=(p−q) S_m(p,q) for all complex p,q, including the diagonal. For every actual genealogy edge p=b_(n,j), q=b_(n+1,k),

    (p−q) S_(n+1)(p,q)=240+p.

The factors are nonzero: |p|≤16, so 224≤|240+p|≤256. Thus the signed complex displacement is exactly

    q−p = −(240+p)/S_(n+1)(p,q).

This is a parameter-polynomial expression over two algebraic roots, not an externally assigned weight. A proof of uniform cancellation or uniform absolute summability of these actual reciprocal secant increments would have direct consequences for MLC. A pointwise bound or finite product alone is insufficient.

Lean: secant_identity, parent_child_secant, parent_child_product_bounds, parent_child_secant_ne_zero, reciprocal_secant_charge.

## 3. An unconditional finite energy bank for the entire genealogy

For each level n put

    V_n={c : 12/5≤|P_n(c)|≤64/3}.

A parameter can visit V_n at most three times. Indeed |c|≤|P_n| once |P_n|≥12/5, and the next lower bound is a²−a whenever the current modulus is at least a>2. Starting at 12/5, the next three lower bounds can be weakened to 3,6,30>64/3. All later moduli increase. Thus levels in each residue class modulo three have disjoint V_n. For n≥2 the band is contained in |c|≤6: if |c|>6 then already |P_2|≥|c|²−|c|>30. Consequently

    Σ_(n≥2) area(V_n) ≤ 3·36π =108π.

There is no local-connectivity, area-zero or boundary-landing assumption here. The three disjoint residue-class finite measure bounds are formalized in stride_band_volume_bound.

The logarithmic inverse H_n(ζ)=ψ_n(exp(ζ/d)) is univalent on any strip segment of imaginary width <2πd in its domain Re ζ>−log8. Connect each parent to each of its children by the straight segment in ζ from Section 1. The real component of the segment ranges from log(|P_n(q)|/16) to 0, and its imaginary offset ranges within [−1/4,π+1/4]. Its length L is <5, since the real offset is at most log5<2 and π<4.

Take r=log(4/3), with 1/4≤r≤1/3. The union of r-disks centered on these two segments lies in a single rectangle within imaginary offsets [−1/4−r,π+1/4+r], of width <2π. Rectangles for distinct parent j are disjoint modulo 2πd (translate by 2πij); they can be chosen with the common real range [log(1/5)−r,r]. On this rectangle the genuine polynomial modulus satisfies

    12/5 = 16·(1/5)·(3/4) ≤ |P_n(H_n(ζ))| ≤ 16·(4/3)=64/3.

The lower bound exceeds 2, so the whole rectangle lies in the parent conformal domain. Its physical image lies in V_n. Distinct parents' images are disjoint at the same level by univalence and the period.

For a straight segment γ of length L, the disk mean inequality for |H'_n|² and Tonelli give

    ∫_γ |H'_n|² ds ≤ (2/(πr)) ∫_(rectangle) |H'_n|² dA.

Indeed a fixed point of the rectangle belongs to disks centered at a set of segment positions of length at most 2r. Cauchy–Schwarz along the segment bounds the squared endpoint displacement by L times this integral. The injective holomorphic change-of-variables theorem identifies the derivative integral with physical area. Since L≤5 and r≥1/4, each edge costs at most (40/π) times its parent's rectangle image area. Charging both children and summing,

    E_n = Σ_(k<2d) |b_(n+1,k)−b_(n,floor(k/2))|²
        ≤ (80/π) area(V_n).

For n≥2 the total is ≤8640. The first level has the sole parent 16 and children the two real roots of c²+c−16; their squared displacement sum is exactly 577 by Vieta. Hence the **entire actual algebraic genealogy has finite vertical energy**:

    Σ_(n≥1) E_n ≤ 9217.

This generous constant is not asserted sharp. Combining with Section 2 gives Σ_edges |S_(n+1)(p,q)|^(−2)≤9217/224². The physical disk-mean/Tonelli step is written mathematics; the actual three-visit bank is an explicit Lean theorem. Earlier NecklaceCollarAction includes a Jacobian bridge for arbitrary injective holomorphic coordinates, subject to its own CI status.

## 4. New finite concentration inequality: the entropy barrier

Fix any root at level N and any further depth m. Its 2^m descendants are numbered i=0,...,2^m−1. Number edges at relative depth k+1 by j=0,...,2^(k+1)−1. Let l_(k,j) be the nonnegative physical edge lengths and E=Σ_(k,j) l_(k,j)² the finite subtree energy. Let S be any nonempty set of selected descendant leaves, β=|S|/2^m, and suppose for each i in S the sum of edge lengths along its path is ≥ε>0 (in particular this holds if the endpoint, or any prefix endpoint, is displaced by ≥ε from the root).

Assign uniform mass to S. At relative depth k+1 the prefix fiber has index floor(i/2^(m−k−1)), and mass p_(k,j) is its selected cardinality divided by |S|. The masses sum to one at each depth. Each prefix fiber contains at most 2^(m−k−1) leaves. If β≥2^(−r) with r a nonnegative integer, then at depths k+1>r,

    p_(k,j)≤2^(r−k−1).

At the first r depths Σ_j p²≤1; at later depths Σ_j p²≤2^(r−k−1), by p²≤cap·p. Thus the total squared flow satisfies Σ_(k,j) p²≤r+1. The mean selected path length equals Σ_(k,j) p l by exact finite regrouping. Applying Cauchy–Schwarz gives

    ε² ≤ (Σ p l)² ≤ (Σ l²)(Σ p²) ≤ (r+1) E.

This is the **finite descendant entropy barrier**. It is valid for every finite depth and every selected set, with explicit leaf indexing and no assumption that radial limits exist. The Lean theorem finite_descendant_entropy_barrier includes the actual binary prefix fibers and their counting, rather than assuming the mass cap.

Choosing r=ceil(log₂(1/β)) yields the corollary, for E>0,

    β ≤ min(1, 4·2^(−ε²/E)).

For E=0 there is no positive-cost leaf. This exponential suppression applies equally to the fraction of descendants that have a large excursion at *any* intermediate stage. It is substantially stronger than a first- or second-moment bound. For a low-energy physical subtree of the actual genealogy it severely limits the fraction of phases that can carry a macroscopic excursion. It does not bound the very worst phase.

The constant scale in the exponent is intrinsic to general tree energy: concentrate all action on one branch for r steps, each of length ε/r, and give all other edges length zero. Then E=ε²/r, and the selected descendants sharing that r-step prefix occupy fraction 2^(−r) and all have path cost ε. A general tree inequality cannot improve the order of this entropy barrier without using additional quadratic-family structure.

## 5. Exact finite resistance and the exceptional-set consequence

For an arbitrary probability on selected leaves, the same argument gives ε²≤E Σp². Minimizing Σp² over all probabilities on S defines its finite binary-tree resistance R(S): unit current flows down the selected prefixes, each edge has unit resistance, and the energy is Σp². The minimum exists on the finite probability simplex. Its reciprocal is the dyadic capacity. Thus a positive displacement on every selected path implies R(S)≥ε²/E. This is an exact finite inequality for the physical algebraic tree, not a claim that this capacity is planar extremal width.

For infinite phases, any Borel probability ν of finite dyadic energy Σ_(k,j)ν(I_(k,j))² integrates the total vertical variation finitely, by finite Cauchy–Schwarz and monotone convergence. Therefore almost every phase for every such ν has a convergent algebraic branch with finite total variation. The set of phases with infinite variation has zero dyadic capacity in this energy sense. Every probability of finite logarithmic energy on the circle has finite dyadic energy: two distinct phases sharing k bits have circular distance ≤2π·2^(−k), so the number of shared prefixes is bounded by a constant plus log₂^+(1/dist). Integrate the pair indicator sum by Tonelli. Consequently the exceptional set has logarithmic capacity zero (in the ordinary energy sense). This conclusion is not a new general Beurling-type boundary theorem; the contribution is the explicit finite algebraic tree realization, energy bank, and finite resistance/concentration inequality.

A second exact consequence: for uniform phase in a depth-N cylinder, the L² norm of total future variation is ≤sqrt(E_tail(cylinder)). Indeed the L² norm at depth k+1 is sqrt(E_k/2^(k+1)); sum these norms and use Cauchy–Schwarz with Σ2^(−k−1)=1. Globally, averaging over all d_N cylinders gives E[V_N²]≤E_tail/d_N. Thus convergence is exponentially fast in mean-square scale, even without a known rate of decay of the global tail energy. This does not give a uniform modulus.

## 6. MLC reduced to uniform signed secant cancellation

The degree-d sample at radius 16 has the same vanishing input and output mesh as the radius-4 construction: disks of radius 1/(4d) at the unit circle map into 12≤|P_n|≤64/3, a pairwise disjoint family across n (next modulus ≥132>64/3). The written disk-mean/action proof of COLLAR_ACTION.md therefore applies with 16 in place of 4. In particular the maximum gap between adjacent sample points tends to zero.

The exact dyadic branch step functions F_n(t)=b_(n,floor(d_n t)), t∈[0,1), use the natural cyclic convention. Their uniform Cauchy property is equivalent to MLC. In the forward direction the phase lock with log16, followed by the continuous Carathéodory extension of the true inverse, gives uniform convergence. Conversely a uniform limit of these step functions is continuous on the circle: at any late fixed level the only jumps are adjacent sample gaps, which tend uniformly to zero, and a small angular separation crosses at most one such jump. The vanishing physical interpolation mesh transfers uniform convergence to the full continuous finite inverse curves. The maximum-principle and Carathéodory argument in NOTE.md finishes.

Equivalently, MLC holds exactly when the signed reciprocal-secant sums over all parent–child paths have uniformly vanishing tails:

    lim_(N→∞) sup_(m≥N, all branches N→m)
      |Σ_(n=N)^(m−1) (240+b_n)/S_(n+1)(b_n,b_(n+1))| = 0.

Each term is a genuine complex algebraic quantity. Absolute summability along all branches uniformly would suffice but is not asserted necessary. The entropy barrier excludes a positive fraction of bad paths in a low-energy subtree; the missing theorem must rule out persistent **ultra-sparse** bad paths or establish their signed cancellation. Small capacity sets can be dense, and finite energy alone is compatible with a single exceptional path. We do not silently infer uniformity from a.e. or capacity-a.e. convergence.

This identifies a concrete place to attack the actual quadratic recurrence: S_(m+1)=(P_m(p)+P_m(q))S_m+1, with the successive parameters pinned to algebraically coherent parent and child. No such cancellation estimate is proved here.

## 7. Reproduction and scope

The Lean file implements the actual algebraic secants, phase bound, 3-visit band, explicit binary prefix counts, finite flow energy and entropy barrier. Use lake build NecklaceGenealogy from formalization/weighted and the existing kernel audit. The new source needs its own successful CI; no kernel claim is made merely from writing the source. The conformal existence, analytic disk-mean comparison, infinite capacity interpretation and final MLC equivalence are written classical-analysis arguments. No changes to ledger status, existing gates or workflows. No mathematical priority or human-review claim.

A numerical continuation experiment (not a certified root isolation) tracked the positive real root around each full polynomial target circle, independently at two subdivision resolutions, through n=10. It found 512 roots at n=10, a level-to-level squared edge sum about 0.202997 and cumulative sum about 640.356306. The two resolutions agreed to 1e-8 at the sampled roots; the largest polynomial residual at level ten was below 1e-6. The exact secant recurrence was independently evaluated numerically, with residual below 1e-6. These are exploratory checks only, not evidence of any uniform tail or proof of the canonical ordering. The analytical bound above is independent of this experiment.
