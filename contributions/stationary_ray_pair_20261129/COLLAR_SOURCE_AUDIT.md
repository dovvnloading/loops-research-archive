# Collar/access construction and source-use audit

Source: Kahn–Kapiamba–Lyubich, arXiv:2606.27272v1, Lemma 6.31. Line references below give the HTML lines and the locked TeX references used in the repository's stationary reduction. The paper does not itself specify an auxiliary ray collar. We construct one, not identify it with an externally supplied collar.

## Geometric construction

Choose a Jordan neighborhood W of the first image K1 of the actual critical small continuum Q0, with closure in the appropriate ambient domain. It contains the critical value. By FINITE_LOCAL_SATURATION and QL_RETURN_FACTORIZATION one can shrink it so that the full quadratic inverse V0 is a Jordan neighborhood of Q0 with f^{-1}(K1) intersect V0=Q0. Since f is degree two and the chosen restriction contains the critical point, it exhausts this inverse. On the finite selected univalent prefix, take Vn=phi_0^n(V0), shrinking W simultaneously if necessary. These are actual planar neighborhoods; the finite Kahn graph germ puts them in the actual fiber-product surfaces. The one degree-two covering of annuli is V0 minus Q0 -> W minus K1, and the other collars are its actual conformal pulls. This uses the closed facts also explained in kkl_stationary_tsnc_source_reduction.md, Lemmas 4.1 and 5.1.

The actual critical-value ray gamma starts at c and eventually leaves W. Its least exit r is constructed from the compact set of exit parameters on [0,T], not assumed. The two inverse rays delta and -delta land at 0, are simple and continuous, lie outside the entire filled Julia set after the initial endpoint, and end at different outer-boundary points of V0 at the same target parameter r. Their positive traces in the open collars are disjoint. The Lean definitions and lemmas critical_inverse_ray_simple, landed_ray_first_exit and quadratic_collar_cut_pair give the actual cuts, including first-exit confinement, not merely small initial ray germs. Their central images are EXACTLY equal. Thus this is an explicit deck-pair collar, not a proof of the noncollision row.

The closed terminal-sheet property gives an exact attachment-set computation on any connected physical full-pullback carrier Tn meeting both sides: closure(Tn intersect Omega_n) intersect closure(Tn minus Omega_n)={alpha^n}. See terminal_carrier_attachment_eq_singleton. In the locally connected case, KKL_STATIONARY_LC_TERMINAL_SHEET_MCI identifies Tn intersect Omega_n with the actual L_n, so this proves the relative gate rather than just identifying a candidate boundary point. It is a gate assertion, not a statement that alpha^n belongs to an arbitrary chosen marking interval.

## Source-use ledger

| Source (HTML / locked TeX) | Property used | Status |
| --- | --- | --- |
| §2.1 and §2.3, HTML 293–321 / 451–457 | Actual induced map near K, graph of iterates, correct full preimages | Closed prerequisite PQL_ITERATE_FILLED_GRAPH_NATURALITY and local collar construction above. |
| §2.4–2.5, HTML 326–339 / 497–543 | Physical limb and Hubbard carrier, sides from finite native vertices and edges | Closed native and terminal-sheet prerequisites; exact gate lemma above. |
| §4.8, HTML 635–662 / 757–761, 838–866 | Native side intervals, limb multi-intervals | Must use the existing native marking, not a replacement marking by arbitrary ray angles. |
| §6.1, HTML 1186–1204 / 1241–1274 | Actual immersion and covering pullback marking, refinement and end-interval side incidence | native_open_port_select constructs an open subset of a native atom if an open physical port on the selected vertex is established. native_marked_deck_flags gives distinct covering-pulled atom labels for two lifts of one interior target mark. Neither theorem assumes a newly chosen marking; their input is the actual boundary map and its covering marking. |
| Lemma 6.31, HTML 1407–1410 / 1597–1602 | Canonical predecessor chain and full physical separation, including competing routes | Proved in the strict-preperiodic case by misiurewicz_selected_separator_all_indices; singleton gate in the LC full carrier as above. |
| Appendix A.1, HTML 1551–1567 / 1839–1875 | Proper paths must end in open native intervals and not be subordinate to a multi-interval of length at most two | A geometric ray cut alone gives neither membership of the critical landing access in a native open atom nor the required two-ended nonshort Wave portion. |
| Appendix A.3.1, HTML 1697–1704 / 2065–2078 | Covering pullback of ideal boundary; actual marked path image | Two central lifts are distinct, and their exact images agree; source boundary tags remain distinct on genuine lifted atoms. |
| Appendix A.3.2, HTML 1706–1730 / 2081–2108 | Actual restriction components and discard filter | Open for the particular Wave portions, not implied by the constructed cuts. |
| Appendix A.3.4 and Lemma 6.31, HTML 1743–1750, 1411–1412 / 2128–2167, 1603–1605 | Two retained Wave pushforwards must not coincide | Opposite cuts themselves collide under the quadratic map; the Wave endpoint/occurrence noncollision theorem is a separate open ledger row. |

## Remaining distinction

A chosen pair of physical collar cuts is not automatically a pair of root/deep native marked accesses: the actual tree can attach more components at a landing point; a ray may end at a marking endpoint, and the two rays need not select a side of the specified parent connector. To complete the marked-access construction one must obtain the two open physical ports on the actual selected parent routes, and transport the chosen marks through the actual conformal prefix. Density of native marking proves selection only after those physical ports are constructed. Downstream occurrence retention and noncollision must in addition be proved for the given Wave leaves, not for substitute cuts. No promotion or complete case-decomposition is claimed merely from this geometric construction.

The period-four tuned Chebyshev candidate in HIGH_TYPE.md is an explicit route to the nonempty strictly preperiodic case. The exact arithmetic and prime-return obstruction have Lean certificates, with the source-facing geometric existence of the tuning recorded separately.
