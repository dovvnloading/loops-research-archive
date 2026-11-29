---
ledger: KKL_STATIONARY_SELECTED_SEPARATOR_REALIZATION
result: partial
ai: OpenAI ChatGPT GPT-6.2
human_review: none
---

<a id="stationary-ray-pair-20261129"></a>

# Common-landing critical ray pair and selected singleton separators

## Claim

**Draft, pending kernel verification and proof-used marking identification.** For a native canonical chain whose straightened quadratic polynomial has strictly preperiodic critical orbit, there is a common-landing pair of ambient rational dynamical rays at the critical point. Their union with that point cuts the whole plane between the two opposite roots of a noncritical quadratic fiber and meets the filled Julia set at the critical point alone. Consequently the selected critical point, and its selected inverse predecessors, suffice for the set-level separator at every depth. This is stronger on this parameter subclass than the old deletion of the entire little filled set. No assertion yet identifies the ray collar with a proof-used retained Wave collar.

## Evidence

### 1. Source of a common-landing pair

Work in the actual straightening of the same-filled-set native quadratic-like germ. Let f(z)=z^2+c, K=K(f), a=alpha^0 and Q=Q_0. The closed prerequisite gives 0 in Q in K, f(a)=a and the distinct other preimage alpha^1=-a. The latter identity is just the quadratic fiber equation; a cannot be zero since the dividing fixed point avoids the critical limb.

Assume the critical orbit is strictly preperiodic. This is a case on the actual parameter, not a supplied separator or an assumption of local connectivity. Schleicher's imported theorem guarantees a strictly preperiodic rational parameter-ray angle t whose dynamical ray lands at c. The normalized exterior Böttcher conjugacy B from MILNOR_BOTTCHER_CONNECTED_POLYNOMIAL is defined off K and satisfies B(f(z))=B(z)^2. Choose u=exp(pi i t), so u^2=exp(2 pi i t). Let gamma(r)=B^{-1}((1+r)u^2) for r>0 and gamma(0)=c. The landing theorem gives continuity on the closed half-line, the ray lies off K at positive parameters, and the normalization of B gives escape at infinity. Thus the closed ray R=gamma([0,infinity)) is connected, closed and unbounded, with R intersect K={c}. Its closedness is proved in Lean by truncating to a compact parameter interval around any finite closure point.

The full inverse cut is

    C = f^{-1}(R) = {0} union Ray(t/2) union Ray((t+1)/2).

Indeed on the exterior, squaring maps both opposite radial half-lines to the prescribed radial half-line; complete invariance of K handles the remaining points, and f^{-1}(c)={0}. This equality is proved in Lean for the actual quadraticFilled set and the Böttcher conjugacy equation (radial_square_pair, critical_value_ray_inverse). The rays are disjoint in their interiors (opposite_rays_disjoint). They both land at zero: for r>0 their points z_+(r),z_-(r) have f(z_±(r))=gamma((1+r)^2-1), hence

    |z_±(r)|^2 = |gamma((1+r)^2-1)-c| -> 0.

Their directions are opposite in the actual exterior coordinate; the Böttcher conjugacy also gives B(-z)=-B(z) there, since the two squares are equal and B is injective.

### 2. Plane separation and actual full-carrier contact

C is closed as the full continuous inverse of R. Any connected set avoiding C has f-image avoiding the closed connected unbounded cut R containing c. The merged #191 theorem quadratic_injOn_avoiding_unbounded_cut implies that f is injective on that connected set. Thus no connected set in the plane complement of C contains a and -a. This proves separation in the entire plane, not a path-in-one-sheet statement.

Complete invariance gives exactly C intersect K={0} (critical_ray_pair_singleton_contact). Therefore any connected subset of K containing a and -a must contain 0; no carrier route can bypass it, even a non-path-connected witness. This proves a singleton deletion theorem, whereas the earlier set-level proof deleted Q and used two rays landing at distinct opposite points of Q (stationary_nonlc_predecessor_lift_20261126/NOTE.md §6). The new common-point cut uses the converse in SCHLEICHER_RATIONAL_PARAMETER_RAY_LANDING, not the forward-only MILNOR_RATIONAL_DYNAMICAL_RAY_LANDING row. It does not purport to prove existence of a rational ray at an arbitrary repelling periodic point.

### 3. All selected depths, still at set level

Write Omega_0 for the critical limb, Omega_n=phi_0^n(Omega_0), and C_n=closure(Omega_n). The proved terminal sheet theorem gives C_n=Omega_n union {alpha^n}. The actual F^n maps C_n homeomorphically to C_0: use the inverse branch on the open sheet, the singleton frontier, and compactness to extend to the endpoints.

The continuum C_1 contains -a and is disjoint from zero, since F(0)=c lies in limb 1, whereas F(Omega_1) is limb 0, and the frontier -a is noncritical. The whole C_1 is therefore disjoint from the component of a in K minus {0}. In particular L_0^1 is on the opposite side. Set p_n=phi_0^n(0) in Q_n. For any y in L_0^(n+1), the canonical chain places y in Omega_n and F^n(y) in C_1. The terminal sheet retraction sends a connected bypass in K minus {p_n} to one inside C_n, still avoiding p_n; injectivity of F^n on C_n then sends it to a forbidden connected bypass in K minus {0}. Thus the separator at every n is already the singleton p_n. The indexed theorem misiurewicz_selected_separator_all_indices combines this transport with the strict preperiodic case and its imported landing implication. The Lean theorem canonical_critical_predecessor_singleton uses the actual iterate on the actual filled-set subtype, its terminal sheet frontier and injectivity, and the actual image side. The prior canonical chain lemmas supply these data, not a new marking assumption. Deleting the larger Q_n cannot create a bypass. No reliance on local connectivity, compactness of a bypass, a finite-patch cover, or a critical relative neighborhood.

### 4. Collar and marking: exact boundary of the construction

The actual Böttcher coordinate defines exterior annular neighborhoods {1<|B(z)|<1+epsilon}, with the opposite radial rays as distinct cuts. This gives an ambient exterior collar of K and genuine ray accesses, not yet the required collar of the selected physical carrier. The theorem critical_pair_germs_in_neighborhood constructs both opposite ray curves from the inverse exterior coordinate, proves their common endpoint and confines initial disjoint ray germs to any specified open neighborhood of the critical point. This is an actual access-germ construction, not an identification with a retained Wave marking. The actual little Julia set Q is full and symmetric; its own normalized exterior coordinate is odd, so if the ambient rays have relative prime-end limits there, those limits are opposite. Neither the ambient exterior collar nor this observation identifies the native root/deep marked access records on the iterated pseudo-quadratic-like carrier or proves retained marking survival. This is the remaining proof-used part; do not report it as supplied by the ray pair.

### 5. Lean validation

Source: [StationaryCriticalRayPair.lean](../../formalization/weighted/StationaryCriticalRayPair.lean), fourteen named theorems registered in Lake, the physical bridge index and source inventory using the prescribed lean-add edits. The initial registered head 0ab49fc6707612dd8fa81aedc28574c97c8155c5 passed draft contribution intake (job 141262657348, RESULT: PASS for a draft). The twelve-theorem checkpoint 508e76a13c62d003b4135d304b37702918726362 passed source coverage and the mathlib-backed Lake build in run 46237464345 (job 141266564974); the superseding commit canceled its transitive axiom audit. The fourteen-theorem extension requires its own successful build and audit. The mathematical interpretation of the imported exterior conjugacy and landing theorem is explicit in the hypotheses of the Lean statements; they are not newly introduced axioms. No local Lean or network checkout is available.

## Dependencies

PQL_SAME_FILLED_CONTINUUM_QUADRATIC_LIKE_RESTRICTION; DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING; KKL_NATIVE_TERMINAL_HUBBARD_TREE; KKL_PRIMITIVE_ROTATION_LIMB_CYCLE_DATA; KKL_STATIONARY_CRITICAL_LIMB_INVERSE_BRANCH; KKL_STATIONARY_TERMINAL_CRITICAL_LIMB_INVERSE_SHEETS; KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN; KKL_STATIONARY_SELECTED_ALPHA_PREDECESSOR_CHAIN; KKL_STATIONARY_SELECTED_ENDPOINT_CYCLE_AVOIDANCE; SCHLEICHER_RATIONAL_PARAMETER_RAY_LANDING (Schleicher, Astérisque 261 (2000), Theorem 1.1, p. 407); MILNOR_BOTTCHER_CONNECTED_POLYNOMIAL (Milnor, Dynamics in One Complex Variable, 3rd ed., Theorem 9.5); #191 and #209.

## Boundary

The strictly preperiodic parameter class supplies a common-point cut at the actual critical point; the complement class need not have an accessible critical point. The source-level chain link in §3 is written and the corresponding conditional indexed transport and local access construction are in Lean, but the native analytic collar/marked-access and retained occurrence clause is not discharged. The archived period-27 real primitive example is in this parameter class; it is not a certified high-type q>b example. No assertion of a nonempty high-type subclass is made without further verification. No full indexed ledger clause including its analytic realization, no strict decomposition of the entire ledger row, and no ledger status change is claimed. Keep the draft open under the user's explicit instruction.

## Attribution

Kahn–Kapiamba–Lyubich; Douady–Hubbard, Schleicher, Milnor; merged #191, #197, #209; closed #271, #319; classical imports #313. No priority or independent human review claimed.
