<a id="marked-component-identification"></a>

# Which component does the return mark?

**Partial result · stationary primitive return · 16 December 2026 · awaiting independent review**

The question in [#345](https://github.com/dovvnloading/loops-research-archive/blob/b38fca6987eaa7cc6923b609d97dd752017304a3/contributions/pin_native_kkl_mci_20261130/NOTE.md) is what happens when the selected physical predecessor meets the Hubbard carrier. [#329, §§3a–4](https://github.com/dovvnloading/loops-research-archive/blob/04af8bef25050cf27e76413be2dad224403ea51b/contributions/kkl_stationary_nonlc_geometric_lift_20261129/NOTE.md) instead tries to identify the full lift through a period-four portrait. There are two distinct ways to connect them.

* **Incidence.** A single terminal cut suffices. Even independently chosen connected marks work provided they follow the critical orbit, miss the root and bound the projection of the carrier by their hull. This gives disjointness for every depth from the bound onward.
* **Identification.** In the actual Kiwi dendrite the projected little Julia cycle is the **largest** compact connected phase family following the critical mark and avoiding it off phase zero. For a proposal mapping onto itself under the return, equality is equivalent to central reflection symmetry. In particular, being a connected component of the inverse of its own return image in the invariant, onto case suffices. The argument works for arbitrary primitive period. No tuning portrait or sheet count on the proposed family enters.

Neither statement assigns a definition to an unnamed lift. Section 5 separates exactly which conclusions apply to which objects. The ten formal deductions are in [MarkedComponent.lean](../../../MarkedComponent.lean). Analytic and continuum arguments below are written mathematics.

## 1. Objects and inputs

Work on the connected filled set $X$ of a periodically repelling quadratic $f(z)=z^2+c$ with a primitive proper quadratic-like return of period $P>1$. Write $K_i=f^i K_0$ for the pairwise disjoint little filled sets, $0\in K_0$. Indices extend cyclically. Use the physical normalization of the [selected-predecessor note, §§2–4](../../mlc_unified/kkl_stationary_n2_selected_predecessor_endpoint.md). Write $D$ for the **whole critical limb**, $q$ for the number of limbs at the dividing fixed point $\alpha$, and $1\le b<q$ for the occupancy bound. The critical value lies in limb $p$ and nonzero limbs advance by $p$ modulo $q$, with $p$ coprime to $q$. Hence $0,f0,\ldots,f^{q-1}0$ visit different limbs. Every $K_i$ misses $\alpha$ by disjointness and forward cycling, so it lies in one limb. Consequently $P\ge q$.

Use the critical-limb inverse $\phi:D\to D$ of the note. Put $\Omega_n=\phi^n(D)$ and $Q_n=\phi^n(K_0)$. Write $r_n=\alpha^n$ for the selected preimage of $\alpha$, **not an iterate of the fixed point**. Theorem 4.3, (4.7a) there gives a component $\Omega_n$ of $X\setminus\{r_n\}$ with just this boundary point. No physical local connectivity is used. A selected predecessor $L^n$ starts at $T\cap D$ and takes the inverse component through $Q_n$. In particular $L^n\subseteq\Omega_n$. For the pointwise union in #345 this last inclusion still holds even if a selector fails to belong to the inverse set. Inductively that inverse misses $\alpha$ since its target lies in $D$. Every nonempty selected component lies in $D$ by connectedness and then in $\phi(\Omega_{n-1})$ by uniqueness there. An empty selection contributes nothing.

For the precise quotient use $p:X\to Y$ (from here $p$ denotes projection), $G p=p f$, $d=p(0)$, $A_i=p(K_i)$ and $R=G^P$. Two earlier proofs supply the heavy inputs.

* [November 26 predecessor audit, §§2–5](../stationary_nonlc_predecessor_lift_20261126/NOTE.md) gives hereditary unicoherence, the dendrite, disjoint phases $A_i$, connected fibers, singleton finite-orbit fibers, component transport at $r_n$, and $p(S)=\operatorname{Hull}(\bigcup A_i)$ for the least compact physical hull $S$.
* [November 26 saturation audit, Theorem 3](../stationary_fiber_saturation_20261126/NOTE.md) gives $p^{-1}(A_i)=K_i$ and transport of complete fibers. Its sheet-exhaustion argument is an input to the maximality proof, unnecessary for the terminal cut.

These are prior written results with their own dependencies. The weaker cut argument can also be read directly with any quotient having the stated one-cut properties.

## 2. Terminal exclusion without equality of marks

**Proposition 1.** Let $a_i=f^i(0)$ for all $i\ge0$. Suppose $p^{-1}(W)=\Omega_b$ for a component $W$ of the dendrite punctured at $u=p(r_b)$. Suppose connected marks $B_i$ contain $p(a_i)$ and miss $u$. Let $T$ be any set satisfying

$$
p(T)\subseteq \operatorname{Hull}\Big(\bigcup_i B_i\Big).
$$

Then $T\cap\Omega_b=\varnothing$, so $T\cap L^n=\varnothing$ for all $n\ge b$. Here hull means the least closed connected set. There is no requirement that the marks fill the physical images or that $T$ contain every fiber.

**Proof.** If $a_i\in\Omega_b$, its first $b+1$ positions, including position zero, lie in $D$. The connected sets $K_i,\ldots,K_{i+b}$ therefore all lie in $D$. These are distinct since $b<P$, contradicting the bound. This also works starting from any point of $K_i$. By the cut identity all the projected anchors miss $W$.

A connected $B_i$ meeting $W$ and its complement would contain $u$. Hence each avoids $W$. The complement of $W$ is compact and connected. Indeed $W$ is open by local connectivity of the dendrite, and every other component together with the root is connected. Thus the complement contains the hull. Pull back and use $\Omega_{n+1}\subseteq\Omega_n$. This proves disjointness before invoking the implication called $\mathrm{MCI}_b$. ∎

**Why the hypotheses are useful.** For the Kiwi map the component identity follows from monotonicity and the singleton fiber of this one finite-orbit root, as in §4 of the predecessor audit. If $d\in B_0$, $G B_i\subseteq B_{i+1}$, and adjacent marks are disjoint, the anchors and root avoidance both follow. In fact $G^b u$ is fixed. If $u\in B_i$, that fixed point belongs to two adjacent phases. The argument also works for the closed connected hull of the projected orbit itself. For a *forward-invariant* hull, use the invariant competitor constructed below. The punctured complement itself need not be invariant.

**A weaker projection test.** Even the dendrite and the global comparison of quotients can be dropped from this step. Let $v:X\to Z$ be any continuous surjection to a Hausdorff space. Assume no fiber meets both $\Omega_b$ and its complement. Write $W=v(\Omega_b)$ and $u=v(r_b)$. Then $v^{-1}(W)=\Omega_b$ and $Z\setminus W=v(X\setminus\Omega_b)$ is compact. It is also connected. The map fixing $X\setminus\Omega_b$ and collapsing $\overline{\Omega_b}$ to $r_b$ is continuous by pasting on two closed sets with intersection $\{r_b\}$. It retracts $X$ onto the complement. Finally $\overline W\subseteq v(\overline{\Omega_b})=W\cup\{u\}$ by compactness. So $W$ is relatively open and closed off $u$, and the proof applies unchanged. If a least continuum hull is unavailable in $Z$, the intersection of all continua containing the marks still suffices as a projection bound. This is the formulation formalized in `prune`.

Here is a way to certify **no crossing** without comparing two models. Suppose each fiber of $v$ consists of points inseparable in $X$ by finite-orbit points, with a separator required to differ from both endpoints. For $x\in\Omega_b$ and $y$ outside its closure, $r_b$ itself separates them. The exceptional endpoint $y=r_b$ needs a different argument. The Kiwi fiber of $r_b$ is a singleton. Kiwi Corollary 2.18 gives a separating ray pair for $x$ and $r_b$ landing at another finite-orbit point $w$, as in the predecessor audit §3. Since the open rays miss $X$, removing $w$ alone separates the two in $X$. Hence this pair too cannot be in one $v$-fiber. The endpoint argument is why testing separation only by $r_b$ would leave a gap.

This applies to the inseparability convention of [Dudko–Lyubich §2.2](https://arxiv.org/abs/2309.02107v3) on the straightened polynomial. For its smallest closed connected forward-invariant postcritical hull, observe directly that $S\subseteq X\setminus\Omega_b$ by the same retraction and leastness, since all $K_i$ avoid the side. Thus $v(S)$ is a closed connected **forward-invariant** competitor under semiconjugacy, contains the entire projected postcritical set and misses $W$. Any lift projecting into that minimal hull misses $\Omega_b$. This conclusion needs neither equality of the two hull conventions nor connected fibers of $v$. Applying it to a different named projection still requires the stated fiber and projection tests.

The root restriction matters. In $Y=[-1,1]$ puncture at zero and take $W=(0,1]$. A connected mark $[-1,1/2]$ anchored at $-1$ reaches the forbidden side. Alternatively the mark $\{-1\}$ is safe but a carrier projecting onto the whole interval violates the projection bound. These are counterexamples to dropping hypotheses of the cut argument, not dynamical examples.

## 3. The largest marked family for arbitrary period

**Proposition 2.** In the Kiwi model of §1 let $B_i$ be a $P$-periodic family of compact connected subsets of $Y$ with

$$
d\in B_0,\qquad G(B_i)\subseteq B_{i+1},\qquad d\notin B_i\quad(0<i<P).
$$

Then $B_i\subseteq A_i$ for every $i$. In particular $A$ is the unique greatest family for componentwise inclusion. This formulation allows equality in the forward inclusion but does not demand it.

**Proof.** We adapt the component argument of #329 §3a, retaining just one direction of its backward comparison. The asymmetry matters. Only the physical family must initially exhaust the central sheets.

**The two sheets.** Reflection $z\mapsto-z$ induces an involution $s$ of $Y$. For example the rational-ray separation relation in the predecessor audit is invariant under reflection, which rotates angles by half a turn and preserves finite forward orbit after the first step. Thus $Gs=G$. Every fiber of $G$ through $y$ is $\{y,s y\}$ with repetitions allowed. Indeed lift a representative of $Gy$ through the complete physical fibers of any two model preimages, using whole-fiber transport. Its two physical inverse values are opposite. The only fixed point of $s$ is $d$, since an invariant connected compact fiber is full (as a subcontinuum of $X$), and a symmetric full continuum contains zero. For the last assertion if zero is omitted, take a continuous argument on the continuum, using a simple slit from zero to infinity in its connected open complement. The difference of arguments at $-z$ and $z$ is a continuous odd multiple of $\pi$, constant by connectedness, yet changes sign under reflection. This is impossible. A connected set avoiding $d$ therefore has injective $G$. Otherwise it contains the arc joining a distinct reflected pair, and $s$ reverses that arc and fixes a point of it.

We have $G^{-1}(A_1)=A_0$. In physical coordinates $f^{-1}(K_1)=K_0$ since $f^P$ on the little domain has degree two, with the only critical encounter at the first step. More explicitly, for a regular $w\in K_0$ the two preimages under the little return in $K_0$ have identical first images because $f$ is injective on $K_1,\ldots,K_{P-1}$. Injectivity follows by the same symmetric-continuum argument applied to $K_i\cup(-K_i)$ if $K_i$ meets its reflection. This union would be full and symmetric in $X$ and would contain zero. Vary $w$ and include its critical value by continuity or multiplicity. Apply saturation of $K_1$ and semiconjugacy.

**One-way backward comparison.** Each $A_i\cup B_i$ contains the common anchor in both pieces, so it is connected. For $0<i<P$ it avoids $d$. If $x\in B_0$ and $Rx\in A_0$, work backwards from phase $P$ to phase 1. At each step an inverse in $A_i$ exists by surjectivity and equals $G^i x$ by injectivity on the union. The central inverse identity gives $x\in A_0$. Therefore $R$ sends $B_0\setminus A_0$ into itself.

**No escaping branches.** Choose an open neighborhood $N$ of $K_0$ inside the domain of the little return. In $Y$ the open set $U=Y\setminus p(X\setminus N)$ contains $A_0$ by saturation. Any $R$-orbit staying in $U$ lifts to an orbit staying in $N$, hence starts in $A_0$ by the filled-set definition.

Work in $E=A_0\cup B_0$, a compact subdendrite because of the common anchor. This union removes any need to know $A_0\subseteq B_0$ beforehand. Components of $E\setminus A_0$ are relatively open. Each closes up by adding one root in $A_0$. Indeed the first point of $A_0$ on an arc from a component to $A_0$ is independent of the arc and starting point, since two contacts would give an arc through the component between points of the arc-convex $A_0$. Every other boundary point would either give another contact or lie in an open component. The same arc argument shows that paths from the root to two points of one component share a nondegenerate initial arc.

The backward comparison gives a map of these components into components. Only finitely many meet $E\setminus U$ by compactness and the open cover by components. A nonrepeating itinerary would eventually stay in $U$, impossible by the preceding paragraph. A repeated component gives $C$ and $H=R^m$, $m>0$, with $H(C)\subseteq C$. Its root $z$ is fixed by $H$ by continuity and invariance of $A_0$.

Every periodic model fiber is a singleton. Whole-fiber transport makes it periodic and nonsingleton fibers wander by Kiwi. Thus $d$ is nonperiodic, fixed points of $H$ are finite in number, and an $H$-orbit converging to a fixed point must eventually be stationary. For the last assertion all cluster points of a lifted orbit lie in the unique fiber over its limit. The lift converges to a repelling fixed point of $f^{Pm}$. In a small disk distance from that point expands by a factor strictly larger than one, so convergence requires eventual equality.

All intermediate $G$-images of $C\cup\{z\}$ avoid $d$. For $C$ this follows at return times by the difference property and in between by the noncentral condition. For $z$ use periodicity. Thus $H$ is injective on the closure and preserves the rooted order by mapping each arc $[z,x]$ onto $[z,Hx]$. For $x\in C$, these arcs share an initial interval. By continuity at $z$ a short initial subinterval of the first maps into this overlap. Choose a nonfixed $y$ there, possible by finiteness. Then $y$ and $Hy$ are strictly comparable. Its entire orbit is strictly monotone and converges. Indeed rooted order is closed (a cut strictly between a point off an arc and its attachment separates nearby points as well), so any two cluster points, approached in alternating order, are mutually comparable in both directions. Compactness gives convergence. This contradicts eventual stationarity.

Thus $B_0\subseteq A_0$. For $x\in B_i$ with $i>0$, iterate to $B_0$ and repeat the injective backward steps down to $i$. This proves the assertion even for nonsurjective proposals. The family $A$ itself meets all three requirements. ∎

## 4. Testing equality with just the central mark

**Proposition 3.** Under Proposition 2, suppose in addition that $R(B_0)=B_0$. Then the following are equivalent.

1. $B_i=A_i$ at every phase.
2. $s(B_0)=B_0$.
3. $B_0$ is the connected component through $d$ of $R^{-1}(B_0)$.

**Proof.** For (1) to (3), $R^{-1}(A_0)$ has $A_0$ relatively open in it. Indeed on the physical little domain a point mapping into $K_0$ already belongs to $K_0$ by the nonescaping definition. Saturation and the neighborhood $U$ of §3 descend this assertion. Closedness and connectedness finish the component claim.

For (3) to (2), $R s=R$, so $s(B_0)$ is a connected subset of $R^{-1}(B_0)$ meeting $B_0$ at $d$. Maximality gives inclusion, and applying the involution gives equality. Even **relative openness** of $B_0$ in $R^{-1}(B_0)$ suffices here by compactness.

For (2) to (1), use $C_i=G^i(B_0)\subseteq B_i$ for $0\le i\le P$. Now $C_P=C_0$, so the consecutive images are onto right up to the last step. By reflection $G^{-1}(C_1)=C_0$. Run the backward comparison of §3 with the roles reversed, using $C$ as target. For $x\in A_0$, $Rx\in B_0$ implies $x\in B_0$. Induction puts the entire backward tree of $d$ in $A_0$ inside $B_0$.

This tree is dense in $A_0$. Straighten the proper little return on $K_0$. The resulting filled set has empty interior since $K_0\subseteq X$ does, and the critical point is nonexceptional because it is nonperiodic. The standard backward-orbit theorem (Montel) gives density in this Julia set. Conjugate back and project by $p$. As $B_0$ is closed this proves $A_0\subseteq B_0$. Apply Proposition 2 and then $A_i=G^i A_0\subseteq B_i$. ∎

The onto hypothesis in this step is substantive. With only forward inclusion, an inverse for $Rx$ in the last proposed phase need not be available. For a nonsurjective proposal, test **both** return surjectivity and symmetry. Together they are necessary and sufficient for equality by this result.

## 5. Consequences for the two proposals

| Object or assertion | What follows | What would still need a source identification |
| --- | --- | --- |
| #345 non-LC candidate on the straightened polynomial | Exactly $T^*=p^{-1}(p(S))$. Proposition 1 applies with $B_i=A_i$. | Equality with the specific $T$ intended by KKL. |
| Independent connected primitive phase marks | Proposition 1 already gives terminal exclusion for any carrier projecting into their hull in the cut-compatible model. | Verify the cut, anchors, root avoidance and projection bound for the named objects. |
| Independent filled return in the Kiwi model | If onto and isolated as in §4, the marks equal $A_i$ for all $P$. | Verify that the proposed object satisfies this filled-return convention. |
| Full inverse of the model hull with those marks | Exactly the candidate. Selected components then agree at **all** depths. | Verify that all fibers of the hull are taken, including edge interiors. |

**#345.** On the polynomial plane, cuts in its [actual definition](https://github.com/dovvnloading/loops-research-archive/blob/b38fca6987eaa7cc6923b609d97dd752017304a3/formalization/weighted/Pin_KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE.lean) cannot split one fiber. The two open rays miss $X$, and their common finite-orbit landing point has singleton fiber. Conversely two distinct fibers are separated by a rational pair by Kiwi Corollary 2.18 as applied in the predecessor audit §3, since bounded Fatou components are absent. A Böttcher chart supplies the existential chart and the two angles can be ordered. Thus failure of separation is exactly equality under $p$. Saturating $S$ gives $T^*$ as claimed. For an unstraightened presentation one must transport the two landing accesses and complementary sides, not their angle numbers. See #345’s response on prime ends. This note makes no new verification of all of its Lean predicates for abstract pseudo-quadratic-like data.

**#329.** A filled return specified by a neighborhood in which the nonescaping set is precisely $B_0$ gives relative openness in $R^{-1}(B_0)$ directly. If its return maps onto $B_0$, Proposition 3 identifies it. In particular the period-four sheet hypothesis of #329 §3a, Step 2 is sufficient when supplied, and can be replaced by this component test. There is no use here of its portrait-specific survivor or its proposed infinite tuning example. If the independently specified lift is the union of full inverse arcs joining all points in all the marks, the union of those arcs is their hull by arc convexity and compactness of the finite family (include constant arcs). Inverse image commutes with that union. The selected chains then agree inductively. At depth zero intersect with the saturated critical limb. At the next depth semiconjugacy pulls back the whole inverse set, and components correspond because the preimage of a connected subset of a dendrite is connected under this monotone map (union of inverse arcs from a common point). Select the component through the projected $Q_n$. This proves the all-depth statement for that convention, including the horizon $b+2$.

**The text still to pin down.** [KKL §2.5](https://arxiv.org/html/2606.27272v1#S2.SS5), locked TeX lines 514–518 and 542–543, describes the LC minimum, a rational-lamination projection, the analogous model tree and lifting. Its proof at lines 1597–1598 uses the terminal inference. [Dudko–Lyubich §2.2, v3](https://arxiv.org/abs/2309.02107v3), locked TeX lines 958–977, specifies a postcritical invariant hull and full preimages for geodesic continua. A postcritical hull and a hull of little filled sets need not be identified to apply §2. Neither passage by itself supplies the entire combination of an independent onto isolated return and a full lift of its marked hull. See the [referee on #345](https://github.com/dovvnloading/loops-research-archive/pull/345#issuecomment-7300543671). The next source check for incidence is simply whether the named projection respects the terminal cut and the named carrier projects into the indicated hull. For exact identification, check the return and lift conventions separately.

## 6. Reproduction and boundary

Run from the repository root with Lean 4.32 and Python 3.11 or later.

```sh
lean MarkedComponent.lean
python research/independent_audits/marked_component_identification_20261216/verify_marked.py
```

The Lean theorem `terminal_exclusion` combines cyclic injectivity across wraparound, anchor propagation, eventual root fixation and the geometric cut hypotheses to give disjointness. The file checks the capacity implication, root avoidance, pruning, one-step and arbitrary-length backward comparison, the reflection implication, central inverse and backward induction. It takes the topology and dynamics as hypotheses. The Python check exhausts small cyclic words, tests the sharp counting threshold, rederives the period-four angles, and checks the distinction between symmetry and surjectivity on finite examples. Neither verifies the analytic inputs.

**Sources.** Jan Kiwi, [Real laminations and the topological dynamics of complex polynomials](https://doi.org/10.1016/S0001-8708(03)00144-0), Theorem 2, Corollaries 2.15 and 2.18, Theorem 5.12, with the two November audits cited above. Douady and Hubbard, [On the dynamics of polynomial-like mappings](https://www.numdam.org/item/ASENS_1985_4_18_2_287_0/), Theorem 1, for straightening. For the backward-orbit argument, normality on any open set missing all inverse iterates follows by omitting three distinct elements of the backward orbit under every iterate. Such an open set misses the Julia set.

**Scope.** This independent synthesis adapts #329's rooted-branch proof and uses #345's definitions. It targets KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE and informs KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT. It leaves both ledger entries unchanged. No conclusion about ambient pullback graphs, Wave occurrences, widths, nonstationary transport, or MLC follows here. Prepared with OpenAI Codex. No independent human review recorded.
