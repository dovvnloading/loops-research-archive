# Prime-power classification of the arithmetic exterior moment law

Date: 2026-12-10. AI: OpenAI ChatGPT GPT-6.2. Human review: none.

This is a further written mathematical theorem, following [the quadratic digit law](DIGIT_LAW.md). The general prime-power counting argument and its complex analytic bridge are **not yet Lean-formalized**. An independent exact modular audit was executed for ten prime-power degrees. This is not a proof of MLC or a claimed new MLC case.

## 1. Statement

For integer d>=2 let P_0(c)=0 and P_(m+1)(c)=P_m(c)^d+c. Let M_d be the Multibrot connectedness locus, Phi_d its normalized exterior uniformization, H_d(t)=t Phi_d(1/t), and F_d=tH'_d/H_d=sum_(k>=1) a_(d,k)t^k.

Fix a prime p. Let s_p(k) be the sum of the base-p digits of k, and write Delta_p(k)=product_i (digit_i(k)!). If d=p^e, e>=1, then:

* a_(d,k)=0 exactly when k is positive and d-1 does not divide k.
* For every positive k with d-1 dividing k, w=s_p(k)/(p-1) is an integer and

      a_(d,k)=U/p^w,  U an integer prime to p,
      U ≡ (-1)^(w+1) Delta_p(k) (mod p).

  Thus |a_(d,k)|_p=p^w, with the *leading unit* also determined by the base-p digits.
* The forward critical polynomial has an exact complementary law. For 1<=j<=d^m, j≡1 mod d-1, let v=(s_p(j)-1)/(p-1). Then

      [c^j]P_(m+1)=p^v V,
      V Delta_p(j) ≡ (-1)^v (mod p).

  All other exponents have coefficient zero.
* Conversely, for any integer d>=2 and prime p dividing d, the proposed digit valuation law at every positive k divisible by d-1 holds **if and only if d is a power of p**. Necessity already follows at the first nonzero coefficient k=d-1.

The proof is entirely algebraic until the exterior-germ identification. For d=2 it agrees with the independent polynomial-filtration proof in DIGIT_LAW.md. The extra residue assertion at odd primes is not contained in that binary result.

## 2. The one-step arithmetic lemma

Write L=d-1. First suppose L>1 (the quadratic L=1 case is handled by DIGIT_LAW.md). Let a=p^r with 0<=r<e, and D=p^h with h≡r mod e and h>=r. Suppose an integer polynomial Q has support precisely the exponents j in [a,D] congruent to a mod L, and on that support

    Q_j = p^v_j V_j,
    v_j=(s_p(j)-1)/(p-1),
    V_j Delta_p(j) ≡ (-1)^v_j mod p.                    (A)

All these v_j are nonnegative integers because a≡1 mod p-1. We claim Q^p has the same coefficient rule on precisely the exponents j in [p a,p D] with j≡p a mod L. This assertion includes the transition from a=p^(e-1) to p a=d≡1 mod L, but the minimum exponent there is d, not 1.

Fix a target j in the stated range, write S=s_p(j), and v=(S-1)/(p-1).

Expand Q^p over ordered p-tuples of positive supported exponents j_i with sum j. The cyclic permutation of p positions groups all nonconstant tuples into orbits of exactly p; their product is constant on each orbit. If all j_i are equal, the term is Q_(j/p)^p. Its valuation is p*(s_p(j/p)-1)/(p-1)=p*v, since multiplication by p does not change digit sum. Thus it contributes to the normalized residue modulo p only when v=0, that is S=1. In this case j is a power of p with j>=p a, the diagonal term exists, and its normalized unit is 1. Every nonconstant orbit has valuation at least 1 and cannot affect it.

Now let S>1, hence S>=p. Each nonconstant cyclic orbit contributes p times a product, with valuation

    1 + sum_i (s_p(j_i)-1)/(p-1)
      = (sum_i s_p(j_i)-1)/(p-1) >= v.

Equality holds exactly when the addition of the j_i has no base-p carries. Any carry lowers the digit sum by a positive multiple of p-1 and makes the normalized contribution divisible by p. The diagonal term has valuation p*v>v.

For no-carry tuples, label each of the j's digit units separately, each unit having weight p^l in digit position l. A tuple specifies how many units of each weight enter each of p labelled boxes. Its number of realizations is Delta_p(j)/product_i Delta_p(j_i). It is a positive integer, invariant under cyclic permutation. By (A), multiplication by Delta_p(j) and division by p^v give the leading residue of the orbit equal to (-1)^(v-1) times this realization number. Consequently, if N is the total number of labelled assignments of the digit units to the p boxes whose weighted sums lie in [a,D] and equal a modulo L, then

    ([x^j]Q^p / p^v) Delta_p(j)
        ≡ (-1)^(v-1) N/p (mod p).                     (B)

All such boxes are nonempty since a is nonzero modulo L. The cyclic action on assignments is free (a labelled unit cannot stay in its box under a nontrivial p-cycle), so N is divisible by p. It remains to prove N/p≡-1 mod p.

### 2a. No units in the highest position h

In this case each weighted sum is <D, even without the upper cutoff, since j<D. Positivity and congruence ensure each sum is >=a. Hence N is simply the number of assignments with each box sum congruent to a mod L.

Use a ring A of characteristic p^2 with residue field F_d. Concretely, take A=(Z/p^2 Z)[X]/(f_tilde), where f_tilde lifts a monic irreducible polynomial f of degree e over F_p. Its underlying module is free of rank e. Each nonzero residue z in F_d has a unique lift zeta satisfying zeta^L=1: choose any lift u, then u+p b solves the condition uniquely by the first-order binomial expansion, since L*u^(L-1) is a unit modulo p. These lifts form a group U of order L, reducing bijectively to F_d^*. For an integer n, the sum over U of zeta^n equals L if L divides n, and zero otherwise. Indeed choose a lift whose nth power differs from 1 modulo p in the latter case and multiply the sum by it; its difference from 1 is a unit in A.

The root-of-unity filter for the count N in A is therefore

    N = L^(-p) sum_(zeta_1,...,zeta_p in U)
         (product_i zeta_i)^(-a)
         product_l (sum_i zeta_i^(p^l))^(digit_l(j)).    (C)

Each labelled unit contributes a choice of box and the corresponding root power; the filter enforces every box congruence. In (C) group the p-tuples of roots into cyclic orbits. Off-diagonal orbits have length p, and their representatives modulo p depend only on the residue of j modulo L: by the Frobenius identity in F_d,

    product_l (sum_i zeta_i^(p^l))^(digit_l(j))
        ≡ (sum_i zeta_i)^j mod p.

For positive j this depends only on j mod L, including when the sum is zero. Compare (C) with the reference index j0=p a, a single digit unit of weight p a. Its assignment count is zero because p nonempty boxes cannot contain only one unit. The off-diagonal contributions to the two counts agree modulo p^2. For j with S>=p, each diagonal contribution in (C) contains p^S and vanishes modulo p^2. For the reference it is p*zeta^(j0-pa)=p. Thus the difference of counts is

    N-0 ≡ -L^(-p) p L ≡ -p (mod p^2),

since L^(1-p)≡1 mod p. The embedding of Z/p^2 Z in A is injective, so this is an integer congruence. It proves N/p≡-1 mod p.

The comparison reference does not need to satisfy the original D cutoff: it is used in the unrestricted congruence filter only.

### 2b. Highest digit b at position h

For j<pD, write j=bD+j', 1<=b<=p-1, 0<=j'<D. (The endpoint j=pD has S=1 and was already covered.) No-carry assignments with box sums <=D force each of the b labelled highest units to occupy its own box, with no other units there. This is allowed because D≡a. Since S>=p>b, the remaining total j' is positive. Let t=p-b. The remaining t labelled boxes have sum congruent to a modulo L, with no further cutoff needed because their total j'<D. They have N' possible assignments of the residual units. Now

    N = p!/(p-b)! * N'.

A root-of-unity filter over F_d itself, with t boxes, shows N' modulo p depends only on the positive integer j' modulo L, by the same Frobenius identity. It equals the count at reference j''=t a, whose base-p expansion has precisely t units of weight a. Since a is nonzero modulo L, each of the t boxes must be nonempty, so the reference count is t!. Here j'≡(p-b)a=t a mod L and j'',j'>0. Thus N'≡t! mod p, and Wilson's theorem gives

    N/p ≡ (p-1)!/t! * t! ≡ -1 mod p.

Together with (B), this proves that the normalized residue is (-1)^v, which is nonzero because digit factorials are prime to p. It proves the one-step lemma in every case. The use of L>1 is essential for nonempty boxes; for L=1 the separate binary proof supplies the theorem.

## 3. Iterate the lemma through a full degree-p^e step

Begin with P_1=x, which satisfies (A) for a=1,D=1. Apply the one-step lemma e times to compute P_(m+1)^d: the minimal exponent is successively p,p^2,...,p^e=d, the maximum is successively pD,...,dD, and the residue class is the corresponding power of p modulo L. The same coefficient congruence survives each step. Adding x restores the exponent 1 with coefficient 1, and fills exactly the prescribed support in [1,dD] congruent to 1 mod L. Induct on m to establish the forward polynomial law. In particular the intermediate polynomial powers are not assumed to have the final residue class.

## 4. Exact moment valuation and unit

Let D=d^m=p^H, H=e m, and R_m(t)=t^D P_(m+1)(1/t). The reciprocal polynomial has constant term 1 and only exponents divisible by L. For 0<i<D and L|i, reversing the coefficient rule yields

    v_p(r_i)=H-(s_p(i-1)+1)/(p-1),   r_i=[t^i]R_m,

by the H-digit complement identity s_p(D-i)=H(p-1)-s_p(i-1). Its normalized unit is (-1)^v_p(r_i)/Delta_p(D-i).

Set J_m=tR'_m/R_m; its coefficients J_k vanish off the same residue class. From the exact Newton identity

    J_k = k*r_k - sum_(1<=i<k) r_i J_(k-i)

prove by strong induction, for 0<k<D and L|k, that v_p(J_k)=H-s_p(k)/(p-1).

The linear term has exactly this valuation since s_p(k-1)=s_p(k)-1+(p-1)v_p(k). Each nonzero convolution term has an additional factor of p: for a=i-1, b=k-i, a+b+1=k<D, the number of carries in adding a and b is at most H-1-v_p(k). No carry can start among the trailing v_p(k) digits p-1 of k-1, and no carry exits the top digit. Each carry lowers the digit sum by p-1. Thus

    s_p(i-1)+s_p(k-i) <= s_p(k)-1+(H-1)(p-1).

By the induction hypothesis and the reciprocal coefficient valuation this makes every convolution valuation at least H+1-s_p(k)/(p-1). Consequently the linear term alone determines the leading unit.

To simplify that unit, use Wilson's identity (p-1-b)! * b! ≡ (-1)^(b+1) mod p for 0<=b<p. The H digits of D-k are the complements of those of k-1. If u=v_p(k), the first u digits of k-1 are p-1, and the next digit is one less than the corresponding nonzero digit of k. Thus, for w=s_p(k)/(p-1),

    (k/p^u) Delta_p(k-1) ≡ (-1)^u Delta_p(k) mod p.

Combining the complementary factorial identity with the forward unit sign gives

    J_k / p^(H-w) ≡ (-1)^(w+1) Delta_p(k) mod p

for odd p (the sign is immaterial at p=2). For odd p, the simplification uses that s_p(k-1) is odd, since s_p(k) is divisible by the even integer p-1. This is independent of the chosen depth H.

## 5. Stabilization and the actual Multibrot germ

The reciprocal recurrence and logarithmic-derivative difference at general d are

    R_(m+1)=R_m^d+t^(d^(m+1)-1),
    J_(m+1)-d J_m =
      t^g (g R_m - d t R'_m)/(R_m R_(m+1)),
    g=d^(m+1)-1.

Hence the normalized coefficients [t^k]J_m/d^m stabilize exactly once k<d^(m+1)-1. The limiting normalized roots R_m^(1/d^m) converge near zero to H_d by the classical exterior construction, just as in NOTE.md: the logarithms telescope and the critical-orbit escape formula identifies the exterior uniformization. Differentiation on a smaller disk identifies the stabilized jets with F_d. For every fixed positive k choose m with k<d^m. The integer jet identity above proves both the exact denominator and the residue in Section 1. Support and nonvanishing give the stated iff for zero coefficients. The standard Cauchy-transform interpretation in DIGIT_LAW.md then also applies to harmonic measure of M_d.

For d=p (prime), the Gauss envelope is exactly max_(n>=1) p^n r^(p^n-1). For d=p^e with e>1 the exact digit formula is instead maximized over k divisible by d-1; do not silently replace this residue-restricted maximum by the prime case. In all prime-power cases, |a_(d,k)|_p<=k+1 and the indices k=d^m-1 attain k+1 (because the smallest integer with digit sum n(p-1) is p^n-1). Therefore the p-adic coefficient radius is one, and the weighted Gauss norm diverges as r tends to one. The transcendence proof of NOTE.md applies without change.

## 6. Necessity of prime-power degree

For any integer degree d>=2, R_1=1+t^(d-1), so stabilization gives the exact first nonconstant coefficient

    a_(d,d-1) = (d-1)/d.

If p divides d, write d=p^e u with p not dividing u and e>=1. Then the denominator exponent of this coefficient at p is e, whereas

    s_p(d-1)/(p-1)
      = e + s_p(u-1)/(p-1).

The equality follows by writing d-1=p^e(u-1)+(p^e-1), a concatenation of disjoint digit positions. If u>1 the second summand is strictly positive, so the proposed digit law fails at its very first admissible index. This proves necessity, and the preceding theorem proves sufficiency. No claim about primes not dividing d is needed; all rational coefficients have denominators supported on prime divisors of d by stabilization.

## 7. Exact independent audit and proof boundary

The follow-up [REFEREE.md](REFEREE.md) checks the root-filter boundary cases and records an independent labelled-assignment dynamic program and exact companion-trace computation. These checks do not replace full Lean formalization.

The script check_prime_power_law.py was executed successfully. It checks both valuations and unit residues of the forward coefficients and the stabilized jets, all symmetry zeros in the tested ranges, and explicit non-prime-power first-coefficient counterexamples:

    degree 2, depth 10: 1024 forward coefficients, 1023 jets
    degree 4, depth 5: 342 forward coefficients, 341 jets
    degree 8, depth 3: 74 forward coefficients, 73 jets
    degree 16, depth 2: 18 forward coefficients, 17 jets
    degree 3, depth 6: 365 forward coefficients, 364 jets
    degree 9, depth 3: 92 forward coefficients, 91 jets
    degree 27, depth 2: 29 forward coefficients, 28 jets
    degree 5, depth 4: 157 forward coefficients, 156 jets
    degree 25, depth 2: 27 forward coefficients, 26 jets
    degree 7, depth 3: 58 forward coefficients, 57 jets

For degrees 6 and 10 the first-coefficient discrepancy is also exact. This finite audit is supplementary, not the proof of the unrestricted theorem. The general prime-power proof above uses elementary polynomial algebra, digit carries, finite fields and a root-of-unity filter in a ring of characteristic p^2. No hypothesis concerning local connectivity or a new analytic carrier is consumed. The uniformization and harmonic-measure identifications are standard analytic inputs. The full generalization, including the counting lemma and analytic endpoint, has not yet been formalized in Lean. The quadratic Lean modules are separately registered and their CI status must be read independently.

No global theorem about local connectivity follows from the digit law. The arithmetic-to-complex-boundary bridge remains open. The result is a new direction relative to the archive's marked-width program; external mathematical priority has not been established. Released under CC0.
