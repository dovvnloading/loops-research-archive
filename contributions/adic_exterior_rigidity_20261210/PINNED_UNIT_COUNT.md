# Pinned-unit proof of the cyclic count (follow-up draft)

This is a simplification of PRIME_POWER_LAW.md, §2a and §2b. It removes the
characteristic-p² lifting ring and all roots-of-unity filtering from the
counting proof. The full general coefficient theorem remains a separate
research draft, not part of the proposed quadratic merge.

Let p be prime, d=p^e>2, L=d-1, a=p^r with 0<=r<e, and D=p^H,
where H is congruent to r modulo e. Use the notation and hypotheses of
the one-step lemma in PRIME_POWER_LAW. For an admissible target j with
s_p(j)>=p, let N count the labelled carry-free assignments into p boxes
whose sums are in [a,D] and congruent to a mod L. We need N/p=-1 mod p.

## 1. The residue-count transfer

Work in the group algebra A=F_p[(Z/LZ)^t], with t the number of labelled
boxes. Write x_i for the monomial of the i-th coordinate unit and
y=sum_i x_i. Every x_i^d=x_i, so y^d=y by Frobenius. Thus y^n depends
only on the positive exponent n modulo L, for n>=1 (exponent zero is
not identified with L).

For any labelled digit units of weights p^l, the generating polynomial of
all assignments of the units to the t boxes is the product over units of
(sum_i x_i^(p^l)). Its coefficient at a residue vector is the count
modulo p. By Frobenius this product equals y^(sum weights). This is
valid for any collection of labelled units, including repetitions.

For any vector of least nonnegative residue representatives
r=(r_1,...,r_t), put E=sum_i r_i. If E>0 and the total weight is positive
and congruent to E mod L, the assignment count at r equals the
coefficient of y^E at r. In the expansion of y^E, every tuple of
nonnegative exponents with residues r_i must have exponents r_i+L k_i
with k_i>=0. Their total E forces all k_i=0. Consequently that
coefficient is exactly the multinomial E!/(product_i r_i!) modulo p.
The multinomial version of Lucas's theorem, or the repeated Frobenius
factorization of the ordinary polynomial (sum_i X_i)^E over F_p,
evaluates this coefficient digit by digit when there are no carries.

## 2. No unit in the highest position

If j<D, all upper cutoffs are automatic and the residue a forces each
box nonempty with sum at least a. Choose any one labelled digit unit of
weight u=p^l in j. The cyclic action relabelling the p boxes is free,
and exactly one member of each orbit sends the chosen unit to box one.
Therefore N/p is the ordinary count of assignments of the remaining
units to p boxes with residue vector

    r = ((a-u) mod L, a, ..., a).

Their total j-u is positive because s_p(j)>=p. Let u'=p^s, 0<=s<e,
be the representative of u mod L, and let r0 be the least nonnegative
residue of a-u'. Then E=r0+(p-1)a is positive and
E congruent to j-u mod L. The transfer of §1 applies.

The base-p digit of r0 in position r is zero, in all three cases:

* s=r: r0=0;
* s<r: r0=p^r-p^s, with digits p-1 in positions s,...,r-1;
* s>r: r0=p^e-1+p^r-p^s. Starting with e digits p-1, subtracting
  p^s and adding p^r leaves positions r,...,s-1 zero.

Adding the p-1 copies of a to r0 is therefore carry free, with the
r-th digit of E equal to p-1. In the Lucas multinomial product, each
other digit belongs entirely to the first box, while the r-th digit is
distributed one each to the other p-1 boxes. Hence

    N/p = (p-1)! = -1 (mod p)

by Wilson. No root lifting or extension of the coefficient field is used.

## 3. Highest units and cutoff

If j=bD+j' with 1<=b<p and 0<=j'<D, each of the b highest labelled
units must be alone in its box. Since the digit sum is at least p, j'>0.
Pin one of these units to the first box; choose the other b-1 boxes
injectively in (p-1)!/(p-b)! ways. The remaining t=p-b boxes all require
residue a and have no upper restriction because their combined total
is j'<D. Their total is congruent to ta mod L. Apply §1 to the vector
(a,...,a), with E=ta. Its carry-free multinomial is t! mod p. Thus
again N/p = (p-1)! = -1 mod p. The diagonal endpoint pD has digit sum
one and is handled by the original proof.

This recovers the normalized cyclic residue needed in the full
prime-power proof. The group algebra transfer is a simpler formalization
target than a characteristic-p² Teichmüller lift. The full count
interpretation, pinning bijection, Lucas multinomial step, and complete
prime-power Newton theorem still require kernel proofs. The companion
and cyclic assignment checks remain finite evidence, not substitutes.

## Verification

MultibrotDigitArithmetic.lean passed full weighted CI and axiom audit
on b0f63320b94cb0205977cb8243e05a12a19786fa (run 48617704439).
MultibrotResidueFrobenius.lean contains a new formalization candidate
for Frobenius and residue-power transfer. Its own check is required.
An independent modular pinned-assignment audit tested 632 choices of
distinguished unit across nine prime-power cases; all residues were
p-1. No MLC or ledger status promotion.
