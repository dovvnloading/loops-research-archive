import MultibrotDigitArithmetic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Frobenius reduction for the pinned labelled-box count

The counting problem can be put in a characteristic-p residue algebra.
The basic power transfer only uses variables fixed by the p^e Frobenius.
The actual finite labelled-count interpretation and digit factorial
evaluation are separate tasks, not assumptions of this module.
-/
namespace MultibrotResidueFrobenius

open Finset
noncomputable section

theorem sum_frobenius_fixed {R ι : Type*} [CommRing R] (p e : ℕ)
    [Fact p.Prime] [CharP R p] (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, x i^(p^e)=x i) :
    (∑ i ∈ s,x i)^(p^e)=∑ i ∈ s,x i := by
  rw [sum_pow_char_pow]
  exact Finset.sum_congr rfl hx

theorem pow_add_period {R : Type*} [Monoid R] (x : R) (L n : ℕ)
    (hn : 0 < n) (hx : x^(L+1)=x) :
    x^(n+L)=x^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  calc
    _ = x^k*x^(L+1) := by rw [← pow_add]; congr 1; omega
    _ = _ := by rw [hx,pow_succ]

theorem pow_add_multiple_period {R : Type*} [Monoid R] (x : R) (L n q : ℕ)
    (hn : 0 < n) (hx : x^(L+1)=x) :
    x^(n+L*q)=x^n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,
      pow_add_period x L (n+L*q) (by omega) hx,ih]

theorem pow_eq_reduced {R : Type*} [Monoid R] (x : R) (L n : ℕ)
    (hn : 0 < n) (hx : x^(L+1)=x) :
    x^n=x^((n-1)%L+1) := by
  have he : n=((n-1)%L+1)+L*((n-1)/L) := by
    have h := Nat.mod_add_div (n-1) L
    omega
  calc
    _ = x^(((n-1)%L+1)+L*((n-1)/L)) := congrArg (fun k => x^k) he
    _ = _ := pow_add_multiple_period x L _ _ (by omega) hx

theorem positive_pow_eq_of_shifted_residue {R : Type*} [Monoid R]
    (x : R) (L n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hx : x^(L+1)=x) (h : (n-1)%L=(m-1)%L) :
    x^n=x^m := by
  rw [pow_eq_reduced x L n hn hx,pow_eq_reduced x L m hm hx,h]

/-- Replace any product of individual Frobenius power sums by a single
power of the original sum. This is the digit-unit factorization. -/
theorem digit_unit_product {R ι τ : Type*} [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (s : Finset ι) (x : ι → R)
    (t : Finset τ) (w : τ → ℕ) :
    (∏ j ∈ t,∑ i ∈ s,x i^(p^(w j))) =
      (∑ i ∈ s,x i)^(∑ j ∈ t,p^(w j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,pow_add,
      sum_pow_char_pow]

abbrev BoxRing (p L : ℕ) (ι : Type*) := AddMonoidAlgebra (ZMod p) (ι → ZMod L)

def boxMonomial (p L : ℕ) {ι : Type*} (v : ι → ZMod L) : BoxRing p L ι :=
  AddMonoidAlgebra.single v 1

theorem boxMonomial_period (p L : ℕ) {ι : Type*} (v : ι → ZMod L) :
    boxMonomial p L v^(L+1)=boxMonomial p L v := by
  have hz : L • v=0 := by
    funext i
    change L • v i=0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  unfold boxMonomial
  rw [AddMonoidAlgebra.single_pow,one_pow,add_nsmul,one_nsmul,hz,zero_add]

/-- The actual residue-box sum is Frobenius fixed whenever its ring has
characteristic p. The instance can be supplied by the standard scalar
embedding of ZMod p into the additive monoid algebra. -/
theorem box_sum_periodic {ι : Type*} (p e : ℕ) [Fact p.Prime]
    [CharP (BoxRing p (p^e-1) ι) p]
    (s : Finset ι) (v : ι → ι → ZMod (p^e-1)) :
    (∑ i ∈ s,boxMonomial p (p^e-1) (v i))^(p^e)=
      ∑ i ∈ s,boxMonomial p (p^e-1) (v i) := by
  apply sum_frobenius_fixed
  intro i hi
  have h : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  convert boxMonomial_period p (p^e-1) (v i) using 1 <;> omega

end
end MultibrotResidueFrobenius
