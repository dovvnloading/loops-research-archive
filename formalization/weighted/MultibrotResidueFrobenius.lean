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

theorem boxRing_charP (p L : ℕ) (ι : Type*) [Fact p.Prime] :
    CharP (BoxRing p L ι) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [AddMonoidAlgebra.natCast_def,ZMod.natCast_self]
  simp

/-- The actual residue-box sum is Frobenius fixed in characteristic p. -/
theorem box_sum_periodic {ι : Type*} (p e : ℕ) [Fact p.Prime]
    (s : Finset ι) (v : ι → ι → ZMod (p^e-1)) :
    (∑ i ∈ s,boxMonomial p (p^e-1) (v i))^(p^e)=
      ∑ i ∈ s,boxMonomial p (p^e-1) (v i) := by
  letI : CharP (BoxRing p (p^e-1) ι) p := boxRing_charP p (p^e-1) ι
  apply sum_frobenius_fixed
  intro i hi
  have h : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  have hh := boxMonomial_period p (p^e-1) (v i)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p^e)] at hh
  exact hh


theorem boxMonomial_prod {ι τ : Type*} (p L : ℕ)
    (t : Finset τ) (v : τ → ι → ZMod L) :
    (∏ j ∈ t,boxMonomial p L (v j)) = boxMonomial p L (∑ j ∈ t,v j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [boxMonomial,AddMonoidAlgebra.one_def]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih]
    simp [boxMonomial,AddMonoidAlgebra.single_mul_single]

/-- The sum of monomials over labelled assignments is the product of
the single-unit choice sums. All assignments are counted with multiplicity. -/
theorem assignment_generating {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (p L : ℕ) (v : ι → ι → ZMod L) (w : τ → ℕ) :
    (∑ a : τ → ι,boxMonomial p L (∑ j,p^(w j) • v (a j))) =
      ∏ j,∑ i, (boxMonomial p L (v i))^(p^(w j)) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← boxMonomial_prod p L Finset.univ (fun j => p^(w j) • v (a j))]
  apply Finset.prod_congr rfl
  intro j hj
  simp [boxMonomial,AddMonoidAlgebra.single_pow]

/-- The actual residue coefficient count is transported to a reference
positive exponent by Frobenius. The following is the polynomial identity,
before taking the specified residue coefficient. -/
theorem assignment_reference {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (p e : ℕ) [Fact p.Prime] (v : ι → ι → ZMod (p^e-1))
    (w : τ → ℕ) (E : ℕ) (hE : 0 < E) (hJ : 0 < ∑ j,p^(w j))
    (hmod : ((∑ j,p^(w j))-1)%(p^e-1)=(E-1)%(p^e-1)) :
    (∑ a : τ → ι,boxMonomial p (p^e-1) (∑ j,p^(w j) • v (a j))) =
      (∑ i,boxMonomial p (p^e-1) (v i))^E := by
  classical
  letI : CharP (BoxRing p (p^e-1) ι) p := boxRing_charP p (p^e-1) ι
  rw [assignment_generating]
  rw [digit_unit_product p Finset.univ (fun i => boxMonomial p (p^e-1) (v i)) Finset.univ w]
  have hp := box_sum_periodic p e Finset.univ v
  have hh : p^e-1+1=p^e := Nat.sub_add_cancel (by
    have h : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
    omega)
  apply positive_pow_eq_of_shifted_residue _ (p^e-1) _ E hJ hE
  · rw [hh]
    exact hp
  · exact hmod


/-- Exact pinning bijection: an invariant family of labelled assignments
is the product of the possible distinguished box and the pinned family. -/
def pinEquiv {G τ : Type*} [AddCommGroup G] (P : (τ → G) → Prop)
    (j0 : τ) (hP : ∀ f : τ → G, ∀ b : G, P f → P (fun j => f j+b)) :
    {f : τ → G // P f} ≃ G × {f : τ → G // P f ∧ f j0=0} where
  toFun f :=
    (f.val j0, ⟨fun j => f.val j-f.val j0,
      by simpa only [sub_eq_add_neg] using hP f.val (-f.val j0) f.property,
      by simp⟩)
  invFun a := ⟨fun j => a.2.val j+a.1, hP a.2.val a.1 a.2.property.1⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    simp
  right_inv a := by
    rcases a with ⟨b, f⟩
    have h0 := f.property.2
    apply Prod.ext
    · change f.val j0+b=b
      rw [h0,zero_add]
    · apply Subtype.ext
      funext j
      change f.val j+b-(f.val j0+b)=f.val j
      rw [h0,zero_add]
      simp

theorem pin_card {G τ : Type*} [AddCommGroup G] (P : (τ → G) → Prop)
    (j0 : τ) (hP : ∀ f : τ → G, ∀ b : G, P f → P (fun j => f j+b)) :
    Nat.card {f : τ → G // P f} =
      Nat.card G * Nat.card {f : τ → G // P f ∧ f j0=0} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (pinEquiv P j0 hP)

theorem pin_card_zmod {τ : Type*} (p : ℕ) (P : (τ → ZMod p) → Prop)
    (j0 : τ) (hP : ∀ f : τ → ZMod p, ∀ b : ZMod p,
      P f → P (fun j => f j+b)) :
    Nat.card {f : τ → ZMod p // P f} =
      p * Nat.card {f : τ → ZMod p // P f ∧ f j0=0} := by
  rw [pin_card P j0 hP,Nat.card_zmod]


/-- Number of labelled assignments with the specified residue vector. -/
def residueCount {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (p L : ℕ) (v : ι → ι → ZMod L) (w : τ → ℕ) (r : ι → ZMod L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a : τ → ι =>
    (∑ j,p^(w j) • v (a j))=r)).card

theorem residueCount_coeff {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (p L : ℕ) (v : ι → ι → ZMod L) (w : τ → ℕ) (r : ι → ZMod L) :
    (residueCount p L v w r : ZMod p) =
      (∑ a : τ → ι,boxMonomial p L (∑ j,p^(w j) • v (a j))).coeff r := by
  classical
  calc
    _ = ∑ a : τ → ι, if (∑ j,p^(w j) • v (a j))=r then (1:ZMod p) else 0 := by
      unfold residueCount
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro a ha
      simp [boxMonomial,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

/-- The reference identity for actual residue counts modulo p, with
arbitrary finite labelled units and an explicitly positive reference. -/
theorem residueCount_reference {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (p e : ℕ) [Fact p.Prime] (v : ι → ι → ZMod (p^e-1)) (w : τ → ℕ)
    (r : ι → ZMod (p^e-1)) (E : ℕ)
    (hE : 0 < E) (hJ : 0 < ∑ j,p^(w j))
    (hmod : ((∑ j,p^(w j))-1)%(p^e-1)=(E-1)%(p^e-1)) :
    (residueCount p (p^e-1) v w r : ZMod p) =
      ((∑ i,boxMonomial p (p^e-1) (v i))^E).coeff r := by
  rw [residueCount_coeff,assignment_reference p e v w E hE hJ hmod]

end
end MultibrotResidueFrobenius
