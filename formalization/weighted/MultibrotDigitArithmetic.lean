import Mathlib
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# General-base carries and the prime-power first-coefficient obstruction

The shifted carry bound is the general-p ingredient used in strict Newton
dominance. The first exterior coefficient formula is the explicit number
(d-1)/d; its analytic identification is in the research note. The cyclic
root-of-unity count for the prime-power sufficiency direction is separate.
-/

namespace MultibrotDigitArithmetic

noncomputable section
set_option maxHeartbeats 1000000

def digitSum (p k : ℕ) : ℕ := (Nat.digits p k).sum

@[simp] theorem digitSum_zero (p : ℕ) : digitSum p 0 = 0 := by
  simp [digitSum,Nat.digits_zero]

theorem digitSum_split (p q r : ℕ) (hp : 1 < p) (hr : r < p) :
    digitSum p (p*q+r) = digitSum p q+r := by
  by_cases h : q=0 ∧ r=0
  · rcases h with ⟨rfl,rfl⟩
    simp
  · have hne : r ≠ 0 ∨ q ≠ 0 := by omega
    rw [show p*q+r=r+p*q by omega]
    simp [digitSum,Nat.digits_add p hp r q hr hne,add_comm]

theorem digitSum_positive (p : ℕ) (hp : 1 < p) (n : ℕ) (hn : 0 < n) :
    0 < digitSum p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := n/p
    let r := n%p
    have hq : q < n := Nat.div_lt_self hn hp
    have hr : r < p := Nat.mod_lt _ (by omega)
    have he : n=p*q+r := by
      dsimp [q,r]
      have hh := Nat.mod_add_div n p
      omega
    calc
      0 < digitSum p q+r := by
        by_cases hz : q=0
        · have hrp : 0 < r := by rw [hz,mul_zero,zero_add] at he; omega
          omega
        · have hw := ih q hq (Nat.pos_of_ne_zero hz)
          omega
      _ = digitSum p n := by rw [← digitSum_split p q r hp hr,← he]

theorem quotient_lt (p q r D : ℕ) (h : p*q+r < p*D) : q < D := by
  by_contra! hn
  have hh := Nat.mul_le_mul_left p hn
  omega

/-- Both unshifted and shifted carry bounds are proved at once, with
the possible incoming carry epsilon equal to zero or one. -/
theorem carry_bound_aux (p : ℕ) (hp : 1 < p) (H : ℕ) :
    ∀ a b ε : ℕ, ε ≤ 1 → a+b+ε < p^H →
      digitSum p a+digitSum p b+p*ε ≤ H*(p-1)+digitSum p (a+b+ε) := by
  induction H with
  | zero =>
    intro a b ε hε h
    simp only [pow_zero] at h
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have he : ε=0 := by omega
    simp [ha,hb,he]
  | succ H ih =>
    intro a b ε hε h
    let u := a/p
    let v := b/p
    let r := a%p
    let s := b%p
    let t := r+s+ε
    have hr : r < p := Nat.mod_lt _ (by omega)
    have hs : s < p := Nat.mod_lt _ (by omega)
    have ha : a=p*u+r := by
      dsimp [u,r]
      have hh := Nat.mod_add_div a p
      omega
    have hb : b=p*v+s := by
      dsimp [v,s]
      have hh := Nat.mod_add_div b p
      omega
    have hwa : digitSum p a=digitSum p u+r := by
      calc
        _ = digitSum p (p*u+r) := congrArg (digitSum p) ha
        _ = _ := digitSum_split p u r hp hr
    have hwb : digitSum p b=digitSum p v+s := by
      calc
        _ = digitSum p (p*v+s) := congrArg (digitSum p) hb
        _ = _ := digitSum_split p v s hp hs
    have hsum : a+b+ε=p*(u+v)+t := by
      calc
        _ = (p*u+r)+(p*v+s)+ε := by rw [← ha,← hb]
        _ = _ := by dsimp [t]; ring
    have hpow : p^(H+1)=p*p^H := by rw [pow_succ]; ring
    have hH : (H+1)*(p-1)=H*(p-1)+(p-1) := by ring
    rw [hwa,hwb,hH]
    by_cases ht : t < p
    · have hq : u+v < p^H := by
        apply quotient_lt p (u+v) t (p^H)
        rw [← hsum,← hpow]
        exact h
      have hi := ih u v 0 (by omega) (by simpa using hq)
      rw [hsum,digitSum_split p (u+v) t hp ht]
      dsimp [t]
      have he : ε=0 ∨ ε=1 := by omega
      rcases he with rfl | rfl <;> simp at hi ⊢ <;> omega
    · have ht' : t-p < p := by dsimp [t] at *; omega
      have hts : t=p+(t-p) := by omega
      have hsum' : a+b+ε=p*(u+v+1)+(t-p) := by
        calc
          _ = p*(u+v)+t := hsum
          _ = p*(u+v)+(p+(t-p)) := by nth_rw 1 [hts]
          _ = _ := by ring
      have hq : u+v+1 < p^H := by
        apply quotient_lt p (u+v+1) (t-p) (p^H)
        rw [← hsum',← hpow]
        exact h
      have hi := ih u v 1 (by omega) hq
      rw [hsum',digitSum_split p (u+v+1) (t-p) hp ht']
      have he : ε=0 ∨ ε=1 := by omega
      rcases he with rfl | rfl <;> dsimp [t] at * <;> simp at hi ⊢ <;> omega

theorem shifted_carry_bound (p H a b : ℕ) (hp : 1 < p)
    (h : a+b+1 < p^H) :
    digitSum p a+digitSum p b+p ≤ H*(p-1)+digitSum p (a+b+1) := by
  simpa using carry_bound_aux p hp H a b 1 (by omega) h

/-- Appending e maximal base-p digits, including the all-zero prefix. -/
theorem digitSum_suffix (p e u : ℕ) (hp : 1 < p) :
    digitSum p (p^e*u+(p^e-1)) = e*(p-1)+digitSum p u := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpos : 0 < p^e := pow_pos (by omega) _
    have hpow : p^(e+1)=p*p^e := by rw [pow_succ]; ring
    have hsum : p*(p^e-1)+p=p*p^e := by
      calc
        p*(p^e-1)+p = p*(p^e-1)+p*1 := by rw [mul_one]
        _ = p*p^e := by rw [← mul_add,Nat.sub_add_cancel (by omega : 1≤p^e)]
    have hsub : p*p^e-1=p*(p^e-1)+(p-1) := by omega
    have he : p^(e+1)*u+(p^(e+1)-1)=p*(p^e*u+(p^e-1))+(p-1) := by
      rw [hpow,hsub]
      ring
    rw [he,digitSum_split p (p^e*u+(p^e-1)) (p-1) hp (by omega),ih]
    ring

theorem digitSum_degree_minus_one (p e u : ℕ) (hp : 1 < p) (hu : 0 < u) :
    digitSum p (p^e*u-1)=e*(p-1)+digitSum p (u-1) := by
  have hpos : 0 < p^e := pow_pos (by omega) _
  have hm : p^e*(u-1)+p^e=p^e*u := by
    calc
      p^e*(u-1)+p^e = p^e*(u-1)+p^e*1 := by rw [mul_one]
      _ = p^e*u := by rw [← mul_add,Nat.sub_add_cancel (by omega : 1≤u)]
  have he : p^e*u-1=p^e*(u-1)+(p^e-1) := by omega
  rw [he,digitSum_suffix p e (u-1) hp]

theorem nonpower_digit_excess (p e u : ℕ) (hp : 1 < p) (hu : 1 < u) :
    e*(p-1)<digitSum p (p^e*u-1) := by
  rw [digitSum_degree_minus_one p e u hp (by omega)]
  have h := digitSum_positive p hp (u-1) (by omega)
  omega

/-- The first nonconstant normalized logarithmic-derivative coefficient,
as an explicit rational number. Its complex-germ identification is written. -/
def firstCoeff (d : ℕ) : ℚ := ((d-1:ℕ):ℚ)/(d:ℚ)

theorem padicNorm_prime_pow (p : ℕ) [Fact p.Prime] (e : ℕ) :
    padicNorm p ((p:ℚ)^e)=((p:ℚ)⁻¹)^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,padicNorm.mul,ih,pow_succ,padicNorm.padicNorm_p_of_prime]

theorem firstCoeff_norm (p : ℕ) [Fact p.Prime] (e u : ℕ)
    (he : 0 < e) (hu : 0 < u) (hnu : ¬ p ∣ u) :
    padicNorm p (firstCoeff (p^e*u))=(p:ℚ)^e := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hd : p ∣ p^e*u := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
    refine ⟨p^j*u,?_⟩
    rw [pow_succ]
    ring
  have hdpos : 0 < p^e*u := mul_pos (pow_pos (by omega) _) hu
  have hnd : ¬ p ∣ (p^e*u-1) := by
    intro hn
    have hh := Nat.dvd_sub hd hn
    rw [show p^e*u-(p^e*u-1)=1 by omega] at hh
    have hp1 := Nat.dvd_one.mp hh
    omega
  rw [firstCoeff,padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr hnd,
    Nat.cast_mul,Nat.cast_pow,padicNorm.mul,padicNorm_prime_pow,
    (padicNorm.nat_eq_one_iff _).mpr hnu,mul_one,one_div,← inv_pow,inv_inv]

/-- At any nontrivial p-coprime factor u, the naive digit exponent already
exceeds the actual first-coefficient exponent. -/
theorem firstCoeff_nonpower_obstruction (p : ℕ) [Fact p.Prime] (e u : ℕ)
    (he : 0 < e) (hu : 1 < u) (hnu : ¬ p ∣ u) :
    padicNorm p (firstCoeff (p^e*u))=(p:ℚ)^e ∧
      e*(p-1)<digitSum p (p^e*u-1) :=
  ⟨firstCoeff_norm p e u he (by omega) hnu,
    nonpower_digit_excess p e u (Fact.out : p.Prime).one_lt hu⟩

end
end MultibrotDigitArithmetic
