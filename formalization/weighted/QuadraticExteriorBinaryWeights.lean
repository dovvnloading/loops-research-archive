import Mathlib.Data.Nat.BitIndices
import Mathlib

/-!
# Binary carries for the arithmetic exterior germ

The weight is the actual length of the list of nonzero binary digits.
The shifted carry bound is what makes the Newton sum's linear term
strictly dominate every nonlinear convolution term.
-/

namespace QuadraticExteriorBinaryWeights

def weight (n : ℕ) : ℕ := n.bitIndices.length

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]

@[simp] theorem weight_even (n : ℕ) : weight (2*n) = weight n := by
  simp [weight]

@[simp] theorem weight_odd (n : ℕ) : weight (2*n+1) = weight n+1 := by
  simp [weight]

@[simp] theorem weight_pow (m : ℕ) : weight (2^m) = 1 := by
  simp [weight]

theorem parity_split (n : ℕ) : ∃ a, n = 2*a ∨ n = 2*a+1 :=
  ⟨n/2, by omega⟩

theorem weight_pos {k : ℕ} (hk : 0 < k) : 0 < weight k := by
  by_contra h
  have hz : weight k = 0 := by omega
  have he : k.bitIndices = [] := List.length_eq_zero_iff.mp hz
  have hh := Nat.sum_map_two_pow_bitIndices k
  rw [he] at hh
  simp at hh
  omega

theorem weight_succ_le (k : ℕ) : weight (k+1) ≤ weight k+1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨a, rfl | rfl⟩ := parity_split k
    · simp
    · rw [show 2*a+1+1=2*(a+1) by omega, weight_even, weight_odd]
      have hh := ih a (by omega)
      omega

theorem weight_add_le (a b : ℕ) : weight (a+b) ≤ weight a + weight b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hz : a = 0
    · subst a
      simp
    obtain ⟨u, rfl | rfl⟩ := parity_split a <;>
      obtain ⟨v, rfl | rfl⟩ := parity_split b
    · rw [show 2*u+2*v=2*(u+v) by omega]
      simpa only [weight_even] using ih u (by omega) v
    · rw [show 2*u+(2*v+1)=2*(u+v)+1 by omega]
      simp only [weight_odd, weight_even]
      have hh := ih u (by omega) v
      omega
    · rw [show 2*u+1+2*v=2*(u+v)+1 by omega]
      simp only [weight_odd, weight_even]
      have hh := ih u (by omega) v
      omega
    · rw [show 2*u+1+(2*v+1)=2*(u+v+1) by omega]
      simp only [weight_even, weight_odd]
      have hh := ih u (by omega) v
      have hs := weight_succ_le (u+v)
      omega

theorem weight_top (m k : ℕ) (hk : k < 2^m) :
    weight (2^m+k) = weight k+1 := by
  induction m generalizing k with
  | zero =>
    have h : k=0 := by simpa using hk
    subst k
    simp
  | succ m ih =>
    rw [pow_succ] at hk ⊢
    obtain ⟨u, rfl | rfl⟩ := parity_split k
    · rw [show 2^m*2+2*u=2*(2^m+u) by omega, weight_even, weight_even]
      exact ih u (by omega)
    · rw [show 2^m*2+(2*u+1)=2*(2^m+u)+1 by omega,
        weight_odd, weight_odd, ih u (by omega)]

theorem weight_complement (m k : ℕ) (hk : k < 2^m) :
    weight (2^m-1-k) + weight k = m := by
  induction m generalizing k with
  | zero =>
    have h : k=0 := by simpa using hk
    subst k
    simp
  | succ m ih =>
    rw [pow_succ] at hk ⊢
    obtain ⟨u, rfl | rfl⟩ := parity_split k
    · rw [show 2^m*2-1-2*u=2*(2^m-1-u)+1 by omega, weight_odd, weight_even]
      have hh := ih u (by omega)
      omega
    · rw [show 2^m*2-1-(2*u+1)=2*(2^m-1-u) by omega, weight_even, weight_odd]
      have hh := ih u (by omega)
      omega

theorem weight_bound (m k : ℕ) (hk : k < 2^m) : weight k ≤ m := by
  have h := weight_complement m k hk
  omega

/-- Factor out all trailing zero bits, simultaneously recording how
subtracting one changes the digit weight. -/
theorem weight_factor (k : ℕ) (hk : 0 < k) :
    ∃ e u : ℕ, k=2^e*(2*u+1) ∧ weight (k-1)+1=weight k+e := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨a, rfl | rfl⟩ := parity_split k
    · obtain ⟨e,u,he,hw⟩ := ih a (by omega) (by omega)
      refine ⟨e+1,u,?_,?_⟩
      · calc
          2*a = 2*(2^e*(2*u+1)) := congrArg (2*·) he
          _ = 2^(e+1)*(2*u+1) := by rw [pow_succ]; ring
      · rw [show 2*a-1=2*(a-1)+1 by omega, weight_odd, weight_even]
        omega
    · refine ⟨0,a,by simp,?_⟩
      rw [show 2*a+1-1=2*a by omega, weight_even, weight_odd]
      omega

/-- A carry bound with a one-unit shift. Proving the two variants together
avoids explicit bit strings or a count of carry locations. -/
theorem carry_bounds (m : ℕ) :
    (∀ a b : ℕ, a+b < 2^m →
      weight a + weight b ≤ m + weight (a+b)) ∧
    (∀ a b : ℕ, a+b+1 < 2^m →
      weight a + weight b + 2 ≤ m + weight (a+b+1)) := by
  induction m with
  | zero =>
    constructor
    · intro a b h
      norm_num at h
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      simp [ha,hb]
    · intro a b h
      norm_num at h
      omega
  | succ m ih =>
    constructor
    · intro a b h
      rw [pow_succ] at h
      obtain ⟨u, rfl | rfl⟩ := parity_split a <;>
        obtain ⟨v, rfl | rfl⟩ := parity_split b
      · rw [show 2*u+2*v=2*(u+v) by omega]
        simp only [weight_even]
        have hh := ih.1 u v (by omega)
        omega
      · rw [show 2*u+(2*v+1)=2*(u+v)+1 by omega]
        simp only [weight_even, weight_odd]
        have hh := ih.1 u v (by omega)
        omega
      · rw [show 2*u+1+2*v=2*(u+v)+1 by omega]
        simp only [weight_even, weight_odd]
        have hh := ih.1 u v (by omega)
        omega
      · rw [show 2*u+1+(2*v+1)=2*(u+v+1) by omega]
        simp only [weight_even, weight_odd]
        have hh := ih.2 u v (by omega)
        omega
    · intro a b h
      rw [pow_succ] at h
      obtain ⟨u, rfl | rfl⟩ := parity_split a <;>
        obtain ⟨v, rfl | rfl⟩ := parity_split b
      · rw [show 2*u+2*v+1=2*(u+v)+1 by omega]
        simp only [weight_even, weight_odd]
        have hh := ih.1 u v (by omega)
        omega
      · rw [show 2*u+(2*v+1)+1=2*(u+v+1) by omega]
        simp only [weight_even, weight_odd]
        have hh := ih.2 u v (by omega)
        omega
      · rw [show 2*u+1+2*v+1=2*(u+v+1) by omega]
        simp only [weight_even, weight_odd]
        have hh := ih.2 u v (by omega)
        omega
      · rw [show 2*u+1+(2*v+1)+1=2*(u+v+1)+1 by omega]
        simp only [weight_even, weight_odd]
        have hh := ih.2 u v (by omega)
        omega

theorem carry_strict (m a b : ℕ) (h : a+b+1 < 2^m) :
    weight a + weight b + 2 ≤ m + weight (a+b+1) :=
  (carry_bounds m).2 a b h

end QuadraticExteriorBinaryWeights
