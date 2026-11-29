import ThurstonEvenForgetting

/-!
# No lossy refinement of the even-mark pullback chart

All configurations and cover equations are the same as in the merged
even-forgetting obstruction. Equality refers only to genuine cycle labels,
not to the unused natural-number indices outside the finite chart.
-/

namespace ThurstonLosslessFactor

open ThurstonEvenForgetting

/-- Equality of retained even marks in the original full normalization. -/
def SameAbsoluteEven {m : ℕ} (x X : Config m) : Prop :=
  ∀ j : ℕ, j < m → x.mark (2*j) = X.mark (2*j)

/-- Equality of the full finite marking (0 and infinity are anchors). -/
def SameMarking {m : ℕ} (x X : Config m) : Prop :=
  ∀ i : ℕ, i < 2*m → x.mark i = X.mark i

theorem mark_nonzero {m : ℕ} (x : Config m) {i : ℕ}
    (hi : i < 2*m) (hi0 : i ≠ 0) : x.mark i ≠ 0 := by
  have h := x.distinct hi (by omega : 0 < 2*m) hi0
  simpa only [x.zero_mark] using h

theorem coefficient_nonzero {m : ℕ} (hm : 3 ≤ m) (x : Config m) :
    x.mark 2-1 ≠ 0 := by
  apply sub_ne_zero.mpr
  have h := x.distinct (i := 2) (j := 1) (by omega) (by omega) (by omega)
  simpa only [x.one_mark] using h

/-- The previous scale theorem upgrades a normalized even coincidence to
    equality in the full normalization. -/
theorem absolute_even_of_scale {m : ℕ} (hm : 3 ≤ m) (x X : Config m)
    (h : SameEven x X) (hs : x.mark 2 = X.mark 2) :
    SameAbsoluteEven x X := by
  intro j hj
  have hh := h j hj
  rw [← hs] at hh
  have hz : (X.mark (2*j)-x.mark (2*j))*x.mark 2 = 0 := by
    linear_combination hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (mark_nonzero x (by omega) (by omega)))).symm

/-- Two distinct nonzero inputs disambiguate the coefficient of
    (a*w+1)^2. This removes the simultaneous square-root sign ambiguity. -/
theorem coefficient_from_two_squares (d D u v : ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hp : (d*u+1)^2 = (D*u+1)^2)
    (hq : (d*v+1)^2 = (D*v+1)^2) :
    d = D := by
  by_contra hne
  have hn : d-D ≠ 0 := sub_ne_zero.mpr hne
  have hp0 : (d-D)*u*((d+D)*u+2) = 0 := by linear_combination hp
  have hq0 : (d-D)*v*((d+D)*v+2) = 0 := by linear_combination hq
  have hp1 := (mul_eq_zero.mp hp0).resolve_left (mul_ne_zero hn hu)
  have hq1 := (mul_eq_zero.mp hq0).resolve_left (mul_ne_zero hn hv)
  have hzero : (d+D)*(u-v) = 0 := by linear_combination hp1 - hq1
  have hsum := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr huv)
  have htwo : (2 : ℂ) = 0 := by linear_combination hp1 - u*hsum
  norm_num at htwo

/-- Equality of the coefficient and target mark forces equality of squares
    of the corresponding lifted marks. No inverse branch is selected. -/
theorem lifted_square_eq {m : ℕ} (hm : 3 ≤ m)
    (x y X Y : Config m) (hxy : Pullback x y) (hXY : Pullback X Y)
    (hc : x.mark 2 = X.mark 2) {i : ℕ} (hi : i < 2*m)
    (ht : x.mark (i+1) = X.mark (i+1)) :
    (y.mark i)^2 = (Y.mark i)^2 := by
  have h1 := hxy i hi
  have h2 := hXY i hi
  rw [← hc, ← ht] at h2
  have hz : (x.mark 2-1)*((y.mark i)^2-(Y.mark i)^2) = 0 := by
    linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (coefficient_nonzero hm x))

/-- New algebraic ingredient: equal absolute even endpoints force the
    intermediate normalization coefficients to coincide, for all lifts. -/
theorem intermediate_scale_eq {m : ℕ} (hm : 3 ≤ m)
    (x y z X Y Z : Config m)
    (hxy : Pullback x y) (hyz : Pullback y z)
    (hXY : Pullback X Y) (hYZ : Pullback Y Z)
    (hi : SameAbsoluteEven x X) (ho : SameAbsoluteEven z Z) :
    y.mark 2 = Y.mark 2 := by
  have hc : x.mark 2 = X.mark 2 := hi 1 (by omega)
  have hp : (y.mark 3)^2 = (Y.mark 3)^2 :=
    lifted_square_eq hm x y X Y hxy hXY hc (i := 3) (by omega) (hi 2 (by omega))
  have hlast : 2*m-1+1 = 2*m := by omega
  have hq : (y.mark (2*m-1))^2 = (Y.mark (2*m-1))^2 :=
    lifted_square_eq hm x y X Y hxy hXY hc (i := 2*m-1) (by omega)
      (by rw [hlast, x.closing_mark, X.closing_mark])
  have hprev : 2*m-2+1 = 2*m-1 := by omega
  have heven : 2*(m-1) = 2*m-2 := by omega
  have hz2 : z.mark 2 = Z.mark 2 := ho 1 (by omega)
  have hzlast := ho (m-1) (by omega)
  rw [heven] at hzlast
  have h1 := hyz 2 (by omega)
  have h2 := hYZ 2 (by omega)
  have h3 := hyz (2*m-2) (by omega)
  have h4 := hYZ (2*m-2) (by omega)
  rw [hprev] at h3 h4
  rw [← hz2] at h2
  rw [← hzlast] at h4
  have hp' : ((y.mark 2-1)*(z.mark 2)^2+1)^2 =
      ((Y.mark 2-1)*(z.mark 2)^2+1)^2 := by rw [h1, h2]; exact hp
  have hq' : ((y.mark 2-1)*(z.mark (2*m-2))^2+1)^2 =
      ((Y.mark 2-1)*(z.mark (2*m-2))^2+1)^2 := by rw [h3, h4]; exact hq
  have hu : (z.mark 2)^2 ≠ 0 :=
    pow_ne_zero 2 (mark_nonzero z (by omega) (by omega))
  have hv : (z.mark (2*m-2))^2 ≠ 0 :=
    pow_ne_zero 2 (mark_nonzero z (by omega) (by omega))
  have huv : (z.mark 2)^2 ≠ (z.mark (2*m-2))^2 := by
    intro he
    rw [he] at h1
    exact (y.distinct (i := 3) (j := 2*m-1) (by omega) (by omega) (by omega))
      (h1.symm.trans h3)
  have h := coefficient_from_two_squares (y.mark 2-1) (Y.mark 2-1)
    ((z.mark 2)^2) ((z.mark (2*m-2))^2) hu hv huv hp' hq'
  linear_combination h

/-- Once both coefficients agree, equality of any output mark determines
    the input mark two labels later. This is a cover equation, not a
    relation between critical orbits of different parameters. -/
theorem recover_two_labels_later {m : ℕ}
    (x y z X Y Z : Config m)
    (hxy : Pullback x y) (hyz : Pullback y z)
    (hXY : Pullback X Y) (hYZ : Pullback Y Z)
    (hc : x.mark 2 = X.mark 2) (hd : y.mark 2 = Y.mark 2)
    {i : ℕ} (hi : i+1 < 2*m) (hz : z.mark i = Z.mark i) :
    x.mark (i+2) = X.mark (i+2) := by
  have h1 := hyz i (by omega)
  have h2 := hYZ i (by omega)
  rw [← hd, ← hz] at h2
  have hy : y.mark (i+1) = Y.mark (i+1) := h1.symm.trans h2
  have h3 := hxy (i+1) hi
  have h4 := hXY (i+1) hi
  rw [← hc, ← hy] at h4
  exact h3.symm.trans h4

/-- A pair of two-step chains, with one intermediate configuration at
    each step. The finite horizon is explicit: nothing beyond it is used. -/
def TwoStepChain {m : ℕ} (x y : ℕ → Config m) (N : ℕ) : Prop :=
  ∀ t : ℕ, t < N → Pullback (x t) (y t) ∧ Pullback (y t) (x (t+1))

/-- Equal normalized even words through time m determine the entire
    initial finite marking, irrespective of all intermediate lifts. -/
theorem even_word_recovers_full_marking {m : ℕ} (hm : 3 ≤ m)
    (x y X Y : ℕ → Config m)
    (hx : TwoStepChain x y m) (hX : TwoStepChain X Y m)
    (hobs : ∀ t : ℕ, t ≤ m → SameEven (x t) (X t)) :
    SameMarking (x 0) (X 0) := by
  have heven (t : ℕ) (ht : t < m) : SameAbsoluteEven (x t) (X t) := by
    obtain ⟨hxy,hyz⟩ := hx t ht
    obtain ⟨hXY,hYZ⟩ := hX t ht
    have hs := two_step_recovers_first_even hm (x t) (y t) (x (t+1))
      (X t) (Y t) (X (t+1)) hxy hyz hXY hYZ (hobs t (by omega)) (hobs (t+1) (by omega))
    exact absolute_even_of_scale hm _ _ (hobs t (by omega)) hs
  have hodd (j : ℕ) : ∀ t : ℕ, t+j < m →
      (x t).mark (2*j+1) = (X t).mark (2*j+1) := by
    induction j with
    | zero =>
        intro t ht
        simpa only [Nat.mul_zero, Nat.zero_add, (x t).one_mark, (X t).one_mark]
    | succ j ih =>
        intro t ht
        have ht1 : t+1 < m := by omega
        obtain ⟨hxy,hyz⟩ := hx t (by omega)
        obtain ⟨hXY,hYZ⟩ := hX t (by omega)
        have ha := heven t (by omega)
        have hb := heven (t+1) ht1
        have hc : (x t).mark 2 = (X t).mark 2 := ha 1 (by omega)
        have hd := intermediate_scale_eq hm (x t) (y t) (x (t+1))
          (X t) (Y t) (X (t+1)) hxy hyz hXY hYZ ha hb
        have hz := ih (t+1) (by omega)
        have hr := recover_two_labels_later (x t) (y t) (x (t+1))
          (X t) (Y t) (X (t+1)) hxy hyz hXY hYZ hc hd
          (i := 2*j+1) (by omega) hz
        rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
        exact hr
  intro i hi
  by_cases hp : i%2 = 0
  · have h := heven 0 (by omega) (i/2) (by omega)
    rwa [show 2*(i/2) = i by omega] at h
  · have h := hodd (i/2) 0 (by omega)
    rwa [show 2*(i/2)+1 = i by omega] at h

/-- The same conclusion in the genuine smaller normalized moduli chart. -/
theorem retained_word_recovers_full_marking {m : ℕ} (hm : 3 ≤ m)
    (x y X Y : ℕ → Config m)
    (hx : TwoStepChain x y m) (hX : TwoStepChain X Y m)
    (hobs : ∀ t : ℕ, t ≤ m → retained (x t) = retained (X t)) :
    SameMarking (x 0) (X 0) := by
  apply even_word_recovers_full_marking hm x y X Y hx hX
  intro t ht
  exact (sameEven_iff_retained_eq hm (x t) (X t)).mpr (hobs t ht)

/-- The obstruction to *all* lossy augmentations. A deterministic state
    update, with a readout of the retained moduli, cannot merge any two
    distinct finite markings admitting the required m-step histories.
    No regularity, coordinate choice or dimension of the state is imposed. -/
theorem equal_factor_states_force_same_marking {m : ℕ} (hm : 3 ≤ m)
    {S : Type*} (advance : S → S) (readout : S → (Fin m → ℂ))
    (x y X Y : ℕ → Config m) (s S' : ℕ → S)
    (hx : TwoStepChain x y m) (hX : TwoStepChain X Y m)
    (hs : ∀ t : ℕ, t < m → s (t+1) = advance (s t))
    (hS : ∀ t : ℕ, t < m → S' (t+1) = advance (S' t))
    (hr : ∀ t : ℕ, t ≤ m → retained (x t) = readout (s t))
    (hR : ∀ t : ℕ, t ≤ m → retained (X t) = readout (S' t))
    (hzero : s 0 = S' 0) :
    SameMarking (x 0) (X 0) := by
  have heq (t : ℕ) : t ≤ m → s t = S' t := by
    induction t with
    | zero => intro _; exact hzero
    | succ t ih =>
        intro ht
        rw [hs t (by omega), hS t (by omega), ih (by omega)]
  apply retained_word_recovers_full_marking hm x y X Y hx hX
  intro t ht
  rw [hr t ht, hR t ht, heq t ht]

#print axioms intermediate_scale_eq
#print axioms even_word_recovers_full_marking
#print axioms equal_factor_states_force_same_marking

end ThurstonLosslessFactor
