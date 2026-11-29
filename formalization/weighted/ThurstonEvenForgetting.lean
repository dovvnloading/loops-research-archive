import Mathlib
import QuadraticEscape

/-!
# Exact loss-of-scale obstruction for the two-step quadratic pullback

A normalized marked configuration uses 0, 1, infinity as anchors.
The cyclic labels close at 2*m. Pullback is the actual finite polynomial
cover relation in these coordinates: the normalized quadratic is
(z ↦ (x.mark 2 - 1) * z^2 + 1).
No choice of inverse square-root branches is assumed in the algebra.
-/

namespace ThurstonEvenForgetting

/-- Linear and squared relative ratios together recover the two marks. -/
theorem two_ratios_recover_marks (a b A B : ℂ)
    (ha : a ≠ 1) (hB : B ≠ 1) (hab : a ≠ b)
    (hl : (A-1)*(b-1) = (a-1)*(B-1))
    (hs : (A^2-1)*(b^2-1) = (a^2-1)*(B^2-1)) :
    A = a ∧ B = b := by
  have hn : (a-1)*(B-1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hB)
  have hz : (a-1)*(B-1)*((A+1)*(b+1)-(a+1)*(B+1)) = 0 := by
    calc
      _ = (A-1)*(b-1)*((A+1)*(b+1)) -
          (a-1)*(B-1)*((a+1)*(B+1)) := by rw [hl]; ring
      _ = (A^2-1)*(b^2-1)-(a^2-1)*(B^2-1) := by ring
      _ = 0 := sub_eq_zero.mpr hs
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
  have hd : A+b = a+B := by linear_combination (hp - hl) / 2
  have hzero : (A-a)*(b-a) = 0 := by
    linear_combination hl + (1-a)*hd
  have hA : A = a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (Ne.symm hab)))
  exact ⟨hA, by linear_combination hA - hd⟩

/-- Scale recovery for two chains of normalized quadratic cover equations.
    c,C are the first cover coefficients; d,D are the second ones.
    The input equality records one even-coordinate ratio, the output equality
    records another. No differentiability, spectrum or contraction is used. -/
theorem two_covers_recover_scale
    (c C d D a b A B p q P Q : ℂ)
    (hc : c ≠ 0) (hC : C ≠ 0) (_hd : d ≠ 0) (_hD : D ≠ 0)
    (ha : a ≠ 1) (hB : B ≠ 1) (hab : a ≠ b)
    (hb : c*b^2+1 = 0) (hb' : C*B^2+1 = 0)
    (hin : (c*a^2+1)*(C+1) = (C*A^2+1)*(c+1))
    (hpa : d*p^2+1 = a) (hqb : d*q^2+1 = b)
    (hPA : D*P^2+1 = A) (hQB : D*Q^2+1 = B)
    (hout : Q*p = q*P) : c = C := by
  have hb1 : c*(b^2-1) = -(c+1) := by linear_combination hb
  have hB1 : C*(B^2-1) = -(C+1) := by linear_combination hb'
  have ha1 : c*(a^2-1) = (c*a^2+1)-(c+1) := by ring
  have hA1 : C*(A^2-1) = (C*A^2+1)-(C+1) := by ring
  have hs0 : (c*C)*((A^2-1)*(b^2-1)-(a^2-1)*(B^2-1)) = 0 := by
    calc
      _ = (C*(A^2-1))*(c*(b^2-1)) -
          (c*(a^2-1))*(C*(B^2-1)) := by ring
      _ = ((C*A^2+1)-(C+1))*(-(c+1)) -
          ((c*a^2+1)-(c+1))*(-(C+1)) := by rw [hA1, hb1, ha1, hB1]
      _ = 0 := by linear_combination hin
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hs0).resolve_left (mul_ne_zero hc hC))
  have hout2 : Q^2*p^2 = q^2*P^2 := by
    calc
      _ = (Q*p)^2 := by ring
      _ = (q*P)^2 := by rw [hout]
      _ = _ := by ring
  have hp : d*p^2 = a-1 := by linear_combination hpa
  have hq : d*q^2 = b-1 := by linear_combination hqb
  have hP : D*P^2 = A-1 := by linear_combination hPA
  have hQ : D*Q^2 = B-1 := by linear_combination hQB
  have hl2 : (D*P^2)*(d*q^2)-(d*p^2)*(D*Q^2) = 0 := by
    calc
      _ = (d*D)*(q^2*P^2-Q^2*p^2) := by ring
      _ = 0 := by rw [hout2]; ring
  -- Express the two cover equations in the output marks themselves.
  rw [hP, hq, hp, hQ] at hl2
  have hl := sub_eq_zero.mp hl2
  obtain ⟨_, hBeq⟩ := two_ratios_recover_marks a b A B ha hB hab hl hs
  rw [hBeq] at hb'
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hb
  have hzero : (c-C)*b^2 = 0 := by linear_combination hb - hb'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 hb0))

/-- The finite postcritical configuration, normalized at the critical point,
    the critical value and infinity (the latter is implicit). -/
structure Config (m : ℕ) where
  mark : ℕ → ℂ
  zero_mark : mark 0 = 0
  one_mark : mark 1 = 1
  closing_mark : mark (2*m) = 0
  distinct : ∀ {i j : ℕ}, i < 2*m → j < 2*m → i ≠ j → mark i ≠ mark j

/-- One pullback: x is the target marking and y the source marking.
    A normalized quadratic cover has precisely this coefficient because
    its critical value is 1 and its value at the marked point 1 is x.mark 2. -/
def Pullback {m : ℕ} (x y : Config m) : Prop :=
  ∀ i : ℕ, i < 2*m → (x.mark 2-1)*(y.mark i)^2+1 = x.mark (i+1)

/-- Equality of all retained even marks after normalizing by mark 2,
    in cross-multiplied form. Mark 2 is nonzero on the valid chart. -/
def SameEven {m : ℕ} (x X : Config m) : Prop :=
  ∀ j : ℕ, j < m → X.mark (2*j)*x.mark 2 = x.mark (2*j)*X.mark 2

/-- Exact all-branch obstruction: equality both before and after two
    pullbacks forces the previously forgotten absolute scale to agree. -/
theorem two_step_recovers_first_even {m : ℕ} (hm : 3 ≤ m)
    (x y z X Y Z : Config m)
    (hxy : Pullback x y) (hyz : Pullback y z)
    (hXY : Pullback X Y) (hYZ : Pullback Y Z)
    (hi : SameEven x X) (ho : SameEven z Z) :
    x.mark 2 = X.mark 2 := by
  have nc (w : Config m) : w.mark 2-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    have h := w.distinct (i := 2) (j := 1) (by omega) (by omega) (by omega)
    simpa only [w.one_mark] using h
  have h3 (w : Config m) : w.mark 3 ≠ 1 := by
    have h := w.distinct (i := 3) (j := 1) (by omega) (by omega) (by omega)
    simpa only [w.one_mark] using h
  have hl (w : Config m) : w.mark (2*m-1) ≠ 1 := by
    have h := w.distinct (i := 2*m-1) (j := 1) (by omega) (by omega) (by omega)
    simpa only [w.one_mark] using h
  have hab : y.mark 3 ≠ y.mark (2*m-1) :=
    y.distinct (by omega) (by omega) (by omega)
  have hlast : 2*m-1+1 = 2*m := by omega
  have hprev : 2*m-2+1 = 2*m-1 := by omega
  have heven : 2*(m-1) = 2*m-2 := by omega
  have hb := hxy (2*m-1) (by omega)
  have hB := hXY (2*m-1) (by omega)
  rw [hlast, x.closing_mark] at hb
  rw [hlast, X.closing_mark] at hB
  have ha := hxy 3 (by omega)
  have hA := hXY 3 (by omega)
  have hin : ((x.mark 2-1)*(y.mark 3)^2+1)*((X.mark 2-1)+1) =
      ((X.mark 2-1)*(Y.mark 3)^2+1)*((x.mark 2-1)+1) := by
    rw [ha, hA, sub_add_cancel, sub_add_cancel]
    exact (hi 2 (by omega)).symm
  have hp := hyz 2 (by omega)
  have hP := hYZ 2 (by omega)
  have hq := hyz (2*m-2) (by omega)
  have hQ := hYZ (2*m-2) (by omega)
  rw [hprev] at hq hQ
  have hout := ho (m-1) (by omega)
  rw [heven] at hout
  have h := two_covers_recover_scale
    (x.mark 2-1) (X.mark 2-1) (y.mark 2-1) (Y.mark 2-1)
    (y.mark 3) (y.mark (2*m-1)) (Y.mark 3) (Y.mark (2*m-1))
    (z.mark 2) (z.mark (2*m-2)) (Z.mark 2) (Z.mark (2*m-2))
    (nc x) (nc X) (nc y) (nc Y) (h3 y) (hl Y) hab hb hB hin hp hq hP hQ hout
  linear_combination h

/-- No two-step descent through the renormalized even marking on any
    pair of input configurations with the same even ratios but distinct scale. -/
theorem no_two_step_even_factor {m : ℕ} (hm : 3 ≤ m)
    (x y z X Y Z : Config m)
    (hxy : Pullback x y) (hyz : Pullback y z)
    (hXY : Pullback X Y) (hYZ : Pullback Y Z)
    (hi : SameEven x X) (hscale : x.mark 2 ≠ X.mark 2) :
    ¬ SameEven z Z := by
  intro ho
  exact hscale (two_step_recovers_first_even hm x y z X Y Z hxy hyz hXY hYZ hi ho)

/-- Nonidentity common rescaling of the even marks supplies such a pair.
    Validity and existence of the two pullback chains are explicit;
    the theorem holds for every choice of the lifts. -/
theorem rescaling_obstructs_descent {m : ℕ} (hm : 3 ≤ m)
    (x y z X Y Z : Config m) (t : ℂ) (ht : t ≠ 1)
    (hxy : Pullback x y) (hyz : Pullback y z)
    (hXY : Pullback X Y) (hYZ : Pullback Y Z)
    (hrescale : ∀ j : ℕ, j < m → X.mark (2*j) = t*x.mark (2*j)) :
    ¬ SameEven z Z := by
  have hs : X.mark 2 = t*x.mark 2 := hrescale 1 (by omega)
  have hi : SameEven x X := by
    intro j hj
    rw [hrescale j hj, hs]
    ring
  have hn : x.mark 2 ≠ 0 := by
    have h := x.distinct (i := 2) (j := 0) (by omega) (by omega) (by omega)
    simpa only [x.zero_mark] using h
  have hscale : x.mark 2 ≠ X.mark 2 := by
    intro he
    rw [hs] at he
    have hz : (t-1)*x.mark 2 = 0 := by linear_combination -he
    exact hn ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht))
  exact no_two_step_even_factor hm x y z X Y Z hxy hyz hXY hYZ hi hscale


/-- The actual normalized critical orbit of any center of exact even period
    is a fixed configuration of the cover relation. Distinctness of the
    first 2*m iterates expresses exact period. -/
theorem actual_center_fixed {m : ℕ} (hm : 3 ≤ m) (c : ℂ) (hc : c ≠ 0)
    (hperiod : QuadraticEscape.orbit c (2*m) 0 = 0)
    (hdistinct : ∀ {i j : ℕ}, i < 2*m → j < 2*m → i ≠ j →
      QuadraticEscape.orbit c i 0 ≠ QuadraticEscape.orbit c j 0) :
    ∃ x : Config m, (∀ i, x.mark i = QuadraticEscape.orbit c i 0 / c) ∧
      Pullback x x := by
  let x : Config m :=
    { mark := fun i => QuadraticEscape.orbit c i 0 / c
      zero_mark := by simp [QuadraticEscape.orbit]
      one_mark := by simp [QuadraticEscape.orbit, hc]
      closing_mark := by simp [hperiod]
      distinct := by
        intro i j hi hj hij he
        apply hdistinct hi hj hij
        field_simp [hc] at he
        exact he }
  have hcoef : x.mark 2-1 = c := by
    change QuadraticEscape.orbit c 2 0 / c - 1 = c
    simp only [QuadraticEscape.orbit, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add]
    field_simp [hc] <;> ring
  refine ⟨x, fun _ => rfl, ?_⟩
  intro i hi
  rw [hcoef]
  change c*(QuadraticEscape.orbit c i 0 / c)^2+1 =
    ((QuadraticEscape.orbit c i 0)^2+c)/c
  field_simp [hc] <;> ring

/-- No local two-step factor can exist along a full interval of rescalings
    of the even marks. The output would have to be constant on this path
    if it were a function of the normalized retained marks alone. -/
theorem no_local_even_descent {m : ℕ} (hm : 3 ≤ m)
    (x y z : Config m) (hxy : Pullback x y) (hyz : Pullback y z)
    (ε : ℝ) (hε : 0 < ε)
    (hfactor : ∀ t : ℝ, |t-1| < ε → ∃ X Y Z : Config m,
      (∀ j : ℕ, j < m → X.mark (2*j) = (t : ℂ)*x.mark (2*j)) ∧
      Pullback X Y ∧ Pullback Y Z ∧ SameEven z Z) : False := by
  let s : ℝ := 1+ε/2
  have hsnon : 0 ≤ s-1 := by dsimp [s]; linarith
  have hs : |s-1| < ε := by rw [abs_of_nonneg hsnon]; dsimp [s]; linarith
  have ht : (s : ℂ) ≠ 1 := by
    intro he
    have hre : s = 1 := by simpa using congrArg Complex.re he
    dsimp [s] at hre
    linarith
  obtain ⟨X, Y, Z, hsc, hXY, hYZ, ho⟩ := hfactor s hs
  exact rescaling_obstructs_descent hm x y z X Y Z (s : ℂ) ht
    hxy hyz hXY hYZ hsc ho


open Filter Topology

noncomputable section

/-- The retained coordinates of the smaller marking, with 0, mark 2 and
    infinity as its three anchors. -/
def retained {m : ℕ} (x : Config m) (j : Fin m) : ℂ :=
  x.mark (2*j.val) / x.mark 2

/-- Equality of the retained chart is exactly the cross-multiplied
    predicate, not an additional assumption about the marking. -/
theorem sameEven_iff_retained_eq {m : ℕ} (hm : 3 ≤ m) (x X : Config m) :
    SameEven x X ↔ retained x = retained X := by
  have hn (w : Config m) : w.mark 2 ≠ 0 := by
    have h := w.distinct (i := 2) (j := 0) (by omega) (by omega) (by omega)
    simpa only [w.zero_mark] using h
  constructor
  · intro h
    funext j
    exact (div_eq_div_iff (hn x) (hn X)).mpr (h j.val j.isLt).symm
  · intro h j hj
    have hh := congrFun h (⟨j,hj⟩ : Fin m)
    exact ((div_eq_div_iff (hn x) (hn X)).mp hh).symm

/-- Ordinary rescaling of the even labels, with the odd marks fixed. -/
def rescaledMarks {m : ℕ} (x : Config m) (t : ℝ) (i : ℕ) : ℂ :=
  if i % 2 = 0 then (t : ℂ)*x.mark i else x.mark i

theorem rescaledMarks_continuous {m : ℕ} (x : Config m) :
    Continuous (rescaledMarks x) := by
  apply continuous_pi
  intro i
  by_cases h : i % 2 = 0
  · simp only [rescaledMarks, if_pos h]
    first
    | fun_prop
    | simpa only [Pi.mul_apply] using
        (Complex.continuous_ofReal.mul (continuous_const : Continuous (fun _ : ℝ => x.mark i)))
  · simpa only [rescaledMarks, if_neg h] using
      (continuous_const : Continuous (fun _ : ℝ => x.mark i))

theorem rescaledMarks_one {m : ℕ} (x : Config m) :
    rescaledMarks x 1 = x.mark := by
  funext i
  by_cases h : i % 2 = 0 <;> simp [rescaledMarks, h]

/-- The finite conjunction of eventual properties, proved by induction. -/
theorem eventually_all_lt {α : Type*} {l : Filter α} (P : ℕ → α → Prop) (n : ℕ)
    (h : ∀ i < n, ∀ᶠ t in l, P i t) :
    ∀ᶠ t in l, ∀ i < n, P i t := by
  induction n with
  | zero =>
      exact Filter.Eventually.of_forall (by intro t i hi; omega)
  | succ n ih =>
      have h₁ := ih (fun i hi => h i (by omega))
      have h₂ := h n (by omega)
      filter_upwards [h₁, h₂] with t ht hn i hi
      by_cases he : i = n
      · simpa only [he] using hn
      · exact ht i (by omega)

/-- All marked inequalities persist near the original configuration.
    This verifies that the rescaling path is in the actual marked chart. -/
theorem rescaled_valid_eventually {m : ℕ} (x : Config m) :
    ∀ᶠ t in 𝓝 (1 : ℝ), ∃ X : Config m, X.mark = rescaledMarks x t := by
  have hp (i j : ℕ) (hi : i < 2*m) (hj : j < 2*m) :
      ∀ᶠ t in 𝓝 (1 : ℝ), i ≠ j →
        rescaledMarks x t i ≠ rescaledMarks x t j := by
    by_cases he : i = j
    · exact Filter.Eventually.of_forall (fun _ hne => (hne he).elim)
    · have hcont : Continuous (fun t : ℝ => rescaledMarks x t i - rescaledMarks x t j) :=
        ((continuous_apply i).comp (rescaledMarks_continuous x)).sub
          ((continuous_apply j).comp (rescaledMarks_continuous x))
      have hopen : IsOpen {t : ℝ | rescaledMarks x t i - rescaledMarks x t j ≠ 0} :=
        (isOpen_ne (x := (0 : ℂ))).preimage hcont
      have hn : rescaledMarks x 1 i - rescaledMarks x 1 j ≠ 0 := by
        rw [rescaledMarks_one]
        exact sub_ne_zero.mpr (x.distinct hi hj he)
      filter_upwards [hopen.mem_nhds hn] with t ht
      exact fun _ => sub_ne_zero.mp ht
  have hrow (i : ℕ) (hi : i < 2*m) :
      ∀ᶠ t in 𝓝 (1 : ℝ), ∀ j < 2*m, i ≠ j →
        rescaledMarks x t i ≠ rescaledMarks x t j :=
    eventually_all_lt (fun j t => i ≠ j → rescaledMarks x t i ≠ rescaledMarks x t j)
      (2*m) (fun j hj => hp i j hi hj)
  have hall := eventually_all_lt
    (fun i t => ∀ j < 2*m, i ≠ j → rescaledMarks x t i ≠ rescaledMarks x t j)
    (2*m) hrow
  filter_upwards [hall] with t ht
  refine ⟨{ mark := rescaledMarks x t
            zero_mark := by simp [rescaledMarks, x.zero_mark]
            one_mark := by simp [rescaledMarks, x.one_mark]
            closing_mark := by simp [rescaledMarks, x.closing_mark]
            distinct := by
              intro i j hi hj hij
              exact ht i hi j hj hij }, rfl⟩

/-- The fully local marked-chart endpoint. No function on the retained
    moduli coordinates can give the retained twice-pulled-back coordinates
    on an open neighborhood of a full marked configuration, even if the
    lift choices are allowed to vary arbitrarily with the input.
    The ambient product topology permits the finite chart as a cylinder
    neighborhood (only the first 2*m marks matter). -/
theorem no_factor_on_open_marked_chart {m : ℕ} (hm : 3 ≤ m)
    (x : Config m) (U : Set (ℕ → ℂ)) (hU : IsOpen U) (hx : x.mark ∈ U)
    (H : (Fin m → ℂ) → (Fin m → ℂ))
    (hfactor : ∀ X : Config m, X.mark ∈ U →
      ∃ Y Z : Config m, Pullback X Y ∧ Pullback Y Z ∧ retained Z = H (retained X)) :
    False := by
  obtain ⟨y,z,hxy,hyz,hz⟩ := hfactor x hx
  have hpath : ∀ᶠ t in 𝓝 (1 : ℝ), rescaledMarks x t ∈ U :=
    (hU.preimage (rescaledMarks_continuous x)).mem_nhds
      (by simpa only [Set.mem_preimage, rescaledMarks_one] using hx)
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ),
      ∃ X : Config m, X.mark = rescaledMarks x t ∧ X.mark ∈ U := by
    filter_upwards [rescaled_valid_eventually x, hpath] with t ht hmem
    obtain ⟨X,hX⟩ := ht
    exact ⟨X,hX, by rw [hX]; exact hmem⟩
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp hev
  apply no_local_even_descent hm x y z hxy hyz ε hε
  intro t ht
  have hdist : dist t (1 : ℝ) < ε := by simpa only [Real.dist_eq] using ht
  obtain ⟨X,hmark,hXU⟩ := hnear hdist
  obtain ⟨Y,Z,hXY,hYZ,hF⟩ := hfactor X hXU
  have hscale : ∀ j : ℕ, j < m → X.mark (2*j) = (t : ℂ)*x.mark (2*j) := by
    intro j hj
    rw [hmark]
    unfold rescaledMarks
    rw [if_pos (by omega : (2*j)%2 = 0)]
  have hs : X.mark 2 = (t : ℂ)*x.mark 2 := hscale 1 (by omega)
  have hi : SameEven x X := by
    intro j hj
    rw [hscale j hj, hs]
    ring
  have hFi := (sameEven_iff_retained_eq hm x X).mp hi
  have hFo : retained z = retained Z := by rw [hz, hF, hFi]
  exact ⟨X,Y,Z,hscale,hXY,hYZ,(sameEven_iff_retained_eq hm z Z).mpr hFo⟩

end

#print axioms no_factor_on_open_marked_chart
#print axioms rescaled_valid_eventually
#print axioms sameEven_iff_retained_eq
#print axioms actual_center_fixed
#print axioms no_local_even_descent
#print axioms two_ratios_recover_marks
#print axioms two_covers_recover_scale
#print axioms two_step_recovers_first_even
#print axioms no_two_step_even_factor
#print axioms rescaling_obstructs_descent

end ThurstonEvenForgetting
