import Mathlib
import DecorationCriticalCycle

/-!
# Uniform real slit-domain decoration certificate: arithmetic core

For c in [-1.7866,-1.7865], certify an invariant real third-return
interval, all-time critical bands, and a negative complex itinerary
strip obstruction. The analytic realization of the actual inverse
domains, root gap, and conformal charts is in NOTE.md. This module
does not construct the Böttcher coordinate.
-/

namespace RealDecorationSlitCertificate

open Set
noncomputable section

def iter (c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => (iter c n x)^2+c

theorem iter_add (c : ℝ) (m n : ℕ) (x : ℝ) :
    iter c (m+n) x = iter c n (iter c m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (iter c (m+n) x)^2+c = (iter c n (iter c m x))^2+c
    rw [ih]

theorem iter_complex_cast (c x : ℝ) (n : ℕ) :
    QuadraticEscape.orbit (c:ℂ) n (x:ℂ) = (iter c n x:ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (QuadraticEscape.orbit (c:ℂ) n (x:ℂ))^2+(c:ℂ) =
      ((iter c n x)^2+c:ℝ)
    rw [ih]
    push_cast <;> rfl

theorem square_pos_interval (x l u : ℝ) (hl0 : 0 ≤ l)
    (hl : l ≤ x) (hu : x ≤ u) : l^2 ≤ x^2 ∧ x^2 ≤ u^2 :=
  ⟨pow_le_pow_left₀ hl0 hl 2, pow_le_pow_left₀ (hl0.trans hl) hu 2⟩

theorem square_neg_interval (x l u : ℝ) (hu0 : u ≤ 0)
    (hl : l ≤ x) (hu : x ≤ u) : u^2 ≤ x^2 ∧ x^2 ≤ l^2 := by
  have h := square_pos_interval (-x) (-u) (-l) (neg_nonneg.mpr hu0)
    (neg_le_neg hu) (neg_le_neg hl)
  simpa only [neg_sq] using h

theorem square_abs_bound (x B : ℝ) (h : |x| ≤ B) : x^2 ≤ B^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ B+x by linarith)]

theorem abs_bound_of_square (x B : ℝ) (hB : 0 ≤ B) (h : x^2 ≤ B^2) :
    |x| ≤ B := by
  apply abs_le.mpr
  constructor
  · by_contra hn
    have hlt : x < -B := lt_of_not_ge hn
    have hp := mul_pos (show 0 < -x-B by linarith) (show 0 < -x+B by linarith)
    nlinarith only [hp,h]
  · by_contra hn
    have hlt : B < x := lt_of_not_ge hn
    have hp := mul_pos (sub_pos.mpr hlt) (show 0 < x+B by linarith)
    nlinarith only [hp,h]

/-- Outward rational enclosures valid on the entire parameter window. -/
theorem first_six (c : ℝ) (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000) :
    (-1786600/1000000 ≤ iter c 1 0 ∧ iter c 1 0 ≤ -1786500/1000000) ∧
    (1404982/1000000 ≤ iter c 2 0 ∧ iter c 2 0 ≤ 1405440/1000000) ∧
    (187374/1000000 ≤ iter c 3 0 ∧ iter c 3 0 ≤ 188762/1000000) ∧
    (-1751491/1000000 ≤ iter c 4 0 ∧ iter c 4 0 ≤ -1750868/1000000) ∧
    (1278938/1000000 ≤ iter c 5 0 ∧ iter c 5 0 ≤ 1281221/1000000) ∧
    (-150918/1000000 ≤ iter c 6 0 ∧ iter c 6 0 ≤ -144972/1000000) := by
  have h1 : -1786600/1000000 ≤ iter c 1 0 ∧ iter c 1 0 ≤ -1786500/1000000 := by
    have he : iter c 1 0 = c := by norm_num [iter]
    rw [he]
    constructor <;> linarith [hc.1,hc.2]
  have h2 : 1404982/1000000 ≤ iter c 2 0 ∧ iter c 2 0 ≤ 1405440/1000000 := by
    have hs := square_neg_interval (iter c 1 0) _ _ (by norm_num) h1.1 h1.2
    change 1404982/1000000 ≤ (iter c 1 0)^2+c ∧
      (iter c 1 0)^2+c ≤ 1405440/1000000
    constructor <;> linarith [hs.1,hs.2,hc.1,hc.2]
  have h3 : 187374/1000000 ≤ iter c 3 0 ∧ iter c 3 0 ≤ 188762/1000000 := by
    have hs := square_pos_interval (iter c 2 0) _ _ (by norm_num) h2.1 h2.2
    change 187374/1000000 ≤ (iter c 2 0)^2+c ∧
      (iter c 2 0)^2+c ≤ 188762/1000000
    constructor <;> linarith [hs.1,hs.2,hc.1,hc.2]
  have h4 : -1751491/1000000 ≤ iter c 4 0 ∧ iter c 4 0 ≤ -1750868/1000000 := by
    have hs := square_pos_interval (iter c 3 0) _ _ (by norm_num) h3.1 h3.2
    change -1751491/1000000 ≤ (iter c 3 0)^2+c ∧
      (iter c 3 0)^2+c ≤ -1750868/1000000
    constructor <;> linarith [hs.1,hs.2,hc.1,hc.2]
  have h5 : 1278938/1000000 ≤ iter c 5 0 ∧ iter c 5 0 ≤ 1281221/1000000 := by
    have hs := square_neg_interval (iter c 4 0) _ _ (by norm_num) h4.1 h4.2
    change 1278938/1000000 ≤ (iter c 4 0)^2+c ∧
      (iter c 4 0)^2+c ≤ 1281221/1000000
    constructor <;> linarith [hs.1,hs.2,hc.1,hc.2]
  have h6 : -150918/1000000 ≤ iter c 6 0 ∧ iter c 6 0 ≤ -144972/1000000 := by
    have hs := square_pos_interval (iter c 5 0) _ _ (by norm_num) h5.1 h5.2
    change -150918/1000000 ≤ (iter c 5 0)^2+c ∧
      (iter c 5 0)^2+c ≤ -144972/1000000
    constructor <;> linarith [hs.1,hs.2,hc.1,hc.2]
  exact ⟨h1,h2,h3,h4,h5,h6⟩

theorem phase_bands (c x : ℝ) (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hx : |x| ≤ 1/5) :
    (-9/5 ≤ iter c 1 x ∧ iter c 1 x ≤ -17/10) ∧
    (6/5 ≤ iter c 2 x ∧ iter c 2 x ≤ 3/2) := by
  have hs := square_abs_bound x (1/5) hx
  have h1 : -9/5 ≤ iter c 1 x ∧ iter c 1 x ≤ -174/100 := by
    change -9/5 ≤ x^2+c ∧ x^2+c ≤ -174/100
    constructor <;> linarith [sq_nonneg x,hs,hc.1,hc.2]
  -- Use the sharper actual lower bound c >= -1.7866.
  have hlo : -17866/10000 ≤ iter c 1 x := by
    change -17866/10000 ≤ x^2+c
    linarith [sq_nonneg x,hc.1]
  have hsq := square_neg_interval (iter c 1 x) _ _ (by norm_num) hlo h1.2
  have h2 : 6/5 ≤ iter c 2 x ∧ iter c 2 x ≤ 3/2 := by
    change 6/5 ≤ (iter c 1 x)^2+c ∧ (iter c 1 x)^2+c ≤ 3/2
    constructor <;> linarith [hsq.1,hsq.2,hc.1,hc.2]
  exact ⟨⟨h1.1,by linarith [h1.2]⟩,h2⟩

/-- The third return is antitone in the squared starting coordinate on
the central real interval. This does not use differentiability. -/
theorem third_order (c x y : ℝ) (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hx : |x| ≤ 1/5) (hy : |y| ≤ 1/5) (hxy : x^2 ≤ y^2) :
    iter c 3 y ≤ iter c 3 x := by
  have bx := phase_bands c x hc hx
  have bybounds := phase_bands c y hc hy
  have h1 : iter c 1 x ≤ iter c 1 y := by
    change x^2+c ≤ y^2+c
    linarith
  have hsq1 : (iter c 1 y)^2 ≤ (iter c 1 x)^2 :=
    (square_neg_interval (iter c 1 y) (iter c 1 x) (iter c 1 y)
      (by linarith [bybounds.1.2]) h1 le_rfl).2
  have h2 : iter c 2 y ≤ iter c 2 x := by
    change (iter c 1 y)^2+c ≤ (iter c 1 x)^2+c
    linarith
  have hsq2 := pow_le_pow_left₀ (show 0 ≤ iter c 2 y by linarith [bybounds.2.1]) h2 2
  change (iter c 2 y)^2+c ≤ (iter c 2 x)^2+c
  linarith

theorem third_return_trap (c : ℝ) (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000) :
    MapsTo (iter c 3) (Icc (iter c 6 0) (iter c 3 0))
      (Icc (iter c 6 0) (iter c 3 0)) := by
  obtain ⟨_,_,h3,_,_,h6⟩ := first_six c hc
  intro x hx
  have hx' : iter c 6 0 ≤ x ∧ x ≤ iter c 3 0 := hx
  have hxabs : |x| ≤ 1/5 := abs_le.mpr
    ⟨by linarith [hx'.1,h6.1],by linarith [hx'.2,h3.2]⟩
  have huabs : |iter c 3 0| ≤ 1/5 := abs_le.mpr
    ⟨by linarith [h3.1],by linarith [h3.2]⟩
  have hxu : |x| ≤ iter c 3 0 := abs_le.mpr
    ⟨by linarith [hx'.1,h6.1,h3.1],hx'.2⟩
  have hlo := third_order c x (iter c 3 0) hc hxabs huabs (square_abs_bound _ _ hxu)
  have hup := third_order c 0 x hc (by norm_num) hxabs (by simpa using sq_nonneg x)
  have he : iter c 6 0 = iter c 3 (iter c 3 0) := iter_add c 3 3 0
  exact ⟨by rw [he]; exact hlo,hup⟩

/-- All actual real critical iterates, not only the checked prefix,
remain in the three disjoint bounded bands. -/
theorem all_critical_bands (c : ℝ) (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (n : ℕ) :
    iter c n 0 ∈ Icc (-9/5:ℝ) (-17/10) ∨
      iter c n 0 ∈ Icc (-1/5:ℝ) (1/5) ∨
      iter c n 0 ∈ Icc (6/5:ℝ) (3/2) := by
  obtain ⟨_,_,h3,_,_,h6⟩ := first_six c hc
  have hblock (k : ℕ) : iter c (3*k) 0 ∈ Icc (iter c 6 0) (iter c 3 0) := by
    induction k with
    | zero =>
      change iter c 6 0 ≤ 0 ∧ 0 ≤ iter c 3 0
      constructor <;> linarith [h6.2,h3.1]
    | succ k ih =>
      rw [Nat.mul_succ,iter_add]
      exact third_return_trap c hc ih
  let k := n/3
  let j := n%3
  have hj : j < 3 := Nat.mod_lt _ (by norm_num)
  have hn : n = 3*k+j := by dsimp [k,j]; omega
  have hh := hblock k
  have habs : |iter c (3*k) 0| ≤ 1/5 := abs_le.mpr
    ⟨by linarith [hh.1,h6.1],by linarith [hh.2,h3.2]⟩
  have phases := phase_bands c (iter c (3*k) 0) hc habs
  rw [hn,iter_add]
  have hcases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hcases with h|h|h
  · rw [h]
    right
    left
    change (-1/5:ℝ) ≤ iter c (3*k) 0 ∧ iter c (3*k) 0 ≤ 1/5
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  · rw [h]
    exact Or.inl phases.1
  · rw [h]
    exact Or.inr (Or.inr phases.2)

/-- The arithmetic part of the actual critical-value avoidance:
the two kinds of real depth-two inverse ranges cannot meet a
critical orbit, even after an arbitrarily long clock. -/
theorem critical_avoids_depth_two_bands (c : ℝ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000) (n : ℕ) :
    ¬ ((3/10:ℝ) ≤ |iter c n 0| ∧ |iter c n 0| ≤ 49/50) := by
  rintro ⟨hl,hu⟩
  rcases all_critical_bands c hc n with h|h|h
  · have := (abs_le.mp hu).1
    linarith [h.2]
  · have ha : |iter c n 0| ≤ 1/5 :=
      abs_le.mpr ⟨by linarith [h.1], h.2⟩
    linarith
  · have := (abs_le.mp hu).2
    linarith [h.1]

theorem real_imag_step (c : ℝ) (z : ℂ) :
    (z^2+(c:ℂ)).re = z.re^2-z.im^2+c ∧
    (z^2+(c:ℂ)).im = 2*z.re*z.im := by
  constructor <;> simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im] <;> ring

theorem abs_step_mul (x y B D : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ D) :
    |2*x*y| ≤ 2*B*D := by
  have hm := mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [hm]

/-- Three negative real iterates after an initial negative point
cannot coexist with the stated horizontal and vertical bounds.
The recurrences are the exact real/imaginary quadratic equations. -/
theorem negative_itinerary_barrier (c x0 x1 x2 x3 y0 y1 y2 : ℝ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hx0 : x0 ≤ -23/20) (hy0 : |y0| ≤ 3/20)
    (hx1 : x1 < 0) (hx2 : x2 < 0) (hx3 : x3 < 0)
    (h1 : x1 = x0^2-y0^2+c) (h2 : x2 = x1^2-y1^2+c)
    (h3 : x3 = x2^2-y2^2+c)
    (hi1 : y1 = 2*x0*y0) (hi2 : y2 = 2*x1*y1) : False := by
  have hy0sq := square_abs_bound y0 _ hy0
  have hx0sq : (23/20:ℝ)^2 ≤ x0^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -x0-23/20 by linarith)
      (show 0 ≤ -x0+23/20 by linarith)]
  have hx0a : |x0| ≤ 27/20 :=
    abs_bound_of_square _ _ (by norm_num) (by linarith [h1,hx1,hy0sq,hc.1])
  have hx1l : -487/1000 ≤ x1 := by linarith [h1,hx0sq,hy0sq,hc.1]
  have hx1a : |x1| ≤ 487/1000 := abs_le.mpr ⟨by linarith [hx1l],by linarith⟩
  have hy1a : |y1| ≤ 405/1000 := by
    rw [hi1]
    have h := abs_step_mul x0 y0 _ _ hx0a hy0
    linarith
  have hy2a : |y2| ≤ 395/1000 := by
    rw [hi2]
    have h := abs_step_mul x1 y1 _ _ hx1a hy1a
    linarith
  have hx1sq := square_abs_bound x1 _ hx1a
  have hx2u : x2 ≤ -1549/1000 := by
    linarith [h2,hx1sq,sq_nonneg y1,hc.2]
  have hx2sq : (1549/1000:ℝ)^2 ≤ x2^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -x2-1549/1000 by linarith)
      (show 0 ≤ -x2+1549/1000 by linarith)]
  have hy2sq := square_abs_bound y2 _ hy2a
  linarith [h3,hx3,hx2sq,hy2sq,hc.1]

/-- Specialize the exact barrier to the genuine polynomial orbit. -/
theorem actual_negative_itinerary_barrier (c : ℝ) (z : ℂ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hx : z.re ≤ -23/20) (hy : |z.im| ≤ 3/20)
    (hneg : ∀ j : ℕ, j ≤ 3 → (QuadraticEscape.orbit (c:ℂ) j z).re < 0) :
    False := by
  have hrec (j : ℕ) :
      (QuadraticEscape.orbit (c:ℂ) (j+1) z).re =
        (QuadraticEscape.orbit (c:ℂ) j z).re^2 -
          (QuadraticEscape.orbit (c:ℂ) j z).im^2+c ∧
      (QuadraticEscape.orbit (c:ℂ) (j+1) z).im =
        2*(QuadraticEscape.orbit (c:ℂ) j z).re*
          (QuadraticEscape.orbit (c:ℂ) j z).im :=
    real_imag_step c (QuadraticEscape.orbit (c:ℂ) j z)
  exact negative_itinerary_barrier c z.re
    (QuadraticEscape.orbit (c:ℂ) 1 z).re
    (QuadraticEscape.orbit (c:ℂ) 2 z).re
    (QuadraticEscape.orbit (c:ℂ) 3 z).re z.im
    (QuadraticEscape.orbit (c:ℂ) 1 z).im
    (QuadraticEscape.orbit (c:ℂ) 2 z).im hc hx hy
    (hneg 1 (by norm_num)) (hneg 2 (by norm_num)) (hneg 3 le_rfl)
    (hrec 0).1 (hrec 1).1 (hrec 2).1 (hrec 0).2 (hrec 1).2

theorem exact_slit_constants :
    2*(647/648:ℝ)/(1+(647/648:ℝ)^2) = 838512/838513 ∧
    ((1/32:ℝ)/(((1+(647/648:ℝ))/(1-(647/648:ℝ)))^4))^2 =
      1/8099498027377293888400000000 := by norm_num

end
end RealDecorationSlitCertificate
