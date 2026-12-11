import PhaseLockedEscapeShells

/-!
# The positive-axis parabolic transit and tangent

An algebraic saturated transit clock gives the correct quadratic
parameter scale. A clipped monotone ramp counts reciprocal orbit
increments without rounding a hitting time or approximating a Fatou
coordinate. This yields a cubic parameter tangent on the actual
positive real radius-four contour, with explicit universal constants.
-/

namespace PhaseLockedEscapeRealTransit
open PhaseLockedEscapeShells
noncomputable section

def transitGauge (s x : ℝ) : ℝ := x/(s+|x|)

def clip (s x : ℝ) : ℝ := max (-s) (min s x)

def orbitIncrement (c : ℝ) (j : ℕ) : ℝ := realP (j+1) c-realP j c

theorem gauge_bounds (s x : ℝ) (hs : 0 < s) :
    -1 ≤ transitGauge s x ∧ transitGauge s x ≤ 1 := by
  have hp : 0 < s+|x| := by linarith [abs_nonneg x]
  unfold transitGauge
  exact ⟨(le_div_iff₀ hp).2 (by linarith [neg_le_abs x]),
    (div_le_iff₀ hp).2 (by linarith [le_abs_self x])⟩

/-- A bounded rational clock advances at least s/14 in every
parabolic step, including a step crossing zero. -/
theorem gauge_step (s x y : ℝ) (hs : 0 < s) (hs2 : s ≤ 2)
    (hx : |x| ≤ 4) (hy : y = x+x^2+s^2) :
    s/14 ≤ transitGauge s y-transitGauge s x := by
  let A := s+|x|
  let B := s+|y|
  let d := x^2+s^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hA : 0 < A := by dsimp [A]; linarith [abs_nonneg x]
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg y]
  have hxy : x ≤ y := by dsimp [d] at hd; linarith
  have hcross : 0 ≤ y*|x|-x*|y| := by
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0,abs_of_nonneg (hx0.trans hxy)]
      ring_nf
      exact le_rfl
    · by_cases hy0 : 0 ≤ y
      · rw [abs_of_neg (lt_of_not_ge hx0),abs_of_nonneg hy0]
        have hh := mul_nonneg (show 0 ≤ -x by linarith) hy0
        nlinarith only [hh]
      · rw [abs_of_neg (lt_of_not_ge hx0),abs_of_neg (lt_of_not_ge hy0)]
        ring_nf
        exact le_rfl
  have hiden : (transitGauge s y-transitGauge s x)*(A*B) =
      s*(y-x)+(y*|x|-x*|y|) := by
    dsimp [transitGauge,A,B]
    field_simp [show s+|x| ≠ 0 from hA.ne',show s+|y| ≠ 0 from hB.ne']
    <;> ring
  have habsy : |y| ≤ |x|+d := by
    have he : y=x+d := by dsimp [d]; linarith
    rw [he]
    exact (abs_add_le x d).trans_eq (by rw [abs_of_pos hd])
  have hsqabs : |x|^2=x^2 := sq_abs x
  have hdA : d ≤ A^2 := by
    dsimp [d,A]
    nlinarith only [hsqabs,mul_nonneg hs.le (abs_nonneg x)]
  have hA2 : A^2 ≤ 2*d := by
    dsimp [d,A]
    nlinarith only [hsqabs,sq_nonneg (s-|x|)]
  have hB2 : B ≤ A+A^2 := by dsimp [B,A] at *; linarith
  have hprod : A*B ≤ 14*d := by
    calc
      A*B ≤ A*(A+A^2) := mul_le_mul_of_nonneg_left hB2 hA.le
      _ = A^2*(1+A) := by ring
      _ ≤ (2*d)*(1+A) := mul_le_mul_of_nonneg_right hA2 (by linarith)
      _ ≤ (2*d)*7 := mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) (by positivity)
      _ = 14*d := by ring
  apply (mul_le_mul_iff_of_pos_right (mul_pos hA hB)).mp
  rw [hiden]
  have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ s/14 by positivity)
  have hdy : y-x=d := by dsimp [d]; linarith
  rw [hdy]
  linarith

theorem clip_eq_low (s x : ℝ) (hs : 0 ≤ s) (hx : x ≤ -s) :
    clip s x = -s := by
  unfold clip
  rw [min_eq_right (by linarith : x ≤ s),max_eq_left hx]

theorem clip_eq_high (s x : ℝ) (hs : 0 ≤ s) (hx : s ≤ x) :
    clip s x = s := by
  unfold clip
  rw [min_eq_left hx,max_eq_right (by linarith : -s ≤ s)]

theorem clip_mono_increment (s x y : ℝ) (hxy : x ≤ y) :
    0 ≤ clip s y-clip s x ∧ clip s y-clip s x ≤ y-x := by
  have hm : clip s x ≤ clip s y := max_le_max_left _ (min_le_min_left _ hxy)
  have hmin : min s y ≤ min s x+(y-x) := by
    by_cases hx : x ≤ s
    · rw [min_eq_right hx]
      linarith [min_le_right s y]
    · rw [min_eq_left (le_of_not_ge hx)]
      linarith [min_le_left s y]
  have hmax : clip s y ≤ clip s x+(y-x) := by
    unfold clip
    apply max_le
    · linarith [le_max_left (-s) (min s x)]
    · linarith [le_max_right (-s) (min s x)]
  exact ⟨by linarith,by linarith⟩

/-- Only steps that meet the parabolic core spend clipped-ramp mass.
Their entire increments are at most 5 s²; the weighted increment
is at most 25 s⁴. -/
theorem clipped_parabolic_step (s x y : ℝ) (hs : 0 < s) (hs8 : s ≤ 1/8)
    (hx : -1/4 ≤ x) (hy : y=x+x^2+s^2) :
    0 ≤ clip s y-clip s x ∧
    clip s y-clip s x ≤ 5*s^2 ∧
    (y-x)*(clip s y-clip s x) ≤ 25*s^4 := by
  have hxy : x ≤ y := by nlinarith [sq_nonneg x,sq_nonneg s]
  obtain ⟨hn,hinc⟩ := clip_mono_increment s x y hxy
  by_cases hz : clip s y-clip s x = 0
  · rw [hz]
    exact ⟨le_rfl,by positivity,by simp; positivity⟩
  have hclip : 0 < clip s y-clip s x := lt_of_le_of_ne hn (Ne.symm hz)
  have hxs : x < s := by
    by_contra hh
    have hh' : s ≤ x := le_of_not_gt hh
    have hyy := hh'.trans hxy
    rw [clip_eq_high s x hs.le hh',clip_eq_high s y hs.le hyy,sub_self] at hz
    exact hz rfl
  have hxlow : -2*s < x := by
    by_contra hh
    have hxx : x ≤ -2*s := le_of_not_gt hh
    have hm := mul_nonneg (show 0 ≤ -2*s-x by linarith) (show 0 ≤ 1-2*s+x by linarith)
    have hquad : x+x^2 ≤ -2*s+4*s^2 := by nlinarith only [hm]
    have hsprod := mul_nonneg hs.le (show 0 ≤ 1-5*s by linarith)
    have hys : y ≤ -s := by nlinarith only [hy,hquad,hsprod]
    have hxs' : x ≤ -s := by linarith
    rw [clip_eq_low s x hs.le hxs',clip_eq_low s y hs.le hys,sub_self] at hz
    exact hz rfl
  have hsq : x^2 ≤ 4*s^2 := by
    have hh := mul_nonneg (show 0 ≤ 2*s-x by linarith) (show 0 ≤ 2*s+x by linarith)
    nlinarith only [hh]
  have hdy : y-x ≤ 5*s^2 := by nlinarith only [hy,hsq]
  have hi : clip s y-clip s x ≤ 5*s^2 := hinc.trans hdy
  have hh := mul_le_mul hdy hi hn (by positivity : 0 ≤ 5*s^2)
  exact ⟨hn,hi,by nlinarith only [hh]⟩

theorem increment_formula (c : ℝ) (j : ℕ) :
    orbitIncrement c j = (realP j c-1/2)^2+c-1/4 := by
  unfold orbitIncrement
  rw [realP]
  ring

theorem increment_transport (c : ℝ) (j : ℕ) :
    orbitIncrement c (j+1) =
      (realP j c+realP (j+1) c)*orbitIncrement c j := by
  unfold orbitIncrement
  have h1 : realP (j+2) c=(realP (j+1) c)^2+c := rfl
  have h0 : realP (j+1) c=(realP j c)^2+c := rfl
  rw [h1]
  linear_combination -h0

theorem positive_orbit_increasing (c : ℝ) (hc : 1/4 < c) :
    StrictMono (fun j => realP j c) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := increment_formula c j
  unfold orbitIncrement at h
  nlinarith [sq_nonneg (realP j c-1/2)]

theorem realJ_positive (c : ℝ) (hc : 0 ≤ c) (j : ℕ) :
    0 < realJ j c := by
  induction j with
  | zero => norm_num [realJ]
  | succ j ih =>
    change 0 < 2*realP j c*realJ j c+1
    have h := realP_nonneg_of_nonneg c hc j
    positivity

theorem positive_axis_clock_upper (n : ℕ) (c s : ℝ)
    (hs : 0 < s) (he : c=1/4+s^2) (hfinal : realP n c=4) :
    (n:ℝ)*s ≤ 28 := by
  have hc : 1/4 < c := by nlinarith
  have hmono := positive_orbit_increasing c hc
  have hc4 : c ≤ 4 := by
    have hh := hmono.monotone (Nat.zero_le n)
    change c ≤ realP n c at hh
    linarith
  have hs2 : s ≤ 2 := by nlinarith
  have hrange (j : ℕ) (hj : j ≤ n) :
      1/4 ≤ realP j c ∧ realP j c ≤ 4 := by
    have hl := hmono.monotone (Nat.zero_le j)
    have hu := hmono.monotone hj
    change c ≤ realP j c at hl
    exact ⟨hc.le.trans hl,by linarith⟩
  have hclock (j : ℕ) (hj : j ≤ n) :
      (j:ℝ)*s/14 ≤ transitGauge s (realP j c-1/2)-transitGauge s (c-1/2) := by
    induction j with
    | zero => simp [realP]
    | succ j ih =>
      have hj' : j ≤ n := Nat.le_of_succ_le hj
      obtain ⟨hlo,hhi⟩ := hrange j hj'
      have habs : |realP j c-1/2| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
      have hid : realP (j+1) c-1/2 =
          (realP j c-1/2)+(realP j c-1/2)^2+s^2 := by
        rw [realP,he]
        ring
      have h := gauge_step s (realP j c-1/2) (realP (j+1) c-1/2) hs hs2 habs hid
      rw [Nat.cast_succ]
      linarith [ih hj']
  have h := hclock n le_rfl
  have ha := (gauge_bounds s (c-1/2) hs).1
  have hb := (gauge_bounds s (realP n c-1/2) hs).2
  linarith

theorem positive_axis_clock_lower (n : ℕ) (c s : ℝ)
    (hs : 0 < s) (hs8 : s ≤ 1/8) (he : c=1/4+s^2)
    (hfinal : realP n c=4) :
    2/5 ≤ (n:ℝ)*s := by
  have hc : 1/4 < c := by nlinarith
  have hmono := positive_orbit_increasing c hc
  have hstart : clip s (c-1/2) = -s := by
    apply clip_eq_low s _ hs.le
    have hh := mul_nonneg hs.le (show 0 ≤ 1/8-s by linarith)
    nlinarith only [he,hs8,hh]
  have hend : clip s (realP n c-1/2) = s := by
    rw [hfinal]
    exact clip_eq_high s _ hs.le (by linarith)
  have hclock (j : ℕ) (hj : j ≤ n) :
      clip s (realP j c-1/2)-clip s (c-1/2) ≤ 5*(j:ℝ)*s^2 := by
    induction j with
    | zero => simp [realP]
    | succ j ih =>
      have h0 := hmono.monotone (Nat.zero_le j)
      change c ≤ realP j c at h0
      have hid : realP (j+1) c-1/2 =
          (realP j c-1/2)+(realP j c-1/2)^2+s^2 := by rw [realP,he]; ring
      have hh := (clipped_parabolic_step s (realP j c-1/2) (realP (j+1) c-1/2)
        hs hs8 (by linarith) hid).2.1
      rw [Nat.cast_succ]
      linarith [ih (Nat.le_of_succ_le hj)]
  have hh := hclock n le_rfl
  rw [hstart,hend] at hh
  apply (mul_le_mul_iff_of_pos_right hs).mp
  nlinarith only [hh]

/-- The exact positive ratio from III.14, combined with the clipped
clock, gives cubic lower growth in the inverse bottleneck width. -/
theorem positive_axis_cubic_scaled_lower (n : ℕ) (c s : ℝ)
    (hs : 0 < s) (hs8 : s ≤ 1/8) (he : c=1/4+s^2)
    (hfinal : realP n c=4) :
    3/400 ≤ s^3*realJ n c := by
  have hc : 1/4 < c := by nlinarith
  have hmono := positive_orbit_increasing c hc
  let x := fun j => realP j c
  let d := orbitIncrement c
  let t := fun j => realJ j c
  let q := fun j => x j*t j/d j
  have hd (j : ℕ) : 0 < d j := by
    have hh := increment_formula c j
    change d j = (x j-1/2)^2+c-1/4 at hh
    nlinarith [sq_nonneg (x j-1/2)]
  have hx (j : ℕ) : 1/4 ≤ x j := by
    have hh := hmono.monotone (Nat.zero_le j)
    exact hc.le.trans hh
  have hxu (j : ℕ) (hj : j ≤ n) : x j ≤ 4 := by
    have hh := hmono.monotone hj
    exact hh.trans_eq hfinal
  have ht (j : ℕ) : 0 < t j := realJ_positive c (by linarith) j
  have hq (j : ℕ) : 0 ≤ q j := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (by linarith [hx j]) (ht j).le) (hd j).le
  have hstart : clip s (c-1/2) = -s := by
    apply clip_eq_low s _ hs.le
    have hh := mul_nonneg hs.le (show 0 ≤ 1/8-s by linarith)
    nlinarith only [he,hs8,hh]
  have hend : clip s (x n-1/2) = s := by
    change clip s (realP n c-1/2)=s
    rw [hfinal]
    exact clip_eq_high s _ hs.le (by linarith)
  have hmass (j : ℕ) (hj : j ≤ n) :
      clip s (x j-1/2)-clip s (c-1/2) ≤ 800*s^4*q j := by
    induction j with
    | zero =>
      change clip s (c-1/2)-clip s (c-1/2) ≤ 800*s^4*q 0
      rw [sub_self]
      exact mul_nonneg (by positivity : 0 ≤ 800*s^4) (hq 0)
    | succ j ih =>
      have hj' : j ≤ n := Nat.le_of_succ_le hj
      have hid : x (j+1)-1/2 = (x j-1/2)+(x j-1/2)^2+s^2 := by
        dsimp [x]
        rw [realP]
        nlinarith only [he]
      let z := clip s (x (j+1)-1/2)-clip s (x j-1/2)
      have hstep := clipped_parabolic_step s (x j-1/2) (x (j+1)-1/2)
        hs hs8 (by linarith [hx j]) hid
      have hz : 0 ≤ z := hstep.1
      have hdz : d j*z ≤ 25*s^4 := by
        have hh := hstep.2.2
        change (x (j+1)-1/2-(x j-1/2))*z ≤ 25*s^4 at hh
        have hident : x (j+1)-1/2-(x j-1/2)=d j := by
          dsimp [d,x,orbitIncrement]
          ring
        rwa [hident] at hh
      have hdt : d (j+1)=(x j+x (j+1))*d j := increment_transport c j
      have hd8 : d (j+1) ≤ 8*d j := by
        rw [hdt]
        exact mul_le_mul_of_nonneg_right (by linarith [hxu j hj',hxu (j+1) hj]) (hd j).le
      have hmassstep : z ≤ 800*s^4*(x (j+1)/d (j+1)) := by
        have hh := mul_le_mul_of_nonneg_right hd8 hz
        have hh' := mul_le_mul_of_nonneg_left (hx (j+1)) (show 0 ≤ 800*s^4 by positivity)
        have hi : z*d (j+1) ≤ 800*s^4*x (j+1) := by nlinarith only [hh,hdz,hh']
        calc
          z ≤ (800*s^4*x (j+1))/d (j+1) := (le_div_iff₀ (hd (j+1))).2 hi
          _ = 800*s^4*(x (j+1)/d (j+1)) := by rw [mul_div_assoc]
      have hr := positive_ratio_step (x j) (x (j+1)) (d j) (d (j+1)) (t j)
        (by linarith [hx j]) (hmono.monotone (Nat.le_succ j)) (hd j) (ht j).le hdt
      have hqstep : q j+x (j+1)/d (j+1) ≤ q (j+1) := by
        exact hr
      have hscale := mul_le_mul_of_nonneg_left hqstep (show 0 ≤ 800*s^4 by positivity)
      change clip s (x (j+1)-1/2)-clip s (c-1/2) ≤ 800*s^4*q (j+1)
      dsimp [z] at hmassstep
      linarith [ih hj',hmassstep,hscale]
  have hh := hmass n le_rfl
  rw [hstart,hend] at hh
  have hxn : x n=4 := hfinal
  have hdn : d n=12+c := by
    change realP (n+1) c-realP n c=_
    rw [realP,hfinal]
    ring
  have hbound : 12 ≤ d n := by linarith
  have hscaled : 2*s ≤ (3200*s^4*t n)/d n := by
    dsimp [q] at hh
    rw [hxn] at hh
    calc
      2*s ≤ 800*s^4*(4*t n/d n) := by linarith
      _ = (3200*s^4*t n)/d n := by ring
  have hh' := (le_div_iff₀ (hd n)).mp hscaled
  have hcancel : 2*d n ≤ 3200*s^3*t n := by
    apply (mul_le_mul_iff_of_pos_left hs).mp
    nlinarith only [hh']
  change 3/400 ≤ s^3*t n
  linarith

/-- Positive real axis: the small tangent cannot be a quadratic
bottleneck there. For every sufficiently deep actual positive contour
point it grows at least cubically. -/
theorem positive_axis_cubic_lower (n : ℕ) (c : ℝ)
    (hn : 224 ≤ n) (hc : 1/4 < c) (hfinal : realP n c=4) :
    (n:ℝ)^3/3000000 ≤ realJ n c := by
  let s := Real.sqrt (c-1/4)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsq : s^2=c-1/4 := Real.sq_sqrt (by linarith)
  have he : c=1/4+s^2 := by linarith
  have hclock := positive_axis_clock_upper n c s hs he hfinal
  have hnR : (224:ℝ) ≤ n := by exact_mod_cast hn
  have hs8 : s ≤ 1/8 := by
    have hh := mul_le_mul_of_nonneg_right hnR hs.le
    linarith
  have hscale := positive_axis_cubic_scaled_lower n c s hs hs8 he hfinal
  have hpos := realJ_positive c (by linarith) n
  have hp : ((n:ℝ)*s)^3 ≤ (28:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) hclock 3
  have h₁ := mul_le_mul_of_nonneg_right hp hpos.le
  have h₂ := mul_le_mul_of_nonneg_left hscale (show 0 ≤ (n:ℝ)^3 by positivity)
  norm_num at h₁
  nlinarith only [h₁,h₂,hpos.le]

/-- The negative real axis has uniform exponential parameter tangent
growth at the actual Chebyshev side of the parameter plane. -/
theorem negative_axis_exponential (c : ℝ) (hc : c ≤ -2) (n : ℕ) :
    realJ (n+1) c ≤ -(3:ℝ)^(n+1) := by
  have hP (j : ℕ) : 2 ≤ realP (j+1) c := by
    let e := -c-2
    have he : 0 ≤ e := by dsimp [e]; linarith
    have hstrong (j : ℕ) : 2+e ≤ realP (j+1) c := by
      induction j with
      | zero =>
        change 2+e ≤ c^2+c
        dsimp [e] at *
        nlinarith [sq_nonneg (c+2)]
      | succ j ih =>
        change 2+e ≤ (realP (j+1) c)^2+c
        have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 2+e) ih 2
        dsimp [e] at *
        nlinarith [sq_nonneg (c+2)]
    linarith [hstrong j]
  induction n with
  | zero => simp [realJ,realP]; linarith
  | succ n ih =>
    change 2*realP (n+1) c*realJ (n+1) c+1 ≤ -(3:ℝ)^(n+2)
    have hp : (1:ℝ) ≤ 3^(n+1) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)
    have ht : realJ (n+1) c ≤ -1 := by linarith
    have hmul := mul_le_mul_of_nonpos_right (hP n) (by linarith : realJ (n+1) c ≤ 0)
    have hnext : 2*realP (n+1) c*realJ (n+1) c+1 ≤ 3*realJ (n+1) c := by
      nlinarith only [hmul,ht]
    have hbound := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3)
    rw [show n+2=(n+1)+1 by omega,pow_succ]
    linarith

/-- An upper tangent estimate on the positive real orbit, with no
complex cancellation assumption. -/
theorem positive_axis_scaled_upper (c s : ℝ) (hs : 0 < s)
    (he : c=1/4+s^2) (j : ℕ) :
    s^2*realJ j c ≤ ((j:ℝ)+1)*orbitIncrement c j := by
  have hc : 1/4 < c := by nlinarith
  have hmono := positive_orbit_increasing c hc
  have hP (k : ℕ) : 0 ≤ realP k c := realP_nonneg_of_nonneg c (by linarith) k
  have hD (k : ℕ) : s^2 ≤ orbitIncrement c k := by
    rw [increment_formula]
    nlinarith [sq_nonneg (realP k c - 1/2)]
  induction j with
  | zero =>
    simp only [realJ,Nat.cast_zero,zero_add,mul_one,one_mul]
    exact hD 0
  | succ j ih =>
    have hdt := increment_transport c j
    have hxy := hmono.monotone (Nat.le_succ j)
    have hdnon : 0 ≤ orbitIncrement c j := (sq_nonneg s).trans (hD j)
    have ht : 0 ≤ 2*realP j c := by linarith [hP j]
    have hcoeff : 2*realP j c*orbitIncrement c j ≤ orbitIncrement c (j+1) := by
      rw [hdt]
      exact mul_le_mul_of_nonneg_right (by linarith) hdnon
    have ha := mul_le_mul_of_nonneg_left ih ht
    have hb := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (j:ℝ)+1)
    have hz := hD (j+1)
    rw [Nat.cast_succ]
    change s^2*(2*realP j c*realJ j c+1) ≤ ((j:ℝ)+1+1)*orbitIncrement c (j+1)
    nlinarith only [ha,hb,hz]

/-- Matching quadratic approach bounds for the actual positive
radius-four contour parameter. -/
theorem positive_axis_quadratic_scale (n : ℕ) (c : ℝ)
    (hn : 224 ≤ n) (hc : 1/4 < c) (hfinal : realP n c=4) :
    4/25 ≤ (n:ℝ)^2*(c-1/4) ∧ (n:ℝ)^2*(c-1/4) ≤ 784 := by
  let s := Real.sqrt (c-1/4)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsq : s^2=c-1/4 := Real.sq_sqrt (by linarith)
  have he : c=1/4+s^2 := by linarith
  have hclock := positive_axis_clock_upper n c s hs he hfinal
  have hnR : (224:ℝ) ≤ n := by exact_mod_cast hn
  have hs8 : s ≤ 1/8 := by
    have hh := mul_le_mul_of_nonneg_right hnR hs.le
    linarith
  have hlo := positive_axis_clock_lower n c s hs hs8 he hfinal
  have hhi2 := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)*s) hclock 2
  have hlo2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) hlo 2
  constructor <;> rw [← hsq] <;> nlinarith only [hhi2,hlo2]

/-- Matching cubic upper bound at the positive real contour point. -/
theorem positive_axis_cubic_upper (n : ℕ) (c : ℝ)
    (hn : 224 ≤ n) (hc : 1/4 < c) (hfinal : realP n c=4) :
    realJ n c ≤ 200*(n:ℝ)^3 := by
  let s := Real.sqrt (c-1/4)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsq : s^2=c-1/4 := Real.sq_sqrt (by linarith)
  have he : c=1/4+s^2 := by linarith
  have hclock := positive_axis_clock_upper n c s hs he hfinal
  have hnR : (224:ℝ) ≤ n := by exact_mod_cast hn
  have hs8 : s ≤ 1/8 := by
    have hh := mul_le_mul_of_nonneg_right hnR hs.le
    linarith
  have hlow := positive_axis_clock_lower n c s hs hs8 he hfinal
  have hscaled := positive_axis_scaled_upper c s hs he n
  have hd : orbitIncrement c n=12+c := by
    unfold orbitIncrement
    rw [realP,hfinal]
    ring
  have hcl : c ≤ 4 := by
    have hh := (positive_orbit_increasing c hc).monotone (Nat.zero_le n)
    change c ≤ realP n c at hh
    linarith
  have hbound : s^2*realJ n c ≤ 16*((n:ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_left (show orbitIncrement c n ≤ 16 by linarith) (by positivity : 0 ≤ (n:ℝ)+1)
    nlinarith only [hscaled,hh]
  have hJ := realJ_positive c (by linarith) n
  have hsqlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) hlow 2
  have h₁ := mul_le_mul_of_nonneg_right hsqlo hJ.le
  have h₂ := mul_le_mul_of_nonneg_left hbound (show 0 ≤ (n:ℝ)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show (n:ℝ)+1 ≤ 2*(n:ℝ) by linarith) (show 0 ≤ (n:ℝ)^2 by positivity)
  nlinarith only [h₁,h₂,h₃]


end
end PhaseLockedEscapeRealTransit
