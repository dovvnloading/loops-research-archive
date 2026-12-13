import ClockExteriorApproximation
import QuadraticEscape
import ChebyshevFibers

/-!
# Relocating the singular seed away from the filled Julia set

The far-exterior deception does not require an actual pole on K_c.
Move the singular seed from zero to a small escaping point. Every
possible pole of the resulting rational recursion is a preimage of
that escaping point, hence outside K_c. The ordinary exterior error
changes by at most ten times the displacement, uniformly in depth.
-/

namespace ClockExteriorApproximation

open Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 4000000

def shifted (c d a : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n+1, z => (c-d+shifted c d a n (z^2+c)-(shifted c d a n z)^2)/(2*(z-a))

def shiftedChart (c d a : ℂ) (n : ℕ) (z : ℂ) : ℂ := z+shifted c d a n z

def shiftedResidual (c d a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  shiftedChart c d a n (z^2+c)-(shiftedChart c d a n z)^2-d

theorem shifted_den_bound (a z : ℂ) (ha : ‖a‖≤1) (hz : 8≤‖z‖) :
    14≤‖(2:ℂ)*(z-a)‖ := by
  have h : ‖z‖≤‖z-a‖+‖a‖ := calc
    _ = ‖z-a+a‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
  rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  linarith

theorem shifted_bound (c d a : ℂ) (hc : ‖c‖≤3) (hd : ‖d‖≤3) (ha : ‖a‖≤1)
    (n : ℕ) (z : ℂ) (hz : 8≤‖z‖) : ‖shifted c d a n z‖≤1 := by
  induction n generalizing z with
  | zero => simp [shifted]
  | succ n ih =>
    have h1 := ih z hz
    have h2 := ih (z^2+c) (exterior_invariant c z hc hz)
    have hsq : ‖(shifted c d a n z)^2‖≤1 := by
      rw [norm_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1)
        (show 0≤1+‖shifted c d a n z‖ by positivity)]
    have ht : ‖c-d+shifted c d a n (z^2+c)-(shifted c d a n z)^2‖≤8 := calc
      _ ≤ ‖c-d+shifted c d a n (z^2+c)‖+‖(shifted c d a n z)^2‖ := norm_sub_le _ _
      _ ≤ (‖c-d‖+‖shifted c d a n (z^2+c)‖)+‖(shifted c d a n z)^2‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 8 := by linarith [norm_sub_le c d]
    have hden := shifted_den_bound a z ha hz
    change ‖(c-d+shifted c d a n (z^2+c)-(shifted c d a n z)^2)/(2*(z-a))‖≤1
    rw [norm_div]
    exact (div_le_iff₀ (by linarith : 0<‖(2:ℂ)*(z-a)‖)).mpr (by linarith)

def displacement (c d a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  shifted c d a n z-correction c d n z

theorem displacement_identity (c d a : ℂ) (n : ℕ) (z : ℂ)
    (hz : z≠0) (hza : z-a≠0) :
    2*(z-a)*displacement c d a (n+1) z=
      displacement c d a n (z^2+c)-
        (shifted c d a n z+correction c d n z)*displacement c d a n z+
        2*a*correction c d (n+1) z := by
  have hv : 2*(z-a)*shifted c d a (n+1) z=
      c-d+shifted c d a n (z^2+c)-(shifted c d a n z)^2 := by
    change 2*(z-a)*((c-d+shifted c d a n (z^2+c)-(shifted c d a n z)^2)/(2*(z-a)))=_
    field_simp [hza]
  have hu : 2*z*correction c d (n+1) z=
      c-d+correction c d n (z^2+c)-(correction c d n z)^2 := by
    change 2*z*((c-d+correction c d n (z^2+c)-(correction c d n z)^2)/(2*z))=_
    field_simp [hz]
  unfold displacement
  linear_combination hv-hu

/-- Both ordinary and scaled displacement bounds are uniform in n.
The scaled estimate is essential because the exterior is unbounded. -/
theorem displacement_bound (c d a : ℂ) (hc : ‖c‖≤3) (hd : ‖d‖≤3) (ha : ‖a‖≤1)
    (n : ℕ) (z : ℂ) (hz : 8≤‖z‖) :
    ‖displacement c d a n z‖≤‖a‖ ∧
      ‖2*z*displacement c d a n z‖≤7*‖a‖ := by
  induction n generalizing z with
  | zero => simp [displacement,shifted,correction]
  | succ n ih =>
    have hz0 : z≠0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
    have hden := shifted_den_bound a z ha hz
    have hza : z-a≠0 := by intro he; rw [he,mul_zero,norm_zero] at hden; norm_num at hden
    have h1 := (ih z hz).1
    have h2 := (ih (z^2+c) (exterior_invariant c z hc hz)).1
    have hs : ‖shifted c d a n z+correction c d n z‖≤2 := by
      linarith [norm_add_le (shifted c d a n z) (correction c d n z),
        shifted_bound c d a hc hd ha n z hz,correction_bound c d hc hd n z hz]
    have hprod : ‖(shifted c d a n z+correction c d n z)*displacement c d a n z‖≤2*‖a‖ := by
      rw [norm_mul]
      exact mul_le_mul hs h1 (norm_nonneg _) (by norm_num)
    have hterm : ‖(2:ℂ)*a*correction c d (n+1) z‖≤2*‖a‖ := by
      rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
      simpa using mul_le_mul_of_nonneg_left (correction_bound c d hc hd (n+1) z hz)
        (show 0≤2*‖a‖ by positivity)
    have ht : ‖2*(z-a)*displacement c d a (n+1) z‖≤5*‖a‖ := by
      rw [displacement_identity c d a n z hz0 hza]
      linarith [norm_add_le
        (displacement c d a n (z^2+c)-
          (shifted c d a n z+correction c d n z)*displacement c d a n z)
        (2*a*correction c d (n+1) z),
        norm_sub_le (displacement c d a n (z^2+c))
          ((shifted c d a n z+correction c d n z)*displacement c d a n z)]
    have hsmall : ‖displacement c d a (n+1) z‖≤‖a‖ := by
      have hmul := mul_le_mul_of_nonneg_right hden
        (norm_nonneg (displacement c d a (n+1) z))
      rw [norm_mul] at ht
      linarith [norm_nonneg a]
    refine ⟨hsmall,?_⟩
    have hterm' : ‖(2:ℂ)*a*displacement c d a (n+1) z‖≤2*‖a‖ := by
      rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
      simpa using mul_le_mul_of_nonneg_left (hsmall.trans ha)
        (show 0≤2*‖a‖ by positivity)
    have he : 2*z*displacement c d a (n+1) z=
        2*(z-a)*displacement c d a (n+1) z+
          2*a*displacement c d a (n+1) z := by ring
    rw [he]
    linarith [norm_add_le (2*(z-a)*displacement c d a (n+1) z)
      (2*a*displacement c d a (n+1) z)]

theorem shifted_error (c d a : ℂ) (hc : ‖c‖≤3) (hd : ‖d‖≤3) (ha : ‖a‖≤1)
    (n : ℕ) (z : ℂ) (hz : 8≤‖z‖) :
    ‖shiftedResidual c d a n z‖≤8*(3/16:ℝ)^n+10*‖a‖ := by
  obtain ⟨h1,h2⟩ := displacement_bound c d a hc hd ha n z hz
  have h3 := (displacement_bound c d a hc hd ha n (z^2+c)
    (exterior_invariant c z hc hz)).1
  have hs : ‖shifted c d a n z+correction c d n z‖≤2 := by
    linarith [norm_add_le (shifted c d a n z) (correction c d n z),
      shifted_bound c d a hc hd ha n z hz,correction_bound c d hc hd n z hz]
  have hprod : ‖(shifted c d a n z+correction c d n z)*displacement c d a n z‖≤2*‖a‖ := by
    rw [norm_mul]
    exact mul_le_mul hs h1 (norm_nonneg _) (by norm_num)
  have he : shiftedResidual c d a n z=
      residual c d n z+displacement c d a n (z^2+c)-
        2*z*displacement c d a n z-
        (shifted c d a n z+correction c d n z)*displacement c d a n z := by
    unfold shiftedResidual shiftedChart residual chart displacement
    ring
  rw [he]
  linarith [uniform_error c d hc hd n z hz,
    norm_add_le (residual c d n z) (displacement c d a n (z^2+c)),
    norm_sub_le (residual c d n z+displacement c d a n (z^2+c))
      (2*z*displacement c d a n z),
    norm_sub_le (residual c d n z+displacement c d a n (z^2+c)-
      2*z*displacement c d a n z)
      ((shifted c d a n z+correction c d n z)*displacement c d a n z)]

theorem shifted_anchor (c d a : ℂ) (hc : ‖c‖≤3) (hd : ‖d‖≤3) (ha : ‖a‖≤1)
    (n : ℕ) : 2≤‖shiftedChart c d a n 12-shiftedChart c d a n 8‖ := by
  have he : (12:ℂ)-8 =
      (shiftedChart c d a n 12-shiftedChart c d a n 8)-
        (shifted c d a n 12-shifted c d a n 8) := by unfold shiftedChart; ring
  have ht := norm_sub_le (shiftedChart c d a n 12-shiftedChart c d a n 8)
    (shifted c d a n 12-shifted c d a n 8)
  rw [← he] at ht
  norm_num at ht
  linarith [norm_sub_le (shifted c d a n 12) (shifted c d a n 8),
    shifted_bound c d a hc hd ha n 12 (by norm_num),
    shifted_bound c d a hc hd ha n 8 (by norm_num)]

def shiftPair (c d a : ℂ) : ℕ → Poly × Poly
  | 0 => (0,1)
  | n+1 =>
    let A := (shiftPair c d a n).1
    let B := (shiftPair c d a n).2
    let Q := B.comp (sourcePoly c)
    (C (c-d)*Q*B^2+(A.comp (sourcePoly c))*B^2-A^2*Q,
      C 2*(X-C a)*Q*B^2)

def shiftNum (c d a : ℂ) (n : ℕ) : Poly :=
  X*(shiftPair c d a n).2+(shiftPair c d a n).1

def shiftDen (c d a : ℂ) (n : ℕ) : Poly := (shiftPair c d a n).2

theorem shiftPair_degree (c d a : ℂ) (n : ℕ) :
    (shiftPair c d a n).1.natDegree ≤ degreeCap n ∧
    (shiftPair c d a n).2.natDegree ≤ degreeCap n := by
  induction n with
  | zero => simp [shiftPair,degreeCap]
  | succ n ih =>
    let A := (shiftPair c d a n).1
    let B := (shiftPair c d a n).2
    let Q := B.comp (sourcePoly c)
    let T := degreeCap n
    have ha : A.natDegree ≤ T := ih.1
    have hb : B.natDegree ≤ T := ih.2
    have hq : Q.natDegree ≤ 2*T := by
      dsimp [Q]
      rw [natDegree_comp,source_degree]
      omega
    have hac : (A.comp (sourcePoly c)).natDegree ≤ 2*T := by
      rw [natDegree_comp,source_degree]
      omega
    have hB2 : (B^2).natDegree ≤ 2*T := by rw [natDegree_pow]; omega
    have hA2 : (A^2).natDegree ≤ 2*T := by rw [natDegree_pow]; omega
    have hCQ : (C (c-d)*Q).natDegree ≤ 2*T := by
      have h := natDegree_mul_le (p:=C (c-d)) (q:=Q)
      rw [natDegree_C] at h
      omega
    have hleft : (C (c-d)*Q*B^2).natDegree ≤ 4*T :=
      natDegree_mul_le.trans (by omega)
    have hmid : ((A.comp (sourcePoly c))*B^2).natDegree ≤ 4*T :=
      natDegree_mul_le.trans (by omega)
    have hright : (A^2*Q).natDegree ≤ 4*T :=
      natDegree_mul_le.trans (by omega)
    have hsum : (C (c-d)*Q*B^2+(A.comp (sourcePoly c))*B^2).natDegree ≤ 4*T :=
      (natDegree_add_le _ _).trans (max_le hleft hmid)
    have hCX : (C (2:ℂ)*(X-C a)).natDegree ≤ 1 := by
      have h := natDegree_mul_le (p:=C (2:ℂ)) (q:=(X-C a:Poly))
      simpa [natDegree_X_sub_C] using h
    have hCXQ : (C (2:ℂ)*(X-C a)*Q).natDegree ≤ 2*T+1 :=
      natDegree_mul_le.trans (by omega)
    change (C (c-d)*Q*B^2+(A.comp (sourcePoly c))*B^2-A^2*Q).natDegree ≤ 4*T+1 ∧
      (C 2*(X-C a)*Q*B^2).natDegree ≤ 4*T+1
    exact ⟨(natDegree_sub_le _ _).trans (max_le (by omega) (by omega)),
      natDegree_mul_le.trans (by omega)⟩


theorem shift_chart_degree (c d a : ℂ) (n : ℕ) :
    max (shiftNum c d a n).natDegree (shiftDen c d a n).natDegree ≤ 4^n := by
  obtain ⟨ha,hb⟩ := shiftPair_degree c d a n
  have hcap := cap_bound n
  apply max_le
  · unfold shiftNum
    apply (natDegree_add_le _ _).trans
    apply max_le
    · have h := natDegree_mul_le (p:=(X:Poly)) (q:=(shiftPair c d a n).2)
      rw [natDegree_X] at h
      omega
    · omega
  · unfold shiftDen
    omega


def Avoid (c a z : ℂ) : Prop := ∀ n : ℕ, QuadraticEscape.orbit c n z≠a

theorem filled_avoids_escaping_seed (c a z : ℂ)
    (ha : 0<QuadraticEscape.escape c a) (hz : QuadraticEscape.escape c z=0) :
    Avoid c a z := by
  intro n he
  have hh := QuadraticEscape.escape_iterate c z n
  rw [he,hz,mul_zero] at hh
  linarith

theorem avoid_forward (c a z : ℂ) (h : Avoid c a z) : Avoid c a (z^2+c) := by
  intro n
  rw [QuadraticEscape.orbit_shift]
  exact h (n+1)

/-- Exact raw representation on the complement of the backwards orbit
of the moved seed; no pole can occur on K_c for an escaping seed. -/
theorem shiftPair_eval (c d a : ℂ) (n : ℕ) (z : ℂ) (hz : Avoid c a z) :
    (shiftPair c d a n).2.eval z≠0 ∧
    (shiftPair c d a n).1.eval z/(shiftPair c d a n).2.eval z=shifted c d a n z := by
  induction n generalizing z with
  | zero => simp [shiftPair,shifted]
  | succ n ih =>
    obtain ⟨hb,he⟩ := ih z hz
    obtain ⟨hbf,hef⟩ := ih (z^2+c) (avoid_forward c a z hz)
    have hza : z-a≠0 := sub_ne_zero.mpr (hz 0)
    let A := (shiftPair c d a n).1.eval z
    let B := (shiftPair c d a n).2.eval z
    let Af := (shiftPair c d a n).1.eval (z^2+c)
    let Bf := (shiftPair c d a n).2.eval (z^2+c)
    simp only [shiftPair,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_comp,sourcePoly]
    change 2*(z-a)*Bf*B^2≠0 ∧
      ((c-d)*Bf*B^2+Af*B^2-A^2*Bf)/(2*(z-a)*Bf*B^2)=shifted c d a (n+1) z
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hza) hbf)
      (pow_ne_zero 2 hb),?_⟩
    change _=(c-d+shifted c d a n (z^2+c)-(shifted c d a n z)^2)/(2*(z-a))
    rw [←he,←hef]
    change _=(c-d+Af/Bf-(A/B)^2)/(2*(z-a))
    field_simp [show B≠0 from hb,show Bf≠0 from hbf,hza] <;> ring

theorem shift_chart_eval (c d a : ℂ) (n : ℕ) (z : ℂ) (hz : Avoid c a z) :
    (shiftDen c d a n).eval z≠0 ∧
      (shiftNum c d a n).eval z/(shiftDen c d a n).eval z=shiftedChart c d a n z := by
  obtain ⟨hb,he⟩ := shiftPair_eval c d a n z hz
  refine ⟨hb,?_⟩
  simp only [shiftNum,shiftDen,eval_add,eval_mul,eval_X,shiftedChart]
  rw [←he]
  field_simp [hb] <;> ring

theorem shift_filled_pole_free (c d a : ℂ) (ha : 0<QuadraticEscape.escape c a)
    (n : ℕ) (z : ℂ) (hz : QuadraticEscape.escape c z=0) :
    (shiftDen c d a n).eval z≠0 :=
  (shift_chart_eval c d a n z (filled_avoids_escaping_seed c a z ha hz)).1

theorem exterior_avoids_small_seed (c a z : ℂ) (hc : ‖c‖≤3) (ha : ‖a‖≤1)
    (hz : 8≤‖z‖) : Avoid c a z := by
  have h (n : ℕ) : 8≤‖QuadraticEscape.orbit c n z‖ := by
    induction n with
    | zero => exact hz
    | succ n ih => exact exterior_invariant c _ hc ih
  intro n he
  have hh := h n
  rw [he] at hh
  linarith

/-- At the actual Chebyshev source every nonzero pure imaginary seed
is escaping, by the already verified filled-segment theorem. -/
theorem imaginary_seed_escapes (t : ℝ) (ht : 0<t) :
    0<QuadraticEscape.escape (-2) ((t:ℂ)*Complex.I) := by
  by_contra h
  have hz : QuadraticEscape.escape (-2) ((t:ℂ)*Complex.I)=0 :=
    le_antisymm (le_of_not_gt h) (QuadraticEscape.escape_nonneg _ _)
  obtain ⟨B,hB⟩ := (QuadraticEscape.escape_zero_iff_bounded _ _).mp hz
  have hiter (n : ℕ) (z : ℂ) :
      (LoopsParabolic.cquad (-2))^[n] z=QuadraticEscape.orbit (-2) n z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      norm_num [LoopsParabolic.cquad,QuadraticEscape.orbit]
  have hb : LoopsChebyshev.BoundedOrbit ((t:ℂ)*Complex.I) :=
    ⟨B,fun n => by rw [hiter]; exact hB n⟩
  obtain ⟨x,hx,he⟩ := (LoopsChebyshev.bounded_iff_realSegment _).mp hb
  have him := congrArg Complex.im he
  norm_num at him
  linarith


theorem shifted_two_cycle_bound (a : ℂ) (ha : ‖a‖≤1/8) (n : ℕ)
    (z : ℂ) (hz : z=(-2:ℂ) ∨ z=2) : ‖shifted (-2) (-1) a n z‖≤1 := by
  induction n generalizing z with
  | zero => simp [shifted]
  | succ n ih =>
    have hzn : ‖z‖=2 := by rcases hz with h | h <;> rw [h] <;> norm_num
    have hf : z^2+(-2:ℂ)=2 := by rcases hz with h | h <;> rw [h] <;> norm_num
    have h1 := ih z hz
    have h2 := ih 2 (Or.inr rfl)
    have hsq : ‖(shifted (-2) (-1) a n z)^2‖≤1 := by
      rw [norm_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1)
        (show 0≤1+‖shifted (-2) (-1) a n z‖ by positivity)]
    have hnum : ‖(-2:ℂ)-(-1)+shifted (-2) (-1) a n (z^2+(-2))-
        (shifted (-2) (-1) a n z)^2‖≤3 := by
      rw [hf]
      have he := norm_add_le ((-2:ℂ)-(-1)) (shifted (-2) (-1) a n 2)
      have hsub := norm_sub_le ((-2:ℂ)-(-1)+shifted (-2) (-1) a n 2)
        ((shifted (-2) (-1) a n z)^2)
      rw [show ‖(-2:ℂ)-(-1)‖=1 by norm_num] at he
      linarith
    have hh := norm_add_le (z-a) a
    rw [sub_add_cancel,hzn] at hh
    have hden : 3≤‖(2:ℂ)*(z-a)‖ := by
      rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
      linarith
    change ‖((-2:ℂ)-(-1)+shifted (-2) (-1) a n (z^2+(-2))-
      (shifted (-2) (-1) a n z)^2)/(2*(z-a))‖≤1
    rw [norm_div]
    exact (div_le_iff₀ (by linarith : 0<‖(2:ℂ)*(z-a)‖)).mpr (by linarith)

/-- Although every chart is finite at the critical point for an
escaping seed, there is no uniform local value bound as the seed moves
to zero. This estimate is exact at the actual Chebyshev source. -/
theorem relocated_critical_blowup (a : ℂ) (ha0 : a≠0) (ha : ‖a‖≤1/8) (n : ℕ) :
    1/(2*‖a‖)≤‖shifted (-2) (-1) a (n+1) 0‖ := by
  have hp : 0<‖a‖ := norm_pos_iff.mpr ha0
  have hden : ‖(2:ℂ)*(0-a)‖=2*‖a‖ := by rw [zero_sub,norm_mul,norm_neg]; norm_num
  have hlarge : 4≤1/(2*‖a‖) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  induction n with
  | zero =>
    change 1/(2*‖a‖)≤‖((-2:ℂ)-(-1)+0-0^2)/(2*(0-a))‖
    rw [norm_div,hden]
    norm_num
  | succ n ih =>
    let u := shifted (-2) (-1) a (n+1) 0
    let v := (-2:ℂ)-(-1)+shifted (-2) (-1) a (n+1) (-2)
    have hu : 4≤‖u‖ := hlarge.trans ih
    have hv : ‖v‖≤2 := by
      have h := norm_add_le ((-2:ℂ)-(-1)) (shifted (-2) (-1) a (n+1) (-2))
      rw [show ‖(-2:ℂ)-(-1)‖=1 by norm_num] at h
      exact h.trans (by linarith [shifted_two_cycle_bound a ha (n+1) (-2) (Or.inl rfl)])
    have hsq : ‖u‖^2≤‖v‖+‖v-u^2‖ := calc
      _ = ‖u^2‖ := (norm_pow u 2).symm
      _ = ‖v-(v-u^2)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
    have hnum : ‖u‖≤‖v-u^2‖ := by
      nlinarith [mul_nonneg (show 0≤‖u‖-4 by linarith) (show 0≤‖u‖ by positivity)]
    have hnext : ‖u‖≤‖shifted (-2) (-1) a (n+1+1) 0‖ := by
      rw [shifted, show (0:ℂ)^2+(-2) = -2 by norm_num]
      change ‖u‖≤‖(v-u^2)/(2*(0-a))‖
      rw [norm_div,hden]
      apply (le_div_iff₀ (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left (show 2*‖a‖≤1 by linarith) (norm_nonneg u)
      linarith
    exact ih.trans hnext

def movedSeed (n : ℕ) : ℂ := (((1/8:ℝ)*(3/16)^n : ℝ):ℂ)*Complex.I

theorem movedSeed_norm (n : ℕ) : ‖movedSeed n‖=(1/8:ℝ)*(3/16)^n := by
  unfold movedSeed
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Complex.norm_I,mul_one]

theorem movedSeed_small (n : ℕ) : ‖movedSeed n‖≤1/8 := by
  rw [movedSeed_norm]
  have he : (3/16:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem movedSeed_escape (n : ℕ) : 0<QuadraticEscape.escape (-2) (movedSeed n) :=
  imaginary_seed_escapes _ (by positivity)

/-- A single explicit family simultaneously enjoys filled-set pole
avoidance, low rational degree, noncollapsed exterior values and
vanishing far-exterior residual. -/
theorem relocated_witness (n : ℕ) :
    max (shiftNum (-2) (-1) (movedSeed n) n).natDegree
      (shiftDen (-2) (-1) (movedSeed n) n).natDegree≤4^n ∧
    (∀ z, QuadraticEscape.escape (-2) z=0 →
      (shiftDen (-2) (-1) (movedSeed n) n).eval z≠0) ∧
    (∀ z, 8≤‖z‖ →
      ‖shiftedResidual (-2) (-1) (movedSeed n) n z‖≤(37/4:ℝ)*(3/16)^n) ∧
    2≤‖shiftedChart (-2) (-1) (movedSeed n) n 12-
      shiftedChart (-2) (-1) (movedSeed n) n 8‖ := by
  have hs : ‖movedSeed n‖≤1 := (movedSeed_small n).trans (by norm_num)
  refine ⟨shift_chart_degree _ _ _ _,?_,?_,shifted_anchor _ _ _
    (by norm_num) (by norm_num) hs _⟩
  · intro z hz
    exact shift_filled_pole_free _ _ _ (movedSeed_escape n) _ _ hz
  · intro z hz
    have he := shifted_error (-2) (-1) (movedSeed n)
      (by norm_num) (by norm_num) hs n z hz
    rw [movedSeed_norm] at he
    linarith

end
end ClockExteriorApproximation
