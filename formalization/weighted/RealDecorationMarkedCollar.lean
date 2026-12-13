import RealDecorationSlitCertificate

/-!
# Full marked real decoration collar: arithmetic and actual orbit core

The written continuation uses a wider physical ray barrier, actual
period-three phase disks, and the two selected inverse sheets. This
module formalizes the elementary polynomial inequalities and the
carrier avoidance and transport implications. The geometric and
complex-analytic realization is given separately in the proof note.
-/

namespace RealDecorationMarkedCollar

open Set QuadraticEscape RealDecorationSlitCertificate

/-- Widen the previous strip to height 0.24, enough to contain the
complete complex outer phase enclosure, not merely real orbit points. -/
theorem wide_negative_itinerary_barrier (c x0 x1 x2 x3 y0 y1 y2 : ℝ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hx0 : x0 ≤ -23/20) (hy0 : |y0| ≤ 6/25)
    (hx1 : x1 < 0) (hx2 : x2 < 0) (hx3 : x3 < 0)
    (h1 : x1 = x0^2-y0^2+c) (h2 : x2 = x1^2-y1^2+c)
    (h3 : x3 = x2^2-y2^2+c)
    (hi1 : y1 = 2*x0*y0) (hi2 : y2 = 2*x1*y1) : False := by
  have hy0sq := square_abs_bound y0 _ hy0
  have hx0sq : (23/20:ℝ)^2 ≤ x0^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -x0-23/20 by linarith)
      (show 0 ≤ -x0+23/20 by linarith)]
  have hx0a : |x0| ≤ 34/25 :=
    abs_bound_of_square _ _ (by norm_num) (by linarith [h1,hx1,hy0sq,hc.1])
  have hx1l : -(522/1000:ℝ) ≤ x1 := by
    linarith [h1,hx0sq,hy0sq,hc.1]
  have hx1a : |x1| ≤ 522/1000 := abs_le.mpr ⟨hx1l,by linarith⟩
  have hy1a : |y1| ≤ 653/1000 := by
    rw [hi1]
    have h := abs_step_mul x0 y0 _ _ hx0a hy0
    linarith
  have hy2a : |y2| ≤ 682/1000 := by
    rw [hi2]
    have h := abs_step_mul x1 y1 _ _ hx1a hy1a
    linarith
  have hx1sq := square_abs_bound x1 _ hx1a
  have hx2u : x2 ≤ -1514/1000 := by
    linarith [h2,hx1sq,sq_nonneg y1,hc.2]
  have hx2sq : (1514/1000:ℝ)^2 ≤ x2^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -x2-1514/1000 by linarith)
      (show 0 ≤ -x2+1514/1000 by linarith)]
  have hy2sq := square_abs_bound y2 _ hy2a
  linarith [h3,hx3,hx2sq,hy2sq,hc.1]

theorem actual_wide_negative_itinerary_barrier (c : ℝ) (z : ℂ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hx : z.re ≤ -23/20) (hy : |z.im| ≤ 6/25)
    (hneg : ∀ j : ℕ, j ≤ 3 → (orbit (c:ℂ) j z).re < 0) : False := by
  have hrec (j : ℕ) :
      (orbit (c:ℂ) (j+1) z).re =
        (orbit (c:ℂ) j z).re^2 - (orbit (c:ℂ) j z).im^2+c ∧
      (orbit (c:ℂ) (j+1) z).im =
        2*(orbit (c:ℂ) j z).re*(orbit (c:ℂ) j z).im :=
    real_imag_step c (orbit (c:ℂ) j z)
  exact wide_negative_itinerary_barrier c z.re
    (orbit (c:ℂ) 1 z).re (orbit (c:ℂ) 2 z).re
    (orbit (c:ℂ) 3 z).re z.im (orbit (c:ℂ) 1 z).im
    (orbit (c:ℂ) 2 z).im hc hx hy
    (hneg 1 (by norm_num)) (hneg 2 (by norm_num)) (hneg 3 le_rfl)
    (hrec 0).1 (hrec 1).1 (hrec 2).1 (hrec 0).2 (hrec 1).2

/-- Whole complex disks, rather than real traces, have controlled
first and second phase enclosures. -/
theorem complex_phase_disks (c : ℝ) (z : ℂ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hz : ‖z‖ ≤ 1/4) :
    ‖orbit (c:ℂ) 1 z - (c:ℂ)‖ ≤ 1/16 ∧
    ‖orbit (c:ℂ) 2 z - (iter c 2 0:ℂ)‖ ≤ 36357/160000 := by
  have hz2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hz4 := pow_le_pow_left₀ (norm_nonneg z) hz 4
  have hcabs : ‖(c:ℂ)‖ ≤ 17866/10000 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have h1 : orbit (c:ℂ) 1 z-(c:ℂ) = z^2 := by
    change z^2+(c:ℂ)-(c:ℂ) = z^2
    ring
  have h2 : orbit (c:ℂ) 2 z-(iter c 2 0:ℂ) =
      (2*(c:ℂ))*z^2+z^4 := by
    rw [← iter_complex_cast c 0 2]
    change (z^2+(c:ℂ))^2+(c:ℂ)-
      (((0:ℂ)^2+(c:ℂ))^2+(c:ℂ)) = (2*(c:ℂ))*z^2+z^4
    ring
  constructor
  · rw [h1,norm_pow]
    linarith
  · rw [h2]
    have hprod := mul_le_mul hcabs hz2 (by positivity)
      (by norm_num : (0:ℝ) ≤ 17866/10000)
    calc
      ‖(2*(c:ℂ))*z^2+z^4‖ ≤ ‖(2*(c:ℂ))*z^2‖+‖z^4‖ :=
        norm_add_le _ _
      _ = 2*‖(c:ℂ)‖*‖z‖^2+‖z‖^4 := by
        rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_two]
      _ ≤ 36357/160000 := by nlinarith only [hprod,hz4]

/-- An exact finite-iterate branch with negative intermediate real
part avoids an entire three-phase carrier, given the two actual
outer-phase exclusions in its target. No finite point-orbit replacement
of the carrier is made. -/
theorem selected_inverse_avoids_three_phase_carrier (c : ℂ)
    (K V : Set ℂ) (φ : ℂ → ℂ) (hreturn : MapsTo (orbit c 3) K K)
    (hV1 : Disjoint V (orbit c 1 '' K))
    (hV2 : Disjoint V (orbit c 2 '' K))
    (hneg : ∀ y ∈ V, (orbit c 1 (φ y)).re < 0)
    (hpos : ∀ z ∈ orbit c 2 '' K, 0 < z.re)
    (hinv : ∀ y ∈ V, orbit c 2 (φ y) = y) :
    Disjoint (φ '' V) (K ∪ orbit c 1 '' K ∪ orbit c 2 '' K) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨y,hy,rfl⟩ hz
  rcases hz with (hz|hz)|hz
  · exact Set.disjoint_left.mp hV2 hy ⟨φ y,hz,hinv y hy⟩
  · obtain ⟨x,hx,he⟩ := hz
    have hmem : orbit c 1 (φ y) ∈ orbit c 2 '' K := by
      refine ⟨x,hx,?_⟩
      calc
        orbit c 2 x = orbit c 1 (orbit c 1 x) :=
          LoopsSaturatedTelescope.quadratic_orbit_add c 1 1 x
        _ = orbit c 1 (φ y) := by rw [he]
    exact (not_lt_of_ge (hpos _ hmem).le) (hneg y hy)
  · obtain ⟨x,hx,he⟩ := hz
    have hmem : y ∈ orbit c 1 '' K := by
      refine ⟨orbit c 3 x,hreturn hx,?_⟩
      calc
        orbit c 1 (orbit c 3 x) = orbit c 4 x :=
          (LoopsSaturatedTelescope.quadratic_orbit_add c 3 1 x).symm
        _ = orbit c 2 (orbit c 2 x) :=
          LoopsSaturatedTelescope.quadratic_orbit_add c 2 2 x
        _ = orbit c 2 (φ y) := by rw [he]
        _ = y := hinv y hy
    exact Set.disjoint_left.mp hV1 hy hmem

theorem three_phase_carrier_forward (c : ℂ) (K : Set ℂ)
    (hreturn : MapsTo (orbit c 3) K K) :
    MapsTo (orbit c 1) (K ∪ orbit c 1 '' K ∪ orbit c 2 '' K)
      (K ∪ orbit c 1 '' K ∪ orbit c 2 '' K) := by
  intro z hz
  rcases hz with (hz|hz)|hz
  · exact Or.inl (Or.inr ⟨z,hz,rfl⟩)
  · obtain ⟨x,hx,rfl⟩ := hz
    exact Or.inr ⟨x,hx,LoopsSaturatedTelescope.quadratic_orbit_add c 1 1 x⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    left
    left
    rw [← LoopsSaturatedTelescope.quadratic_orbit_add c 2 1 x]
    exact hreturn hx

/-- A forward-invariant carrier cannot enter any iterated selected
inverse extension of an already disjoint domain. -/
theorem inverse_preserves_carrier_avoidance (c : ℂ) (n : ℕ)
    (C V : Set ℂ) (φ : ℂ → ℂ)
    (hf : MapsTo (orbit c n) C C) (hd : Disjoint V C)
    (hinv : ∀ y ∈ V, orbit c n (φ y) = y) :
    Disjoint (φ '' V) C := by
  apply Set.disjoint_left.mpr
  rintro z ⟨y,hy,rfl⟩ hz
  have hm := hf hz
  rw [hinv y hy] at hm
  exact Set.disjoint_left.mp hd hy hm

/-- The exact derivative denominator of the real selected inverse is
at least 3/5 before the factor four. The cubic chord identity avoids
relying on floating-point extrema or a derivative sign calculation. -/
theorem real_inverse_factor_lower (a y t v : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : |y| ≤ 47/50) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (ht2 : t^2 = a+y) (hv2 : v^2 = a-t) :
    3/5 ≤ t*v := by
  have hy' := abs_le.mp hy
  have hlo : (23/25:ℝ) ≤ t := by
    by_contra hn
    have hlt : t < 23/25 := lt_of_not_ge hn
    have hp := mul_pos (show 0 < 23/25-t by linarith)
      (show 0 < 23/25+t by linarith)
    nlinarith only [hp,ht2,ha.1,hy'.1]
  have hhi : t ≤ (413/250:ℝ) := by
    have hs : t^2 ≤ (413/250:ℝ)^2 := by
      linarith [ht2,ha.2,hy'.2]
    have habs := abs_bound_of_square t (413/250) (by norm_num) hs
    exact (abs_le.mp habs).2
  let l : ℝ := 23/25
  let u : ℝ := 413/250
  let a0 : ℝ := 17865/10000
  let p : ℝ → ℝ := fun x => x^2*(a0-x)
  have hlt : l ≤ t := hlo
  have htu : t ≤ u := hhi
  have hlu : 0 < u-l := by norm_num [u,l]
  have hlast : 0 ≤ t+l+u-a0 := by dsimp [l,u,a0]; linarith
  have hchord : (u-l)*p t =
      (u-t)*p l+(t-l)*p u+(u-l)*(t-l)*(u-t)*(t+l+u-a0) := by
    dsimp [p]
    ring
  have hpl : (3/5:ℝ)^2 ≤ p l := by norm_num [p,l,a0]
  have hpu : (3/5:ℝ)^2 ≤ p u := by norm_num [p,u,a0]
  have hrem : 0 ≤ (u-l)*(t-l)*(u-t)*(t+l+u-a0) :=
    mul_nonneg (mul_nonneg (mul_nonneg hlu.le (sub_nonneg.mpr hlt))
      (sub_nonneg.mpr htu)) hlast
  have hscaled : (u-l)*(3/5:ℝ)^2 ≤ (u-l)*p t := by
    calc
      _ = (u-t)*(3/5:ℝ)^2+(t-l)*(3/5:ℝ)^2 := by ring
      _ ≤ (u-t)*p l+(t-l)*p u := add_le_add
        (mul_le_mul_of_nonneg_left hpl (sub_nonneg.mpr htu))
        (mul_le_mul_of_nonneg_left hpu (sub_nonneg.mpr hlt))
      _ ≤ (u-l)*p t := by linarith only [hchord,hrem]
  have hp : (3/5:ℝ)^2 ≤ p t :=
    (mul_le_mul_iff_right₀ hlu).mp hscaled
  have hpv : p t ≤ (t*v)^2 := by
    calc
      p t = t^2*(a0-t) := rfl
      _ ≤ t^2*(a-t) := mul_le_mul_of_nonneg_left
        (by dsimp [a0]; linarith [ha.1]) (sq_nonneg t)
      _ = (t*v)^2 := by rw [← hv2]; ring
  have hs := hp.trans hpv
  by_contra hn
  have htv : t*v < 3/5 := lt_of_not_ge hn
  have hm := mul_pos (show 0 < 3/5-t*v by linarith)
    (show 0 < 3/5+t*v by nlinarith [mul_nonneg ht hv])
  nlinarith only [hm,hs]

/-- Rational coefficients of the marked collar and real-anchor rate. -/
theorem exact_marked_constants :
    (4*(17865/10000:ℝ)*(1404982/1000000)*(1/4)^2 -
      (188762/1000000) -
      (2*(1405440/1000000)*(1/4)^4+(36357/160000)^2) -
      (1/4)) > 126/1000 ∧
    4*(27/20:ℝ)*(647/648)/(1-(647/648))^2 = 11319912/5 ∧
    (1/100:ℝ)/(4*((1+(647/648))/(1-(647/648)))^4*(11319912/5)) =
      1/2546901278139531600000 ∧
    (2:ℝ)^5*(5/12:ℝ)^4 < 1 := by norm_num

end RealDecorationMarkedCollar
