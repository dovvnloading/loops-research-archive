import LimbEstimate
import MandelbrotFibers

/-!
# Small neighborhoods at fast satellite parameters

1. `small_on_connected`: a polynomial of bounded degree that is tiny on a connected set, and not
   tiny everywhere, keeps the set small.
2. `multiplier_near_satellite_root`: if a ray of exact period `q` under `f_c^P` lands at a point
   fixed by `f_c^P`, the multiplier of that point is within `12 P / q` of a `q`-th root of unity.
3. `multiplierPoly`: the product of `λ - ω` over all points fixed by `f_c^P` is a polynomial in `c`
   of degree at most `P 2 ^ (P - 1)`.  It is tiny where step 2 applies.
4. `isPiece_attached`: the parameters for which step 2 gives the same root of unity form an open
   subset of the Mandelbrot set with finite boundary.
5. `shrinking_connected_nhds_of_fastSatellite`: so a parameter for which `q` can be taken huge
   compared with `P`, to every order, has small connected neighborhoods in the Mandelbrot set.

That a parameter with the property `FastSatellite` exists is not proved here.
-/

namespace FastSatellites
open Set Filter Topology Polynomial

/-! ### Polynomials that are small on a connected set -/

/-- A real interval of length `d` has a point at distance at least `h` from finitely many given
points, if `2 h` times their number is less than `d`. -/
theorem exists_far_point (s : Multiset ℝ) {a d h : ℝ} (hh : 0 ≤ h) (hd : 2 * h * s.card < d) :
    ∃ t ∈ Icc a (a + d), ∀ r ∈ s, h ≤ |t - r| := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : Icc a (a + d) ⊆ ⋃ r ∈ s.toFinset, Ioo (r - h) (r + h) := by
    intro t ht
    obtain ⟨r, hr, h1⟩ := hcon t ht
    rw [abs_lt] at h1
    exact mem_iUnion₂.2 ⟨r, Multiset.mem_toFinset.2 hr, by constructor <;> linarith [h1.1, h1.2]⟩
  have hd0 : 0 < d := lt_of_le_of_lt (by positivity) hd
  have h1 := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub).trans
    (MeasureTheory.measure_biUnion_finset_le _ _)
  simp only [Real.volume_Icc, Real.volume_Ioo] at h1
  rw [Finset.sum_congr rfl (fun r _ => by rw [show r + h - (r - h) = 2 * h by ring]),
    Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : (s.toFinset.card : ℝ) ≤ s.card := by exact_mod_cast s.toFinset_card_le
  nlinarith

/-- The real parts of a connected plane set that contains two points at distance `d` contain, in a
suitable direction, an interval of length `d`. -/
theorem exists_direction {F : Set ℂ} (hF : IsPreconnected F) {x y : ℂ} (hx : x ∈ F) (hy : y ∈ F) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∃ a : ℝ, Icc a (a + ‖y - x‖) ⊆ (fun z => (e * z).re) '' F := by
  rcases eq_or_ne y x with rfl | hne
  · exact ⟨1, norm_one, y.re, by
      rw [sub_self, norm_zero, add_zero, Icc_self]
      rintro _ rfl; exact ⟨y, hy, by simp⟩⟩
  have hd : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine ⟨(starRingEnd ℂ) (y - x) / ‖y - x‖, ?_, ((starRingEnd ℂ) (y - x) / ‖y - x‖ * x).re, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hd.le, div_self hd.ne']
  · set e := (starRingEnd ℂ) (y - x) / (‖y - x‖ : ℂ) with he
    have h1 : (e * y).re = (e * x).re + ‖y - x‖ := by
      have : e * y = e * x + (‖y - x‖ : ℂ) := by
        have h2 : e * (y - x) = (‖y - x‖ : ℂ) := by
          have h3 : (‖y - x‖ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
          rw [he, div_mul_eq_mul_div, div_eq_iff h3, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast; ring
        linear_combination h2
      rw [this, Complex.add_re, Complex.ofReal_re]
    rw [← h1]
    exact (hF.image _ (by fun_prop : Continuous fun z : ℂ => (e * z).re).continuousOn).Icc_subset
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- **A polynomial of degree at most `D` that is at most `η` on a connected set and at least `1` at
some point keeps the set small.** -/
theorem small_on_connected {p : ℂ[X]} {D : ℕ} (hp : p.natDegree ≤ D) {F : Set ℂ}
    (hF : IsPreconnected F) {η R h : ℝ} (hη : ∀ x ∈ F, ‖p.eval x‖ ≤ η) (hFR : ∀ x ∈ F, ‖x‖ ≤ R)
    {x₁ : ℂ} (hx₁ : 1 ≤ ‖p.eval x₁‖) (hx₁R : ‖x₁‖ ≤ R) (hh : 0 < h)
    (hsmall : η * (1 + 2 * R / h) ^ D < 1) {x y : ℂ} (hx : x ∈ F) (hy : y ∈ F) :
    ‖y - x‖ ≤ 2 * h * D := by
  by_contra hcon
  push Not at hcon
  have hp0 : p ≠ 0 := by rintro rfl; simp at hx₁; linarith
  have hR : 0 ≤ R := (norm_nonneg _).trans hx₁R
  obtain ⟨e, he, a, ha⟩ := exists_direction hF hx hy
  have hcard : p.roots.card ≤ D := (card_roots' p).trans hp
  obtain ⟨t, ht, hfar⟩ := exists_far_point (p.roots.map fun r => (e * r).re) (a := a)
    (d := ‖y - x‖) hh.le (by
      rw [Multiset.card_map]
      refine lt_of_le_of_lt ?_ hcon
      have : (p.roots.card : ℝ) ≤ D := by exact_mod_cast hcard
      gcongr)
  obtain ⟨z, hz, rfl⟩ := ha ht
  have hfar' : ∀ r ∈ p.roots, h ≤ ‖z - r‖ := by
    intro r hr
    have h1 := hfar _ (Multiset.mem_map_of_mem _ hr)
    calc h ≤ |(e * z).re - (e * r).re| := h1
      _ = |(e * (z - r)).re| := by rw [← Complex.sub_re, ← mul_sub]
      _ ≤ ‖e * (z - r)‖ := Complex.abs_re_le_norm _
      _ = ‖z - r‖ := by rw [norm_mul, he, one_mul]
  have hval : ∀ w, ‖p.eval w‖ = ‖p.leadingCoeff‖ * (p.roots.map fun r => ‖w - r‖).prod := by
    intro w
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
    congr 1
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map fun r => w - r)
    rw [Multiset.map_map] at this
    exact this
  set q := 1 + 2 * R / h with hq
  have hq1 : 1 ≤ q := by rw [hq]; have : 0 ≤ 2 * R / h := by positivity
                         linarith
  have hprod : (p.roots.map fun r => ‖x₁ - r‖).prod ≤ q ^ D * (p.roots.map fun r => ‖z - r‖).prod := by
    calc (p.roots.map fun r => ‖x₁ - r‖).prod ≤ (p.roots.map fun r => q * ‖z - r‖).prod := by
          refine Multiset.prod_map_le_prod_map₀ _ _ (fun r _ => norm_nonneg _) fun r hr => ?_
          have h1 := hfar' r hr
          have h2 := norm_sub_le_norm_sub_add_norm_sub x₁ z r
          have h3 := (norm_sub_le x₁ z).trans (add_le_add hx₁R (hFR z hz))
          have h4 : 2 * R ≤ 2 * R / h * ‖z - r‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hh]; gcongr
          rw [hq, add_mul, one_mul]; linarith
      _ = q ^ p.roots.card * (p.roots.map fun r => ‖z - r‖).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 hcard) ?_
          exact Multiset.prod_nonneg fun r hr => by
            obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hr; exact norm_nonneg _
  have hfin : ‖p.eval x₁‖ ≤ η * q ^ D := by
    calc ‖p.eval x₁‖ ≤ ‖p.leadingCoeff‖ * (q ^ D * (p.roots.map fun r => ‖z - r‖).prod) := by
          rw [hval]; gcongr
      _ = q ^ D * ‖p.eval z‖ := by rw [hval z]; ring
      _ ≤ q ^ D * η := by gcongr; exact hη z hz
      _ = _ := mul_comm _ _
  linarith

/-- A polynomial that grows at most like `‖x‖ ^ n` has degree at most `n`. -/
theorem natDegree_le_of_growth {p : ℂ[X]} {n : ℕ} {C R : ℝ}
    (h : ∀ x : ℂ, R ≤ ‖x‖ → ‖p.eval x‖ ≤ C * ‖x‖ ^ n) : p.natDegree ≤ n := by
  by_contra hcon
  push Not at hcon
  have hp0 : p ≠ 0 := by rintro rfl; simp at hcon
  have h1 : Tendsto (fun w : ℂ => eval w p.reverse) (𝓝[≠] 0) (𝓝 p.leadingCoeff) := by
    have := (p.reverse.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [← coeff_zero_eq_eval_zero, coeff_zero_reverse] at this
  have h2 : Tendsto (fun w : ℂ => |C| * ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun w : ℂ => |C| * ‖w‖) (𝓝 0) (𝓝 (|C| * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    rw [norm_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖eval w p.reverse‖ ≤ |C| * ‖w‖ := by
    have hball : Metric.ball (0 : ℂ) (min 1 (1 / (|R| + 1))) ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hw0
    have hw0' : w ≠ 0 := hw0
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0'
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w‖ ≤ 1 := (hw.trans_le (min_le_left _ _)).le
    have hwR : R ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      have := hw.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at this
      rw [← one_div, le_div_iff₀ hwn]
      nlinarith [le_abs_self R, abs_nonneg R]
    letI : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw0')
    have h4 := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ p
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h4
    have h5 := h w⁻¹ hwR
    rw [← h4, norm_mul, norm_pow, norm_inv] at h5
    have h6 : ‖eval w p.reverse‖ ≤ C * ‖w‖ ^ (p.natDegree - n) := by
      have h7 : ‖w‖⁻¹ ^ p.natDegree = ‖w‖⁻¹ ^ n * ‖w‖⁻¹ ^ (p.natDegree - n) := by
        rw [← pow_add]; congr 1; omega
      rw [h7, inv_pow ‖w‖ (p.natDegree - n)] at h5
      have h8 : 0 < ‖w‖⁻¹ ^ n := by positivity
      have h9 : 0 < ‖w‖ ^ (p.natDegree - n) := by positivity
      have h10 : ‖eval w p.reverse‖ * (‖w‖ ^ (p.natDegree - n))⁻¹ ≤ C := by
        apply le_of_mul_le_mul_right _ h8
        linarith
      rwa [mul_inv_le_iff₀ h9] at h10
    refine h6.trans ?_
    have h11 : ‖w‖ ^ (p.natDegree - n) ≤ ‖w‖ := pow_le_of_le_one hwn.le hw1 (by omega)
    calc C * ‖w‖ ^ (p.natDegree - n) ≤ |C| * ‖w‖ ^ (p.natDegree - n) := by
          gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr
  have h4 := le_of_tendsto_of_tendsto h1.norm h2 h3
  exact hp0 (leadingCoeff_eq_zero.1 (norm_le_zero_iff.1 h4))

end FastSatellites

namespace RayLanding
open Set Filter Topology MeasureTheory QuadraticEscape
open MandelbrotConnected MandelbrotExterior JuliaExterior

/-- The image of a ray under the map has the same drift at the image point. -/
theorem HasDrift.step {c e y β : ℂ} {ell : ℝ} (hell : 0 < ell) (hc : c ∈ bounded)
    (he : ‖e‖ = 1) (hy00 : y ≠ 0) (hy : Lands c e y)
    (h : HasDrift c e ell y β) : HasDrift c (e ^ 2) ell (y ^ 2 + c) β := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have hesc := hy.escape_eq_zero hc he
  have hesc' : escape c (y ^ 2 + c) = 0 := by
    have h1 := (hy.iterate hc he 1).escape_eq_zero hc (by rw [norm_pow, he, one_pow])
    exact h1
  have he2 : ‖e ^ 2‖ = 1 := by rw [norm_pow, he, one_pow]
  have hcos : ∀ u ∈ strip, 0 < (Complex.exp u).re := by
    intro u hu
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) ?_
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u.im)
    nlinarith [hu.1, hu.2]
  obtain ⟨H₁, k1, k2⟩ := exists_log_of_convex strip_convex strip_isOpen ⟨0, by simp [strip]⟩
    (f := fun u => ray c (e ^ 2) (Complex.exp u) - (y ^ 2 + c))
    (((ray_differentiableOn hc he2).comp Complex.differentiable_exp.differentiableOn hcos).sub_const _)
    (fun u hu => sub_ne_zero.2 (psi_not_mem hc (one_lt_exp_mul he2 (hcos u hu)) hesc'))
  refine ⟨H₁, k1, k2, fun ε hε => ?_⟩
  set L : ℝ := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  set D : ℂ → ℂ := fun u => H₁ (u + L) - H u with hD
  have hexpD : ∀ u ∈ strip, Complex.exp (D u) = ray c e (Complex.exp u) + y := by
    intro u hu
    have k3 := k2 _ (strip_shift hu L)
    have hne : ray c e (Complex.exp u) - y ≠ 0 := by
      rw [← h2 u hu]; exact Complex.exp_ne_zero _
    rw [hD]
    change Complex.exp (H₁ (u + L) - H u) = _
    rw [Complex.exp_sub, k3, h2 u hu, div_eq_iff hne]
    have e1 : Complex.exp (u + L) = 2 ^ 1 * Complex.exp u := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, hL, Real.exp_log (by norm_num)]
      push_cast; ring
    have k4 := ray_iterate hc he (hcos u hu) 1
    rw [pow_one, ← e1] at k4
    rw [← k4]
    change ray c e (Complex.exp u) ^ 2 + c - (y ^ 2 + c) = _
    ring
  have hlam : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy00
  set δ := min (1 / 4) (ε / 6) with hδ
  have hδ0 : 0 < δ := by positivity
  have hyn : 0 < ‖2 * y‖ := norm_pos_iff.2 hlam
  obtain ⟨a, ha⟩ := ray_sector_tendsto hc he hy (mul_pos hδ0 hyn)
  have hsub : ∀ b, lower b ⊆ strip := fun b u hu => mem_strip_of_im hu.2
  have hDc : ContinuousOn D strip :=
    (k1.continuousOn.comp (by fun_prop) fun u hu => strip_shift hu L).sub h1.continuousOn
  have hnear : ∀ u ∈ lower a, ‖Complex.exp (D u) / (2 * y) - 1‖ ≤ δ := by
    intro u hu
    rw [hexpD u (hsub a hu)]
    have e1 : (ray c e (Complex.exp u) + y) / (2 * y) - 1 =
        (ray c e (Complex.exp u) - y) / (2 * y) := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ hyn]
    exact (ha u hu.1 hu.2).le
  obtain ⟨a', ha'⟩ := h3 (ε / 2) (half_pos hε)
  refine ⟨min a a' - ell - 1, fun u hu hv => ?_⟩
  set v : ℂ := u - L with hv'
  have hvre : v.re = u.re - L := by simp [hv']
  have hvim : v.im = u.im := by simp [hv']
  have m1 := min_le_left a a'
  have m2 := min_le_right a a'
  have hv1 : v ∈ lower a := ⟨by change v.re ≤ a; linarith, by change v.im ∈ Icc (0 : ℝ) 1; rw [hvim]; exact hv⟩
  have hv2 : v + ell ∈ lower a := by
    refine ⟨?_, ?_⟩
    · change (v + ell).re ≤ a
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    · change (v + ell).im ∈ Icc (0 : ℝ) 1
      rw [Complex.add_im, Complex.ofReal_im, add_zero, hvim]; exact hv
  have k5 := log_near (lower_isPreconnected a) (hDc.mono (hsub a)) hlam (min_le_left _ _) hnear
    hv2 hv1
  have k6 := ha' v (by linarith) (by rw [hvim]; exact hv)
  have e1 : H₁ (u + ell) - H₁ u - β = (D (v + ell) - D v) + (H (v + ell) - H v - β) := by
    simp only [hD]
    rw [show v + ell + L = u + ell by rw [hv']; ring, show v + L = u by rw [hv']; ring]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have : δ ≤ ε / 6 := min_le_right _ _
  linarith


/-- Rays keep their drift along the orbit of the landing point, as long as it avoids `0`. -/
theorem HasDrift.along {c e y β : ℂ} {ell : ℝ} (hell : 0 < ell) (hc : c ∈ bounded)
    (he : ‖e‖ = 1) (hy : Lands c e y) (h : HasDrift c e ell y β) (i : ℕ)
    (h0 : ∀ j < i, orbit c j y ≠ 0) : HasDrift c (e ^ 2 ^ i) ell (orbit c i y) β := by
  induction i with
  | zero => simpa [orbit] using h
  | succ i ih =>
    rw [pow_succ, pow_mul]
    exact (ih fun j hj => h0 j (hj.trans (Nat.lt_succ_self i))).step hell hc
      (by rw [norm_pow, he, one_pow]) (h0 i (Nat.lt_succ_self i)) (hy.iterate hc he i)

theorem orbit_add' (c z : ℂ) (m n : ℕ) : orbit c (m + n) z = orbit c m (orbit c n z) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    change orbit c (m + n) z ^ 2 + c = orbit c m (orbit c n z) ^ 2 + c
    rw [ih]

theorem orbit_mul_of_fixed {c y : ℂ} {P : ℕ} (h : orbit c P y = y) (j : ℕ) :
    orbit c (P * j) y = y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, orbit_add', h, ih]

theorem deriv_orbit_mul_of_fixed {c y : ℂ} {P : ℕ} (h : orbit c P y = y) (j : ℕ) :
    deriv (orbit c (P * j)) y = deriv (orbit c P) y ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.mul_zero]
    exact (hasDerivAt_id y).deriv
  | succ j ih =>
    have h1 : orbit c (P * (j + 1)) = orbit c (P * j) ∘ orbit c P := by
      funext z; rw [Nat.mul_succ, orbit_add']; rfl
    rw [h1, deriv_comp y (differentiable_orbit c _ _) (differentiable_orbit c _ _), h, ih, pow_succ]

theorem deriv_orbit_succ (c y : ℂ) (n : ℕ) :
    deriv (orbit c (n + 1)) y = 2 * orbit c n y * deriv (orbit c n) y := by
  have h1 := ((differentiable_orbit c n y).hasDerivAt.pow 2).add_const c
  refine (HasDerivAt.deriv (f := orbit c (n + 1)) h1).trans ?_
  push_cast; ring

/-- The orbit of a point with nonzero derivative avoids the critical point. -/
theorem orbit_ne_zero_of_deriv {c y : ℂ} {n : ℕ} (h : deriv (orbit c n) y ≠ 0) :
    ∀ j < n, orbit c j y ≠ 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [deriv_orbit_succ] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih (right_ne_zero_of_mul h) j hj
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul h)

/-- The rays `e ^ 2 ^ (P i)` for `i < q` are different when `q` is the exact period of `e` under the
`P`-th iterate of doubling. -/
theorem directions_injective_mul {e : ℂ} {P q : ℕ} (hper : e ^ 2 ^ (P * q) = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ (P * i) ≠ e) :
    Function.Injective fun i : Fin q => e ^ 2 ^ (P * (i : ℕ)) := by
  have key : ∀ i j : ℕ, i < j → j < q → e ^ 2 ^ (P * i) ≠ e ^ 2 ^ (P * j) := by
    intro i j hij hj h
    have h1 := congrArg (fun z => z ^ 2 ^ (P * (q - i))) h
    simp only [← pow_mul, ← pow_add, ← mul_add] at h1
    rw [show i + (q - i) = q by omega, hper, show j + (q - i) = q + (j - i) by omega, mul_add,
      pow_add, pow_mul, hper] at h1
    exact hmin (j - i) (by omega) (by omega) h1.symm
  intro i j h
  rcases lt_trichotomy (i : ℕ) j with h' | h' | h'
  · exact absurd h (key i j h' j.2)
  · exact Fin.ext h'
  · exact absurd h.symm (key j i h' i.2)

/-- **The multiplier at a satellite root.**  Let `f_c^P` fix `y`, and let a ray that has exact
period `q` under `f_c^P` land at `y`, with drift `β`.  Then `ω = λ / exp (β / q)` is a `q`-th root
of unity, where `λ` is the multiplier of `y` under `f_c^P`, and `‖λ - ω‖ ≤ 12 P / q` as soon as
`q ≥ 6 P`. -/
theorem multiplier_near_satellite_root {c e y β : ℂ} (hc : c ∈ bounded) {P q : ℕ} (hP : 0 < P)
    (hq : 0 < q) (hfix : orbit c P y = y) (he : ‖e‖ = 1) (hper : e ^ 2 ^ (P * q) = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ (P * i) ≠ e) (hy : Lands c e y)
    (hβ : HasDrift c e ((P * q : ℕ) * Real.log 2) y β) :
    (deriv (orbit c P) y / Complex.exp (β / q)) ^ q = 1 ∧ (6 * P ≤ q →
      ‖deriv (orbit c P) y - deriv (orbit c P) y / Complex.exp (β / q)‖ ≤ 12 * P / q) := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hPq : 0 < P * q := Nat.mul_pos hP hq
  have hell : 0 < (P * q : ℕ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hPq) (Real.log_pos (by norm_num))
  set lam := deriv (orbit c P) y with hlam
  have hlq : deriv (orbit c (P * q)) y = lam ^ q := deriv_orbit_mul_of_fixed hfix q
  have h1 := one_le_multiplier hc he hper (hy.fixed hc he hper) (hy.escape_eq_zero hc he) hy
  have hne : deriv (orbit c (P * q)) y ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
  obtain ⟨i, β', h0, h1, h2⟩ := multiplier_inequality hc hPq
    (e := fun i : Fin q => e ^ 2 ^ (P * (i : ℕ)))
    (fun i => by rw [norm_pow, he, one_pow]) (directions_injective_mul hper hmin)
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, hper])
    (fun i => by
      have := hy.iterate hc he (P * (i : ℕ))
      rwa [orbit_mul_of_fixed hfix] at this)
  rw [Fintype.card_fin] at h2
  have h3 := hβ.along hell hc he hy (P * (i : ℕ)) fun j hj =>
    orbit_ne_zero_of_deriv hne j (hj.trans (Nat.mul_lt_mul_of_pos_left i.2 hP))
  rw [orbit_mul_of_fixed hfix] at h3
  obtain rfl := h0.unique h3
  rw [hlq] at h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  set t := ‖β'‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have htle : t ≤ 6 * P := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h3 := Complex.re_le_norm β'
      have h4 : q * t ^ 2 ≤ q * (2 * Real.pi * P * Real.log 2 * t) := by
        calc q * t ^ 2 ≤ 2 * Real.pi * ((P * q : ℕ) * Real.log 2) * β'.re := h2
          _ ≤ 2 * Real.pi * ((P * q : ℕ) * Real.log 2) * t := by gcongr
          _ = _ := by push_cast; ring
      have h5 : t ^ 2 ≤ 2 * Real.pi * P * Real.log 2 * t := le_of_mul_le_mul_left h4 hq0
      have h6 : t ≤ 2 * Real.pi * P * Real.log 2 := by
        apply le_of_mul_le_mul_right _ h; rw [← sq]; exact h5
      refine h6.trans ?_
      have h7 : Real.pi * Real.log 2 ≤ 3 := by nlinarith
      nlinarith
  have hexp : Complex.exp (β' / q) ≠ 0 := Complex.exp_ne_zero _
  have hpow : Complex.exp (β' / q) ^ q = lam ^ q := by
    rw [← Complex.exp_nat_mul, ← h1]
    congr 1
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  set ω := lam / Complex.exp (β' / q) with hω
  have hωq : ω ^ q = 1 := by
    rw [div_pow, hpow, div_self]
    rw [← hpow]; exact pow_ne_zero _ hexp
  refine ⟨hωq, fun h6 => ?_⟩
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωq hq.ne'
  have e1 : lam - ω = ω * (Complex.exp (β' / q) - 1) := by
    rw [hω]; field_simp
  rw [e1, norm_mul, hω1, one_mul]
  have h3 : ‖β' / q‖ = t / q := by rw [norm_div, Complex.norm_natCast]
  have h5 : (6 : ℝ) * P ≤ q := by exact_mod_cast h6
  have h6 := Complex.norm_exp_sub_one_le (x := β' / q) (by
    rw [h3, div_le_one hq0]; linarith)
  rw [h3] at h6
  refine h6.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hq0.le

end RayLanding

namespace FastSatellites
open Set Filter Topology QuadraticEscape
open RayLanding JuliaExterior PortraitRigidity

section Polynomial
open Polynomial

/-- Periodic points are not large. -/
theorem norm_periodic_le {c y : ℂ} {P : ℕ} (hP : 0 < P) (hfix : orbit c P y = y) {s : ℝ}
    (hs : 0 ≤ s) (hcs : ‖c‖ ≤ s ^ 2) : ‖y‖ ≤ 1 + s := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ z : ℂ, 1 + s < ‖z‖ → ‖z‖ < ‖z ^ 2 + c‖ := by
    intro z hz
    have h1 := norm_sub_le (z ^ 2 + c) c
    rw [add_sub_cancel_right, norm_pow] at h1
    nlinarith
  have h1 : ∀ n, ‖y‖ + (if n = 0 then 0 else ‖y ^ 2 + c‖ - ‖y‖) ≤ ‖orbit c n y‖ := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      have h3 := hstep y hcon
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [orbit]
      · rw [if_neg hn.ne'] at ih
        rw [if_neg (Nat.succ_ne_zero n)]
        have h4 := hstep (orbit c n y) (by linarith)
        exact ih.trans h4.le
  have h2 := h1 P
  rw [if_neg hP.ne', hfix] at h2
  linarith [hstep y hcon]

/-- The multiplier of a periodic point is bounded in terms of the parameter. -/
theorem norm_multiplier_le {c y : ℂ} {P : ℕ} (hP : 0 < P) (hfix : orbit c P y = y) {s : ℝ}
    (hs : 0 ≤ s) (hcs : ‖c‖ ≤ s ^ 2) : ‖deriv (orbit c P) y‖ ≤ (2 * (1 + s)) ^ P := by
  have h1 : ∀ n, ‖orbit c n y‖ ≤ 1 + s := fun n => by
    refine norm_periodic_le hP ?_ hs hcs
    rw [← orbit_add', add_comm, orbit_add', hfix]
  have h2 : ∀ n, ‖deriv (orbit c n) y‖ ≤ (2 * (1 + s)) ^ n := by
    intro n
    induction n with
    | zero => rw [show orbit c 0 = id from rfl, deriv_id, norm_one, pow_zero]
    | succ n ih =>
      rw [deriv_orbit_succ, norm_mul, norm_mul, Complex.norm_ofNat, pow_succ, mul_comm]
      have := h1 n
      gcongr
  exact h2 P

/-- The product of `λ - ω` over the multipliers `λ` of the points fixed by `f_c^P`, as a polynomial
in the parameter `c`. -/
noncomputable def multiplierPoly (P : ℕ) (ω : ℂ) : ℂ[X] :=
  (fixedPoly P).resultant (derivative (fixedPoly P) + C (C (1 - ω))) (2 ^ P) (2 ^ P)

theorem eval_multiplierPoly_roots {P : ℕ} (hP : 0 < P) (ω c : ℂ) :
    (multiplierPoly P ω).eval c = (((fixedPoly P).map (evalRingHom c)).roots.map
      fun z => deriv (orbit c P) z - ω).prod := by
  set p := (fixedPoly P).map (evalRingHom c) with hp
  have hm := fixedPoly_monic hP
  have hpm : p.Monic := hm.1.map _
  have hpd : p.natDegree = 2 ^ P := by rw [hp, hm.1.natDegree_map, hm.2]
  have h1 : (multiplierPoly P ω).eval c =
      p.resultant (derivative p + C (1 - ω)) (2 ^ P) (2 ^ P) := by
    have := resultant_map_map (fixedPoly P) (derivative (fixedPoly P) + C (C (1 - ω)))
      (2 ^ P) (2 ^ P) (evalRingHom c)
    rw [Polynomial.map_add, map_C, ← derivative_map] at this
    rw [multiplierPoly, ← coe_evalRingHom, ← this, coe_evalRingHom, eval_C]
  have h2 : (derivative p + C (1 - ω)).natDegree ≤ 2 ^ P := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_derivative_le p).trans (by omega)
  rw [h1]
  conv_lhs => rw [← hpd]
  rw [hpd, ← hpd, resultant_eq_prod_eval _ _ _ (by rw [hpd]; exact h2) (IsAlgClosed.splits p),
    hpm.leadingCoeff, one_pow, one_mul]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [eval_add, eval_C, hp, eval_derivative_fixedPoly]; ring

theorem mem_roots_fixedPoly {P : ℕ} (hP : 0 < P) (c z : ℂ) :
    z ∈ ((fixedPoly P).map (evalRingHom c)).roots ↔ orbit c P z = z := by
  rw [mem_roots ((fixedPoly_monic hP).1.map _).ne_zero, IsRoot, eval_fixedPoly, sub_eq_zero]

theorem eval_multiplierPoly {P : ℕ} (hP : 0 < P) (ω c : ℂ) :
    ∃ s : Multiset ℂ, s.card = 2 ^ P ∧ (∀ z, z ∈ s ↔ orbit c P z = z) ∧
      (multiplierPoly P ω).eval c = (s.map fun z => deriv (orbit c P) z - ω).prod := by
  refine ⟨_, ?_, mem_roots_fixedPoly hP c, eval_multiplierPoly_roots hP ω c⟩
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, (fixedPoly_monic hP).1.natDegree_map,
    (fixedPoly_monic hP).2]

theorem norm_eval_multiplierPoly_le {P : ℕ} (hP : 0 < P) {ω c : ℂ} (hω : ‖ω‖ = 1) {s : ℝ}
    (hs : 0 ≤ s) (hcs : ‖c‖ ≤ s ^ 2) :
    ‖(multiplierPoly P ω).eval c‖ ≤ ((2 * (1 + s)) ^ P + 1) ^ 2 ^ P := by
  obtain ⟨m, h1, h2, h3⟩ := eval_multiplierPoly hP ω c
  rw [h3, show ‖(m.map fun z => deriv (orbit c P) z - ω).prod‖ =
    (m.map fun z => ‖deriv (orbit c P) z - ω‖).prod by
      have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (m.map fun z => deriv (orbit c P) z - ω)
      rw [Multiset.map_map] at this; exact this]
  calc _ ≤ (m.map fun _ => (2 * (1 + s)) ^ P + 1).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun z hz => ?_
        have h4 := norm_multiplier_le hP ((h2 z).1 hz) hs hcs
        exact (norm_sub_le _ _).trans (by rw [hω]; linarith)
    _ = _ := by rw [Multiset.map_const', Multiset.prod_replicate, h1]

/-- If one multiplier is within `δ` of `ω`, the product is small. -/
theorem norm_eval_multiplierPoly_small {P : ℕ} (hP : 0 < P) {ω c y : ℂ} (hω : ‖ω‖ = 1)
    (hc : ‖c‖ ≤ 2) (hfix : orbit c P y = y) {δ : ℝ} (hδ : ‖deriv (orbit c P) y - ω‖ ≤ δ) :
    ‖(multiplierPoly P ω).eval c‖ ≤ δ * 36 ^ (P * 2 ^ (P - 1)) := by
  obtain ⟨m, h1, h2, h3⟩ := eval_multiplierPoly hP ω c
  obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem ((h2 y).2 hfix)
  have hδ0 := (norm_nonneg _).trans hδ
  have h6 : (1 : ℝ) ≤ 6 ^ P := one_le_pow₀ (by norm_num)
  rw [h3, hm', Multiset.map_cons, Multiset.prod_cons, norm_mul,
    show ‖(m'.map fun z => deriv (orbit c P) z - ω).prod‖ =
    (m'.map fun z => ‖deriv (orbit c P) z - ω‖).prod by
      have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (m'.map fun z => deriv (orbit c P) z - ω)
      rw [Multiset.map_map] at this; exact this]
  refine mul_le_mul hδ ?_ (Multiset.prod_nonneg fun r hr => by
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hr; exact norm_nonneg _) hδ0
  calc _ ≤ (m'.map fun _ => (6 : ℝ) ^ P).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun z hz => ?_
        have h4 := norm_multiplier_le hP ((h2 z).1 (by rw [hm']; exact Multiset.mem_cons_of_mem hz))
          (s := 3 / 2) (by norm_num) (hc.trans (by norm_num))
        have h5 : ((2 : ℝ) * (1 + 3 / 2)) ^ P + 1 ≤ 6 ^ P := by
          have : ∀ n : ℕ, 0 < n → (5 : ℝ) ^ n + 1 ≤ 6 ^ n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ n hn ih =>
              rw [pow_succ, pow_succ]
              have : (0 : ℝ) < 5 ^ n := by positivity
              linarith
          have h7 := this P hP
          norm_num at h7 ⊢; exact h7
        exact (norm_sub_le _ _).trans (by rw [hω]; linarith)
    _ = (6 ^ P) ^ m'.card := by rw [Multiset.map_const', Multiset.prod_replicate]
    _ ≤ (6 ^ P) ^ 2 ^ P := by
        refine pow_le_pow_right₀ h6 ?_
        rw [← h1, hm', Multiset.card_cons]; omega
    _ = _ := by
        have : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← pow_succ']; congr 1; omega
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← pow_mul, ← pow_mul, this]
        congr 1; ring

theorem natDegree_multiplierPoly_le {P : ℕ} (hP : 0 < P) {ω : ℂ} (hω : ‖ω‖ = 1) :
    (multiplierPoly P ω).natDegree ≤ P * 2 ^ (P - 1) := by
  refine natDegree_le_of_growth (C := 5 ^ (P * 2 ^ P)) (R := 1) fun x hx => ?_
  have hs1 : 1 ≤ Real.sqrt ‖x‖ := Real.one_le_sqrt.2 hx
  have hsq : Real.sqrt ‖x‖ ^ 2 = ‖x‖ := Real.sq_sqrt (norm_nonneg _)
  set s := Real.sqrt ‖x‖ with hs
  refine (norm_eval_multiplierPoly_le hP hω (by linarith) hsq.ge).trans ?_
  have h2 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : (2 * (1 + s)) ^ P + 1 ≤ (5 * s) ^ P := by
    have h3 : (2 * (1 + s)) ^ P ≤ (4 * s) ^ P :=
      pow_le_pow_left₀ (by linarith) (by linarith) P
    have h4 : ∀ n : ℕ, 0 < n → (4 * s) ^ n + 1 ≤ (5 * s) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rw [pow_one, pow_one]; linarith
      | succ n hn ih =>
        rw [pow_succ, pow_succ]
        have : 0 < (4 * s) ^ n := by positivity
        nlinarith
    linarith [h4 P hP]
  calc _ ≤ ((5 * s) ^ P) ^ 2 ^ P := by gcongr
    _ = 5 ^ (P * 2 ^ P) * (s ^ 2) ^ (P * 2 ^ (P - 1)) := by
        rw [← pow_mul, mul_pow, ← pow_mul, h2]; congr 2; ring
    _ = _ := by rw [hsq]

/-- At `c = 0` the product is not small. -/
theorem one_le_eval_multiplierPoly_zero {P : ℕ} (hP : 0 < P) {ω : ℂ} (hω : ‖ω‖ = 1) :
    1 ≤ ‖(multiplierPoly P ω).eval 0‖ := by
  obtain ⟨m, h1, h2, h3⟩ := eval_multiplierPoly hP ω 0
  rw [h3, show ‖(m.map fun z => deriv (orbit 0 P) z - ω).prod‖ =
    (m.map fun z => ‖deriv (orbit 0 P) z - ω‖).prod by
      have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (m.map fun z => deriv (orbit 0 P) z - ω)
      rw [Multiset.map_map] at this; exact this]
  have horb : ∀ (k : ℕ) (z : ℂ), orbit 0 k z = z ^ 2 ^ k := by
    intro k z
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      change orbit 0 k z ^ 2 + 0 = _
      rw [ih, add_zero, ← pow_mul, ← pow_succ]
  have hone : (1 : ℝ) = (m.map fun _ => (1 : ℝ)).prod := by simp
  rw [hone]
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le_one) fun z hz => ?_
  have h4 := (h2 z).1 hz
  have h5 : deriv (orbit 0 P) z = 2 ^ P * z ^ (2 ^ P - 1) := by rw [funext (horb P)]; simp
  have h6 : 1 < 2 ^ P := Nat.one_lt_two_pow hP.ne'
  rw [horb] at h4
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [h5, zero_pow (by omega), mul_zero, zero_sub, norm_neg, hω]
  · have h7 : z ^ (2 ^ P - 1) = 1 := by
      apply mul_right_cancel₀ hz0
      rw [← pow_succ, Nat.sub_add_cancel h6.le, h4, one_mul]
    rw [h5, h7, mul_one]
    have h8 := norm_sub_norm_le ((2 : ℂ) ^ P) ω
    rw [norm_pow, Complex.norm_ofNat, hω] at h8
    have h9 : (2 : ℝ) ≤ 2 ^ P := by exact_mod_cast h6
    linarith

/-- **Parameters with a multiplier close to `ω` are rare.**  If `S` is connected and every
parameter in it has a point fixed by `f_c^P` with multiplier within `δ` of `ω`, then `S` is small
when `δ` is small compared with `h ^ (P 2 ^ (P - 1))`. -/
theorem diameter_of_near_multiplier {P : ℕ} (hP : 0 < P) {ω : ℂ} (hω : ‖ω‖ = 1) {S : Set ℂ}
    (hS : IsPreconnected S) (hSM : ∀ c ∈ S, ‖c‖ ≤ 2) {δ h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hδ : ∀ c ∈ S, ‖(multiplierPoly P ω).eval c‖ ≤ δ * 36 ^ (P * 2 ^ (P - 1)))
    (hsmall : δ * (180 / h) ^ (P * 2 ^ (P - 1)) < 1) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖y - x‖ ≤ 2 * h * (P * 2 ^ (P - 1)) := by
  have hδ0 : 0 ≤ δ := by
    have := (norm_nonneg _).trans (hδ x hx)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have := small_on_connected (natDegree_multiplierPoly_le hP hω) hS hδ hSM
    (one_le_eval_multiplierPoly_zero hP hω) (by simp) hh ?_ hx hy
  · push_cast at this; exact this
  · refine lt_of_le_of_lt ?_ hsmall
    have h1 : 1 + 2 * 2 / h ≤ 5 / h := by
      rw [show (5 : ℝ) / h = 1 / h + 2 * 2 / h by ring]
      have : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
      linarith
    calc _ ≤ δ * 36 ^ (P * 2 ^ (P - 1)) * (5 / h) ^ (P * 2 ^ (P - 1)) := by gcongr
      _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring

end Polynomial

theorem continuous_deriv_orbit (n : ℕ) :
    Continuous fun p : ℂ × ℂ => deriv (orbit p.1 n) p.2 := by
  induction n with
  | zero =>
    have : (fun p : ℂ × ℂ => deriv (orbit p.1 0) p.2) = fun _ => 1 := by
      funext p; exact (hasDerivAt_id p.2).deriv
    rw [this]; exact continuous_const
  | succ n ih =>
    simp only [deriv_orbit_succ]
    exact (continuous_const.mul (contDiff_orbit n).continuous).mul ih

/-- The ray in the direction `e` lands at a repelling point fixed by `f_c^P`, whose multiplier is
attached to the root of unity `ω`. -/
def Attached (P q : ℕ) (e ω c : ℂ) : Prop :=
  ∃ y β, Lands c e y ∧ orbit c P y = y ∧ 1 < ‖deriv (orbit c P) y‖ ∧
    HasDrift c e ((P * q : ℕ) * Real.log 2) y β ∧ deriv (orbit c P) y / Complex.exp (β / q) = ω

section

variable {P q : ℕ} (hP : 0 < P) (hq : 0 < q) {e : ℂ} (he : ‖e‖ = 1) (hper : e ^ 2 ^ (P * q) = e)
  (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ (P * i) ≠ e)

include he in
theorem fixed_of_together {c y : ℂ} (hc : c ∈ bounded) (hy : Lands c e y) :
    Together c e (e ^ 2 ^ P) ↔ orbit c P y = y := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    have h1 := (hy.iterate hc he P).unique hz'
    rw [h1, hz.unique hy]
  · intro h
    refine ⟨y, hy, ?_⟩
    have := hy.iterate hc he P
    rwa [h] at this

include hP hq he hper hmin in
/-- The root of unity is locally constant. -/
theorem attached_stable {c₀ y₀ β₀ : ℂ} (hc₀ : c₀ ∈ bounded) (hy₀ : Lands c₀ e y₀)
    (hfix : orbit c₀ P y₀ = y₀) (hl : 1 < ‖deriv (orbit c₀ P) y₀‖)
    (hβ₀ : HasDrift c₀ e ((P * q : ℕ) * Real.log 2) y₀ β₀) :
    ∀ᶠ c in 𝓝[bounded] c₀, ∀ y β, Lands c e y → HasDrift c e ((P * q : ℕ) * Real.log 2) y β →
      orbit c P y = y ∧ 1 < ‖deriv (orbit c P) y‖ ∧
      deriv (orbit c P) y / Complex.exp (β / q) =
        deriv (orbit c₀ P) y₀ / Complex.exp (β₀ / q) := by
  have hn : 0 < P * q := Nat.mul_pos hP hq
  have hl' : 1 < ‖deriv (orbit c₀ (P * q)) y₀‖ := by
    rw [deriv_orbit_mul_of_fixed hfix, norm_pow]; exact one_lt_pow₀ hl hq.ne'
  have hne1 : deriv (orbit c₀ (P * q)) y₀ ≠ 1 := by
    intro h; rw [h, norm_one] at hl'; exact lt_irrefl _ hl'
  have he' : ‖e ^ 2 ^ P‖ = 1 := by rw [norm_pow, he, one_pow]
  have hper' : (e ^ 2 ^ P) ^ 2 ^ (P * q) = e ^ 2 ^ P := by
    rw [← pow_mul, mul_comm, pow_mul, hper]
  have hy₀' : Lands c₀ (e ^ 2 ^ P) y₀ := by
    have := hy₀.iterate hc₀ he P
    rwa [hfix] at this
  have h1 := together_locally_constant hc₀ he he' hn hper hper'
    (fun y hy => by rw [hy.unique hy₀]; exact hne1)
    (fun y hy => by rw [hy.unique hy₀']; exact hne1)
  set ω : ℂ × ℂ × ℂ → ℂ := fun p => deriv (orbit p.1 P) p.2.1 / Complex.exp (p.2.2 / q) with hω
  have hcont : Continuous ω := by
    refine ((continuous_deriv_orbit P).comp (f := fun p : ℂ × ℂ × ℂ => (p.1, p.2.1))
      (by fun_prop)).div (by fun_prop) fun p => Complex.exp_ne_zero _
  have hroot₀ := (multiplier_near_satellite_root hc₀ hP hq hfix he hper hmin hy₀ hβ₀).1
  have hfin : ({z : ℂ | z ^ q = 1} \ {ω (c₀, y₀, β₀)}).Finite := by
    refine Set.Finite.subset ?_ sdiff_subset
    refine (Polynomial.nthRoots q (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots hq] using hz
  have h2 : ∀ᶠ p in 𝓝 (c₀, y₀, β₀), ω p ∉ {z : ℂ | z ^ q = 1} \ {ω (c₀, y₀, β₀)} :=
    hcont.continuousAt.eventually (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have h3 : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (c₀, y₀, β₀), 1 < ‖deriv (orbit p.1 P) p.2.1‖ := by
    have : Continuous fun p : ℂ × ℂ × ℂ => ‖deriv (orbit p.1 P) p.2.1‖ :=
      ((continuous_deriv_orbit P).comp (f := fun p : ℂ × ℂ × ℂ => (p.1, p.2.1))
        (by fun_prop)).norm
    exact this.continuousAt.eventually (lt_mem_nhds hl)
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  have h5 : ∀ᶠ c in 𝓝[bounded] c₀, dist c c₀ < ε :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds c₀ hε)
  filter_upwards [h1, h5, landing_stable hc₀ he hn hper hy₀ hl' hε,
    drift_continuous hc₀ he hn hper hy₀ hl' hβ₀ (half_pos hε), self_mem_nhdsWithin]
    with c k1 k2 ⟨y', k3, k3'⟩ k4 hc y β hy hβ
  obtain rfl := k3'.unique hy
  have k5 := (fixed_of_together he hc hy).1 (k1.2 ⟨y₀, hy₀, hy₀'⟩)
  have k6 := @h4 (c, y', β) (by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt k2 (max_lt ?_ ?_)
    · rw [dist_eq_norm]; exact k3
    · rw [dist_eq_norm]; exact (k4 _ _ hy hβ).trans_lt (half_lt_self hε))
  refine ⟨k5, k6.2, ?_⟩
  by_contra hne
  exact k6.1 ⟨(multiplier_near_satellite_root hc hP hq k5 he hper hmin hy hβ).1, hne⟩

include hP hq he hper hmin in
/-- **The parameters attached to one root of unity form a piece of the Mandelbrot set**: an open
set whose boundary consists of parameters with a multiplier one, so it is finite. -/
theorem isPiece_attached {c : QuadraticTwinMLC.mandelbrot} {ω : ℂ}
    (hc : Attached P q e ω c) :
    IsPiece c {x : QuadraticTwinMLC.mandelbrot | Attached P q e ω x} ∧
      closure {x : QuadraticTwinMLC.mandelbrot | Attached P q e ω x} \
        {x : QuadraticTwinMLC.mandelbrot | Attached P q e ω x} ⊆
          Subtype.val ⁻¹' tangent (P * q) := by
  have hn : 0 < P * q := Nat.mul_pos hP hq
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  have hstab : ∀ x : QuadraticTwinMLC.mandelbrot, ∀ y β, Lands (x : ℂ) e y →
      orbit (x : ℂ) P y = y → 1 < ‖deriv (orbit (x : ℂ) P) y‖ →
      HasDrift (x : ℂ) e ((P * q : ℕ) * Real.log 2) y β →
      ∀ᶠ w : QuadraticTwinMLC.mandelbrot in 𝓝 x,
        Attached P q e (deriv (orbit (x : ℂ) P) y / Complex.exp (β / q)) w := by
    intro x y β hy hfix hl hβ
    have h1 := attached_stable hP hq he hper hmin (mem_bounded x) hy hfix hl hβ
    rw [← hEq, nhdsWithin_eq_map_subtype_coe x.2, eventually_map] at h1
    filter_upwards [h1] with w hw
    obtain ⟨y', -, -, hy'⟩ := ray_lands (mem_bounded w) he hn hper
    obtain ⟨β', hβ', -⟩ := exists_drift (mem_bounded w) he hper hy'
    obtain ⟨k1, k2, k3⟩ := hw y' β' hy' hβ'
    exact ⟨y', β', hy', k1, k2, hβ', k3⟩
  suffices h : closure {x : QuadraticTwinMLC.mandelbrot | Attached P q e ω x} \
      {x : QuadraticTwinMLC.mandelbrot | Attached P q e ω x} ⊆ Subtype.val ⁻¹' tangent (P * q) by
    refine ⟨⟨isOpen_iff_mem_nhds.2 ?_, hc, ((tangent_finite hn).preimage
      Subtype.val_injective.injOn).subset h⟩, h⟩
    rintro x ⟨y, β, hy, hfix, hl, hβ, rfl⟩
    exact hstab x y β hy hfix hl hβ
  · rintro x ⟨hx, hxU⟩
    change (x : ℂ) ∈ tangent (P * q)
    by_contra hxT
    refine hxU ?_
    have hxb := mem_bounded x
    have he' : ‖e ^ 2 ^ P‖ = 1 := by rw [norm_pow, he, one_pow]
    have hper' : (e ^ 2 ^ P) ^ 2 ^ (P * q) = e ^ 2 ^ P := by
      rw [← pow_mul, mul_comm, pow_mul, hper]
    obtain ⟨y, -, -, hy⟩ := ray_lands hxb he hn hper
    obtain ⟨β, hβ, -⟩ := exists_drift hxb he hper hy
    have hd : deriv (orbit (x : ℂ) (P * q)) y ≠ 1 := fun h => hxT ⟨y, Lands.fixed hxb he hper hy, h⟩
    have hrep := Lands.repelling hxb he hn hper hy hd
    have h1 := together_locally_constant hxb he he' hn hper hper'
      (fun z (hz : Lands (x : ℂ) e z) h => hxT ⟨z, hz.fixed hxb he hper, h⟩)
      (fun z (hz : Lands (x : ℂ) (e ^ 2 ^ P) z) h => hxT ⟨z, hz.fixed hxb he' hper', h⟩)
    rw [← hEq, nhdsWithin_eq_map_subtype_coe x.2, eventually_map] at h1
    have hfreq := mem_closure_iff_frequently.1 hx
    have hfix : orbit (x : ℂ) P y = y := by
      obtain ⟨w, hw, hw'⟩ := (hfreq.and_eventually h1).exists
      obtain ⟨y', β', k1, k2, -⟩ := hw
      exact (fixed_of_together he hxb hy).1 (hw'.1 ((fixed_of_together he (mem_bounded w) k1).2 k2))
    have hl : 1 < ‖deriv (orbit (x : ℂ) P) y‖ := by
      by_contra hcon
      push Not at hcon
      rw [deriv_orbit_mul_of_fixed hfix, norm_pow] at hrep
      exact absurd hrep (not_lt.2 (pow_le_one₀ (norm_nonneg _) hcon))
    obtain ⟨w, ⟨y₁, β₁, k1, k2, k3, k4, k5⟩, y₂, β₂, m1, m2, m3, m4, m5⟩ :=
      (hfreq.and_eventually (hstab x y β hy hfix hl hβ)).exists
    obtain rfl := k1.unique m1
    obtain rfl := k4.unique m4
    exact ⟨y, β, hy, hfix, hl, hβ, m5.symm.trans k5⟩

include hP hq he hper hmin in
/-- **A small piece at a fast satellite step.**  All its parameters are attached to the same root
of unity. -/
theorem exists_small_piece {c : QuadraticTwinMLC.mandelbrot} {y : ℂ}
    (hy : Lands (c : ℂ) e y) (hfix : orbit (c : ℂ) P y = y)
    (hl : 1 < ‖deriv (orbit (c : ℂ) P) y‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfast : 12 * P * (360 * (P * 2 ^ (P - 1)) / ε) ^ (P * 2 ^ (P - 1)) < q) :
    ∃ (U : Set QuadraticTwinMLC.mandelbrot) (ω : ℂ), IsPiece c U ∧ IsPreconnected (closure U) ∧
      (∀ x ∈ U, Attached P q e ω x) ∧ closure U \ U ⊆ Subtype.val ⁻¹' tangent (P * q) ∧
      ∀ x ∈ closure U, ‖(x : ℂ) - c‖ ≤ ε := by
  have hcb := mem_bounded c
  obtain ⟨β, hβ, -⟩ := exists_drift hcb he hper hy
  set ω := deriv (orbit (c : ℂ) P) y / Complex.exp (β / q) with hω
  have hatt : Attached P q e ω c := ⟨y, β, hy, hfix, hl, hβ, rfl⟩
  haveI : PreconnectedSpace QuadraticTwinMLC.mandelbrot :=
    Subtype.preconnectedSpace MandelbrotConnected.mandelbrot_isConnected.isPreconnected
  obtain ⟨hpiece, hbdry⟩ := isPiece_attached hP hq he hper hmin hatt
  obtain ⟨U, hUW, hU, hUc, hUb⟩ := hpiece.exists_connected_boundary
  have hωq := (multiplier_near_satellite_root hcb hP hq hfix he hper hmin hy hβ).1
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωq hq.ne'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hP0 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hD1 : (1 : ℝ) ≤ P * 2 ^ (P - 1) := by
    have : (1 : ℝ) ≤ 2 ^ (P - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  set D : ℝ := P * 2 ^ (P - 1) with hD
  have h6 : 6 * P ≤ q := by
    have h1 : (1 : ℝ) ≤ (360 * D / ε) ^ (P * 2 ^ (P - 1)) := by
      refine one_le_pow₀ ?_
      rw [le_div_iff₀ hε]; nlinarith
    have h2 : (6 : ℝ) * P ≤ q := by nlinarith
    exact_mod_cast h2
  have hbound : ∀ x ∈ closure U, ‖(multiplierPoly P ω).eval (x : ℂ)‖ ≤
      12 * P / q * 36 ^ (P * 2 ^ (P - 1)) := by
    have hcl : IsClosed {x : QuadraticTwinMLC.mandelbrot | ‖(multiplierPoly P ω).eval (x : ℂ)‖ ≤
        12 * P / q * 36 ^ (P * 2 ^ (P - 1))} :=
      isClosed_le ((multiplierPoly P ω).continuous.comp continuous_subtype_val).norm
        continuous_const
    refine fun x hx => closure_minimal ?_ hcl hx
    intro x hx
    obtain ⟨y', β', k1, k2, -, k4, k5⟩ := hUW hx
    have k6 := (multiplier_near_satellite_root (mem_bounded x) hP hq k2 he hper hmin k1 k4).2 h6
    rw [k5] at k6
    exact norm_eval_multiplierPoly_small hP hω1 (CutpointSeparation.norm_le_two x.2) k2 k6
  refine ⟨U, ω, hU, hUc, fun x hx => hUW hx, hUb.trans hbdry, fun x hx => ?_⟩
  have hfin := diameter_of_near_multiplier (P := P) hP hω1 (S := Subtype.val '' closure U)
    (hUc.image _ continuous_subtype_val.continuousOn)
    (by rintro _ ⟨x, -, rfl⟩; exact CutpointSeparation.norm_le_two x.2)
    (δ := 12 * P / q) (h := ε / (2 * D)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
    (by rintro _ ⟨x, hx, rfl⟩; exact hbound x hx)
    (by
      rw [show 180 / (ε / (2 * D)) = 360 * D / ε by field_simp; norm_num, div_mul_eq_mul_div,
        div_lt_one hq0]
      exact hfast)
    (x := (c : ℂ)) (y := x) ⟨c, subset_closure hU.2.1, rfl⟩ ⟨x, hx, rfl⟩
  refine hfin.trans (le_of_eq ?_)
  rw [← hD]; field_simp

include hP hq he hper hmin in
/-- **Small connected neighborhoods at a fast satellite step.** -/
theorem exists_small_connected_nhds {c : QuadraticTwinMLC.mandelbrot} {y : ℂ}
    (hy : Lands (c : ℂ) e y) (hfix : orbit (c : ℂ) P y = y)
    (hl : 1 < ‖deriv (orbit (c : ℂ) P) y‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfast : 12 * P * (360 * (P * 2 ^ (P - 1)) / ε) ^ (P * 2 ^ (P - 1)) < q) :
    ∃ N ∈ 𝓝 c, IsConnected N ∧ ∀ x ∈ N, ‖(x : ℂ) - c‖ ≤ ε := by
  obtain ⟨U, -, hU, hUc, -, -, hUs⟩ :=
    exists_small_piece hP hq he hper hmin hy hfix hl hε hε1 hfast
  exact ⟨closure U, Filter.mem_of_superset (hU.1.mem_nhds hU.2.1) subset_closure,
    ⟨⟨c, subset_closure hU.2.1⟩, hUc⟩, hUs⟩

end

/-- `c` has satellite steps that are fast to every order: for each `ε` some ray has exact period
`q` under some iterate `f_c^P`, lands at a repelling point fixed by `f_c^P`, and `q` is larger than
an explicit bound in terms of `P` and `ε`. -/
def FastSatellite (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (P q : ℕ) (e y : ℂ), 0 < P ∧ 0 < q ∧ ‖e‖ = 1 ∧
    e ^ 2 ^ (P * q) = e ∧ (∀ i, 0 < i → i < q → e ^ 2 ^ (P * i) ≠ e) ∧ Lands c e y ∧
    orbit c P y = y ∧ 1 < ‖deriv (orbit c P) y‖ ∧
    12 * P * (360 * (P * 2 ^ (P - 1)) / ε) ^ (P * 2 ^ (P - 1)) < (q : ℝ)

/-- **Fast satellite parameters.**  Such a parameter has a decreasing basis of connected
neighborhoods in the Mandelbrot set whose diameters tend to zero. -/
theorem shrinking_connected_nhds_of_fastSatellite (c : QuadraticTwinMLC.mandelbrot)
    (h : FastSatellite c) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  refine CutpointSeparation.exists_shrinking_connected_nhds fun W hW => ?_
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨P, q, e, y, hP, hq, he, hper, hmin, hy, hfix, hl, hfast⟩ :=
    h (min 1 (r / 2)) (by positivity) (min_le_left _ _)
  obtain ⟨N, hN, hNc, hNs⟩ := exists_small_connected_nhds hP hq he hper hmin hy hfix hl
    (by positivity) (min_le_left _ _) hfast
  refine ⟨N, hN, hNc, fun x hx => hrW ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  have h1 := (hNs x hx).trans (min_le_right _ _)
  linarith

end FastSatellites
