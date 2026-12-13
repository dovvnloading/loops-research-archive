import PrimeEndSectorFilters

/-!
# Sharp connected inverse-diameter bound for quadratic iterates

No univalence, expansion, or distance from the critical point is
assumed. Connectedness produces an equidistant intermediate point.
The normalization by 4 is sharp for the Chebyshev interval.
-/

namespace QuadraticConnectedInverseDiameter

open Set Metric

/-- A connected carrier contains a point equidistant from any two
of its points. This uses preconnectedness, not path connectivity. -/
theorem preconnected_equidistant {X : Type*} [MetricSpace X]
    (S : Set X) (hS : IsPreconnected S) (x y : X)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ z ∈ S, dist z x = dist z y := by
  by_cases he : x = y
  · exact ⟨x,hx,by rw [he]⟩
  · by_contra hn
    let U : Set X := {z | dist z x < dist z y}
    let V : Set X := {z | dist z y < dist z x}
    have hU : IsOpen U := isOpen_lt
      (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have hV : IsOpen V := isOpen_lt
      (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have hcover : S ⊆ U ∪ V := by
      intro z hz
      rcases lt_trichotomy (dist z x) (dist z y) with h | h | h
      · exact Or.inl h
      · exact False.elim (hn ⟨z,hz,h⟩)
      · exact Or.inr h
    have hxU : x ∈ U := by
      change dist x x < dist x y
      rw [dist_self]
      exact dist_pos.mpr he
    have hyV : y ∈ V := by
      change dist y y < dist y x
      rw [dist_self]
      exact dist_pos.mpr (Ne.symm he)
    obtain ⟨z,_,hzU,hzV⟩ := hS U V hU hV hcover
      ⟨x,hx,hxU⟩ ⟨y,hy,hyV⟩
    change dist z x < dist z y at hzU
    change dist z y < dist z x at hzV
    exact (lt_asymm hzU) hzV

/-- The critical cancellation factorization, in the actual metric. -/
theorem quadratic_distance_factor (c z w : ℂ) :
    dist (QuadraticEscape.orbit c 1 z) (QuadraticEscape.orbit c 1 w) =
      dist z w * ‖z+w‖ := by
  simp only [dist_eq_norm]
  change ‖z^2+c-(w^2+c)‖ = ‖z-w‖ * ‖z+w‖
  rw [show z^2+c-(w^2+c) = (z-w)*(z+w) by ring,norm_mul]

/-- For every pair of source points, a possibly different pair
witnesses the sharp inverse-diameter inequality. -/
theorem quadratic_connected_inverse_witness (c : ℂ) (S : Set ℂ)
    (hS : IsPreconnected S) (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, (dist x y / 4)^2 ≤
      dist (QuadraticEscape.orbit c 1 a) (QuadraticEscape.orbit c 1 b) / 4 := by
  obtain ⟨z,hz,heq⟩ := preconnected_equidistant S hS x y hx hy
  have ht := dist_triangle x z y
  rw [dist_comm x z,← heq] at ht
  have hhalf : dist x y / 2 ≤ dist z x := by linarith
  have hhalf' : dist x y / 2 ≤ dist z y := by rwa [← heq]
  have hsum : dist x y ≤ ‖z+x‖ + ‖z+y‖ := by
    rw [dist_eq_norm]
    rw [show x-y = (z+x)-(z+y) by ring]
    exact norm_sub_le _ _
  by_cases hbig : dist x y / 2 ≤ ‖z+x‖
  · refine ⟨z,hz,x,hx,?_⟩
    rw [quadratic_distance_factor]
    have hmul := mul_le_mul hhalf hbig
      (by positivity : 0 ≤ dist x y / 2) (dist_nonneg : 0 ≤ dist z x)
    nlinarith only [hmul]
  · have hbig' : dist x y / 2 ≤ ‖z+y‖ := by linarith
    refine ⟨z,hz,y,hy,?_⟩
    rw [quadratic_distance_factor]
    have hmul := mul_le_mul hhalf' hbig'
      (by positivity : 0 ≤ dist x y / 2) (dist_nonneg : 0 ≤ dist z y)
    nlinarith only [hmul]

/-- The exact power form avoids fractional powers and preserves the
optimal normalization at every iterate. -/
theorem quadratic_iterate_connected_inverse_witness (c : ℂ) (S : Set ℂ)
    (hS : IsPreconnected S) (n : ℕ) (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, (dist x y / 4)^(2^n) ≤
      dist (QuadraticEscape.orbit c n a) (QuadraticEscape.orbit c n b) / 4 := by
  induction n with
  | zero =>
    exact ⟨x,hx,y,hy,by simp [QuadraticEscape.orbit]⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,hbound⟩ := ih
    let F := QuadraticEscape.orbit c n
    have hpre : IsPreconnected (F '' S) :=
      hS.image F (LoopsSaturatedTelescope.quadratic_orbit_continuous c n).continuousOn
    obtain ⟨u,hu,v,hv,hstep⟩ := quadratic_connected_inverse_witness c (F '' S)
      hpre (F a) (F b) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨q,hq,rfl⟩ := hv
    refine ⟨p,hp,q,hq,?_⟩
    calc
      (dist x y / 4)^(2^(n+1)) = ((dist x y / 4)^(2^n))^2 := by
        rw [pow_succ (2:ℕ) n,pow_mul]
      _ ≤ (dist (F a) (F b) / 4)^2 :=
        pow_le_pow_left₀ (by positivity) hbound 2
      _ ≤ dist (QuadraticEscape.orbit c (n+1) p)
          (QuadraticEscape.orbit c (n+1) q) / 4 := by
        rw [LoopsSaturatedTelescope.quadratic_orbit_add c n 1 p,
          LoopsSaturatedTelescope.quadratic_orbit_add c n 1 q]
        exact hstep

/-- Pairwise target diameter control implies a uniform source bound,
even across critical and multiply ramified fibers. -/
theorem quadratic_iterate_connected_inverse_bound (c : ℂ) (S : Set ℂ)
    (hS : IsPreconnected S) (n : ℕ) (δ : ℝ)
    (himage : ∀ a ∈ S, ∀ b ∈ S,
      dist (QuadraticEscape.orbit c n a) (QuadraticEscape.orbit c n b) ≤ δ)
    (x y : ℂ) (hx : x ∈ S) (hy : y ∈ S) :
    (dist x y / 4)^(2^n) ≤ δ / 4 := by
  obtain ⟨a,ha,b,hb,hbound⟩ :=
    quadratic_iterate_connected_inverse_witness c S hS n x y hx hy
  exact hbound.trans (div_le_div_of_nonneg_right (himage a ha b hb) (by norm_num))

/-- The zero image-diameter special case recovers singleton connected
fibers, now as the zero-scale limit of a quantitative bound. -/
theorem quadratic_connected_zero_diameter (c : ℂ) (S : Set ℂ)
    (hS : IsPreconnected S) (n : ℕ)
    (himage : ∀ a ∈ S, ∀ b ∈ S,
      QuadraticEscape.orbit c n a = QuadraticEscape.orbit c n b) :
    S.Subsingleton := by
  intro x hx y hy
  have h := quadratic_iterate_connected_inverse_bound c S hS n 0
    (fun a ha b hb => by rw [himage a ha b hb,dist_self]) x y hx hy
  by_contra hne
  have hp : 0 < (dist x y / 4)^(2^n) := pow_pos (div_pos (dist_pos.mpr hne) (by norm_num)) _
  norm_num at h
  exact (not_lt_of_ge h) hp

/-- The real Chebyshev interval remains in itself under every iterate. -/
theorem chebyshev_interval_forward (n : ℕ) (x : ℝ)
    (hx : x ∈ Icc (-2:ℝ) 2) :
    ∃ y ∈ Icc (-2:ℝ) 2, QuadraticEscape.orbit (-2:ℂ) n (x:ℂ) = (y:ℂ) := by
  induction n with
  | zero => exact ⟨x,hx,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,heq⟩ := ih
    have hyl : -2 ≤ y := hy.1
    have hyu : y ≤ 2 := hy.2
    have hs : y^2 ≤ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ 2-y by linarith) (show 0 ≤ y+2 by linarith)]
    refine ⟨y^2-2,⟨by nlinarith [sq_nonneg y],by linarith⟩,?_⟩
    change (QuadraticEscape.orbit (-2:ℂ) n (x:ℂ))^2+(-2) = ((y^2-2:ℝ):ℂ)
    rw [heq]
    push_cast <;> ring

/-- Sharpness at every clock: the actual c=-2 interval has source
diameter 4 and every image pair has distance at most 4. Together with
the witness theorem this also gives equality of the image diameter. -/
theorem chebyshev_sharp_normalization (n : ℕ) :
    ∃ S : Set ℂ, IsPreconnected S ∧ (-2:ℂ) ∈ S ∧ (2:ℂ) ∈ S ∧
      (∀ a ∈ S, ∀ b ∈ S,
        dist (QuadraticEscape.orbit (-2:ℂ) n a) (QuadraticEscape.orbit (-2:ℂ) n b) ≤ 4) ∧
      (dist (-2:ℂ) (2:ℂ) / 4)^(2^n) = 1 := by
  let S := Complex.ofReal '' Icc (-2:ℝ) 2
  have hpre : IsPreconnected S :=
    isPreconnected_Icc.image Complex.ofReal Complex.continuous_ofReal.continuousOn
  refine ⟨S,hpre,?_,?_,?_,?_⟩
  · exact ⟨-2,by norm_num,by norm_num⟩
  · exact ⟨2,by norm_num,by norm_num⟩
  · rintro a ⟨x,hx,rfl⟩ b ⟨y,hy,rfl⟩
    obtain ⟨u,hu,heu⟩ := chebyshev_interval_forward n x hx
    obtain ⟨v,hv,hev⟩ := chebyshev_interval_forward n y hy
    rw [heu,hev,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr
    exact ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
  · have hd : dist (-2:ℂ) (2:ℂ) = 4 := by
      calc
        dist (-2:ℂ) (2:ℂ) = dist ((-2:ℝ):ℂ) ((2:ℝ):ℂ) := by norm_num
        _ = 4 := by
          rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
          norm_num
    rw [hd]
    norm_num

end QuadraticConnectedInverseDiameter
