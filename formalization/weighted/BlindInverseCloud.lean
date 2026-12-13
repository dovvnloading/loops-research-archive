import QuadraticMixedSusceptibilityMLC

/-!
# Blind inverse clouds of actual quadratic polynomials

Every leaf is an actual inverse of z²+c, with multiplicity, even at a
critical collision. The terminal seed is arbitrary. The third generation
stabilizes the second, fourth and sixth harmonic moments. Depth two is
provably insufficient when both seed and similarity are unknown.

The main quantitative interface uses a centered second moment and its
quartic defect, without dividing by the second moment. It is stable even
at c=0 when the two chart scales stay bounded and bounded away from zero.
-/

namespace BlindInverseCloud

noncomputable section

/-- Either square root is allowed; the average uses both signs. -/
def root (c w : ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (w-c) (by norm_num : 0 < (2 : ℕ)))

theorem root_sq (c w : ℂ) : (root c w)^2 = w-c :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (w-c) (by norm_num : 0 < (2 : ℕ)))

/-- Exactly the normalized empirical average of the 2^n inverse leaves.
Coincident leaves are counted separately. No landing theorem is used. -/
def average (c : ℂ) (g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, w => g w
  | n+1, w => (average c g n (root c w) + average c g n (-root c w))/2

theorem average_one_eq_pair (c w r : ℂ) (g : ℂ → ℂ)
    (hr : r^2 = w-c) :
    average c g 1 w = (g r + g (-r))/2 := by
  have h := root_sq c w
  have hz : (root c w-r)*(root c w+r) = 0 := by
    calc
      _ = (root c w)^2-r^2 := by ring
      _ = 0 := by rw [h, hr, sub_self]
  rcases mul_eq_zero.mp hz with hleft | hright
  · have he := sub_eq_zero.mp hleft
    simp [average, he]
  · have he : root c w = -r := by
      calc
        _ = (root c w+r)-r := by ring
        _ = -r := by rw [hright]; ring
    simp [average, he, add_comm]

/-- A change of the integrand by an affine map commutes with averaging. -/
theorem average_affine (c a b : ℂ) (g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => a*g z+b) n w = a*average c g n w+b := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [average, ih]
    ring

theorem mean_succ (c : ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => z) (n+1) w = 0 := by
  induction n generalizing w with
  | zero => simp [average]
  | succ n ih =>
    change (average c (fun z => z) (n+1) (root c w) +
      average c (fun z => z) (n+1) (-root c w))/2 = 0
    rw [ih, ih]
    ring

theorem one_second (c w : ℂ) :
    average c (fun z => z^2) 1 w = w-c := by
  calc
    _ = (root c w)^2 := by simp only [average]; ring
    _ = w-c := root_sq c w

theorem one_fourth (c w : ℂ) :
    average c (fun z => z^4) 1 w = (w-c)^2 := by
  calc
    _ = ((root c w)^2)^2 := by simp only [average]; ring
    _ = _ := by rw [root_sq]

theorem one_sixth (c w : ℂ) :
    average c (fun z => z^6) 1 w = (w-c)^3 := by
  calc
    _ = ((root c w)^2)^3 := by simp only [average]; ring
    _ = _ := by rw [root_sq]

theorem second_at_two (c : ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => z^2) (n+2) w = -c := by
  induction n generalizing w with
  | zero =>
    change (average c (fun z => z^2) 1 (root c w) +
      average c (fun z => z^2) 1 (-root c w))/2 = -c
    rw [one_second, one_second]
    ring
  | succ n ih =>
    change (average c (fun z => z^2) (n+2) (root c w) +
      average c (fun z => z^2) (n+2) (-root c w))/2 = -c
    rw [ih, ih]
    ring

/-- At depth two the fourth moment still remembers the seed. -/
theorem two_fourth (c w : ℂ) :
    average c (fun z => z^4) 2 w = w-c+c^2 := by
  change (average c (fun z => z^4) 1 (root c w) +
    average c (fun z => z^4) 1 (-root c w))/2 = _
  rw [one_fourth, one_fourth]
  calc
    _ = (root c w)^2+c^2 := by ring
    _ = _ := by rw [root_sq]

theorem fourth_at_three (c : ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => z^4) (n+3) w = c^2-c := by
  induction n generalizing w with
  | zero =>
    change (average c (fun z => z^4) 2 (root c w) +
      average c (fun z => z^4) 2 (-root c w))/2 = _
    rw [two_fourth, two_fourth]
    ring
  | succ n ih =>
    change (average c (fun z => z^4) (n+3) (root c w) +
      average c (fun z => z^4) (n+3) (-root c w))/2 = _
    rw [ih, ih]
    ring

theorem two_sixth (c w : ℂ) :
    average c (fun z => z^6) 2 w = -3*c*(w-c)-c^3 := by
  change (average c (fun z => z^6) 1 (root c w) +
    average c (fun z => z^6) 1 (-root c w))/2 = _
  rw [one_sixth, one_sixth]
  calc
    _ = -3*c*(root c w)^2-c^3 := by ring
    _ = _ := by rw [root_sq]

theorem sixth_at_three (c : ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => z^6) (n+3) w = 3*c^2-c^3 := by
  induction n generalizing w with
  | zero =>
    change (average c (fun z => z^6) 2 (root c w) +
      average c (fun z => z^6) 2 (-root c w))/2 = _
    rw [two_sixth, two_sixth]
    ring
  | succ n ih =>
    change (average c (fun z => z^6) (n+3) (root c w) +
      average c (fun z => z^6) (n+3) (-root c w))/2 = _
    rw [ih, ih]
    ring

/-- Central moment in the observation chart z ↦ a*z+b. -/
def centered (c a b : ℂ) (n : ℕ) (w : ℂ) (k : ℕ) : ℂ :=
  average c (fun z => (a*z+b-average c (fun t => a*t+b) n w)^k) n w

theorem centroid (c a b : ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => a*z+b) (n+1) w = b := by
  rw [average_affine c a b (fun z => z), mean_succ]
  ring

theorem centered_scale (c a b : ℂ) (n : ℕ) (w : ℂ) (k : ℕ) :
    centered c a b (n+1) w k = a^k*average c (fun z => z^k) (n+1) w := by
  unfold centered
  rw [centroid]
  simp only [add_sub_cancel_right, mul_pow]
  simpa only [add_zero] using
    average_affine c (a^k) 0 (fun z => z^k) (n+1) w

theorem observed_moments (c a b : ℂ) (n : ℕ) (w : ℂ) :
    centered c a b (n+3) w 2 = a^2*(-c) ∧
    centered c a b (n+3) w 4 = a^4*(c^2-c) ∧
    centered c a b (n+3) w 6 = a^6*(3*c^2-c^3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [centered_scale c a b (n+2), second_at_two c (n+1)]
  · rw [centered_scale c a b (n+2), fourth_at_three]
  · rw [centered_scale c a b (n+2), sixth_at_three]

/-- Exact whole-cloud aliasing at depth two, not just moment aliasing.
The arbitrary test function means the assertion includes multiplicities. -/
theorem one_step_similarity (c a v : ℂ) (g : ℂ → ℂ) :
    average (a^2*c) g 1 (a^2*v) = average c (fun z => g (a*z)) 1 v := by
  rw [average_one_eq_pair (a^2*c) (a^2*v) (a*root c v) g
      (by rw [mul_pow, root_sq]; ring)]
  change (g (a*root c v)+g (-(a*root c v)))/2 =
    (g (a*root c v)+g (a*(-root c v)))/2
  rw [mul_neg]

theorem two_step_similarity (c a w : ℂ) (g : ℂ → ℂ) :
    average (a^2*c) g 2 (a^4*(w-c)+a^2*c) =
      average c (fun z => g (a*z)) 2 w := by
  let d := a^2*c
  change average d g 2 (a^4*(w-c)+d) = _
  calc
    _ = average d (average d g 1) 1 (a^4*(w-c)+d) := rfl
    _ = (average d g 1 (a^2*root c w) +
          average d g 1 (-(a^2*root c w)))/2 := by
      apply average_one_eq_pair
      rw [mul_pow, root_sq]
      ring
    _ = average c (fun z => g (a*z)) 2 w := by
      dsimp only [d]
      rw [show -(a^2*root c w) = a^2*(-root c w) by ring,
          one_step_similarity, one_step_similarity] <;> rfl

theorem two_step_any_nonzero_parameters (c d w : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ a w' : ℂ, a ≠ 0 ∧
      ∀ g : ℂ → ℂ, average d g 2 w' = average c (fun z => g (a*z)) 2 w := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (d/c) (by norm_num : 0 < (2 : ℕ))
  have hdc : a^2*c = d := (eq_div_iff hc).mp ha
  have hane : a ≠ 0 := by
    intro hz
    apply hd
    rw [← hdc, hz]
    ring
  refine ⟨a, a^4*(w-c)+d, hane, ?_⟩
  intro g
  rw [← hdc]
  exact two_step_similarity c a w g

/-- Oriented decoder; the totalized value at a zero second moment is zero. -/
def decode (x y : ℂ) : ℂ := x^2/(x^2-y)

theorem decode_scaled (c a : ℂ) (ha : a ≠ 0) :
    decode (a^2*(-c)) (a^4*(c^2-c)) = c := by
  have h : (a^2*(-c))^2-a^4*(c^2-c) = a^4*c := by ring
  unfold decode
  rw [h]
  by_cases hc : c = 0
  · simp [hc]
  · apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ ha) hc)).mpr
    ring

theorem decode_cloud (c a b : ℂ) (ha : a ≠ 0) (n : ℕ) (w : ℂ) :
    decode (centered c a b (n+3) w 2) (centered c a b (n+3) w 4) = c := by
  obtain ⟨h2,h4,_⟩ := observed_moments c a b n w
  rw [h2,h4]
  exact decode_scaled c a ha

/-- Only the magnitudes of the three moments enter these two real readings. -/
def intensity (x y z : ℂ) : ℝ × ℝ :=
  (Complex.normSq (y/x^2), Complex.normSq (z/x^3))

def radial (u : ℂ) : ℝ × ℝ :=
  (Complex.normSq (1-u), Complex.normSq (1-3*u))

def parameterIntensity (c : ℂ) : ℝ × ℝ :=
  if c = 0 then (0,0) else radial c⁻¹

theorem radial_expansion (u : ℂ) :
    radial u =
      (1-2*u.re+u.re^2+u.im^2, 1-6*u.re+9*u.re^2+9*u.im^2) := by
  apply Prod.ext
  · change Complex.normSq (1-u) = _
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] <;> ring
  · change Complex.normSq (1-3*u) = _
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem radial_ne_zero (u : ℂ) : radial u ≠ (0,0) := by
  intro h
  rw [radial_expansion] at h
  have hA := congrArg Prod.fst h
  have hB := congrArg Prod.snd h
  simp only [Prod.fst, Prod.snd] at hA hB
  have hx : u.re = 2/3 := by linarith only [hA,hB]
  rw [hx] at hA
  nlinarith only [hA, sq_nonneg u.im]

theorem radial_eq_imp (u v : ℂ) (h : radial u = radial v) :
    v = u ∨ v = (starRingEnd ℂ) u := by
  rw [radial_expansion, radial_expansion] at h
  have hA := congrArg Prod.fst h
  have hB := congrArg Prod.snd h
  simp only [Prod.fst, Prod.snd] at hA hB
  have hre : v.re = u.re := by linarith only [hA,hB]
  rw [hre] at hA
  have him : v.im^2 = u.im^2 := by linarith only [hA]
  have hz : (v.im-u.im)*(v.im+u.im)=0 := by
    calc
      _ = v.im^2-u.im^2 := by ring
      _ = 0 := by rw [him,sub_self]
  rcases mul_eq_zero.mp hz with hleft | hright
  · exact Or.inl (Complex.ext hre (sub_eq_zero.mp hleft))
  · have hn : v.im = -u.im := by linarith only [hright]
    right
    apply Complex.ext <;> simp [hre, hn]

theorem radial_conj (u : ℂ) : radial ((starRingEnd ℂ) u) = radial u := by
  rw [radial_expansion, radial_expansion]
  simp

theorem intensity_scaled (c a : ℂ) (ha : a ≠ 0) :
    intensity (a^2*(-c)) (a^4*(c^2-c)) (a^6*(3*c^2-c^3)) = parameterIntensity c := by
  by_cases hc : c = 0
  · simp [intensity, parameterIntensity, hc]
  · have h4 : (a^4*(c^2-c))/(a^2*(-c))^2 = 1-c⁻¹ := by
      field_simp [ha,hc] <;> ring
    have h6 : (a^6*(3*c^2-c^3))/(a^2*(-c))^3 = 1-3*c⁻¹ := by
      field_simp [ha,hc] <;> ring
    unfold intensity parameterIntensity radial
    rw [if_neg hc, h4, h6]

theorem intensity_cloud (c a b : ℂ) (ha : a ≠ 0) (n : ℕ) (w : ℂ) :
    intensity (centered c a b (n+3) w 2) (centered c a b (n+3) w 4)
      (centered c a b (n+3) w 6) = parameterIntensity c := by
  obtain ⟨h2,h4,h6⟩ := observed_moments c a b n w
  rw [h2,h4,h6]
  exact intensity_scaled c a ha

theorem parameter_eq_or_conj (c d : ℂ) (h : parameterIntensity c = parameterIntensity d) :
    d = c ∨ d = (starRingEnd ℂ) c := by
  by_cases hc : c = 0
  · by_cases hd : d = 0
    · exact Or.inl (hd.trans hc.symm)
    · exfalso
      exact radial_ne_zero _ (by simpa [parameterIntensity, hc, hd] using h.symm)
  · by_cases hd : d = 0
    · exfalso
      exact radial_ne_zero _ (by simpa [parameterIntensity, hc, hd] using h)
    · have he : radial c⁻¹ = radial d⁻¹ := by simpa [parameterIntensity,hc,hd] using h
      rcases radial_eq_imp _ _ he with heq | hconj
      · exact Or.inl (by simpa using congrArg (fun z : ℂ => z⁻¹) heq)
      · right
        calc
          d = (d⁻¹)⁻¹ := by simp
          _ = ((starRingEnd ℂ) (c⁻¹))⁻¹ := by rw [hconj]
          _ = (starRingEnd ℂ) c := by rw [← map_inv₀, inv_inv]

theorem parameterIntensity_conj (c : ℂ) :
    parameterIntensity ((starRingEnd ℂ) c) = parameterIntensity c := by
  by_cases hc : c = 0
  · simp [hc]
  · have hnc : (starRingEnd ℂ) c ≠ 0 := by
      simpa using hc
    simp only [parameterIntensity, hc, hnc, if_false, ← map_inv₀]
    exact radial_conj c⁻¹

/-- Actual quartic defect in the affine chart, not a free auxiliary coordinate. -/
def defect (c a b : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  centered c a b n w 2 ^ 2 - centered c a b n w 4

theorem defect_cloud (c a b : ℂ) (n : ℕ) (w : ℂ) :
    defect c a b (n+3) w = a^4*c := by
  obtain ⟨h2,h4,_⟩ := observed_moments c a b n w
  unfold defect
  rw [h2,h4]
  ring

/-- A one-sided cross-multiplied error bound, valid also when c or d is zero. -/
theorem one_sided_cross_defect (c d p q t s : ℂ) (e : ℝ)
    (hp : p^2=c*t) (hq : q^2=d*s) (he : 0 ≤ e)
    (hpq : ‖p-q‖ ≤ e) (hts : ‖t-s‖ ≤ e) :
    ‖c-d‖*‖t‖ ≤ e*(‖p‖+‖q‖+‖d‖) := by
  have hi : (c-d)*t = (p-q)*(p+q)+d*(s-t) := by
    calc
      _ = p^2-q^2+d*(s-t) := by rw [hp,hq]; ring
      _ = _ := by ring
  have hst : ‖s-t‖ ≤ e := by rwa [norm_sub_rev]
  calc
    _ = ‖(c-d)*t‖ := (norm_mul _ _).symm
    _ = ‖(p-q)*(p+q)+d*(s-t)‖ := by rw [hi]
    _ ≤ ‖(p-q)*(p+q)‖+‖d*(s-t)‖ := norm_add_le _ _
    _ = ‖p-q‖*‖p+q‖+‖d‖*‖s-t‖ := by rw [norm_mul,norm_mul]
    _ ≤ e*(‖p‖+‖q‖)+‖d‖*e := by
      exact add_le_add
        (mul_le_mul hpq (norm_add_le _ _) (norm_nonneg _) he)
        (mul_le_mul_of_nonneg_left hst (norm_nonneg _))
    _ = _ := by ring

/-- Symmetrization cancels the vanishing parameter factor. Uniform
Lipschitz parameter recovery does not require division by a moment. -/
theorem cross_defect_lipschitz (c d p q t s : ℂ) (k L e : ℝ)
    (hp : p^2=c*t) (hq : q^2=d*s) (hk : 0 ≤ k) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hpB : ‖p‖ ≤ L*‖c‖) (hqB : ‖q‖ ≤ L*‖d‖)
    (htB : k*‖c‖ ≤ ‖t‖) (hsB : k*‖d‖ ≤ ‖s‖)
    (hpq : ‖p-q‖ ≤ e) (hts : ‖t-s‖ ≤ e) :
    k*‖c-d‖ ≤ e*(2*L+1) := by
  have h1 := one_sided_cross_defect c d p q t s e hp hq he hpq hts
  have h2 := one_sided_cross_defect d c q p s t e hq hp he
    (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
  rw [norm_sub_rev d c] at h2
  have hc : k*‖c-d‖*‖c‖ ≤ e*(‖p‖+‖q‖+‖d‖) := by
    calc
      _ = ‖c-d‖*(k*‖c‖) := by ring
      _ ≤ ‖c-d‖*‖t‖ := mul_le_mul_of_nonneg_left htB (norm_nonneg _)
      _ ≤ _ := h1
  have hd : k*‖c-d‖*‖d‖ ≤ e*(‖q‖+‖p‖+‖c‖) := by
    calc
      _ = ‖c-d‖*(k*‖d‖) := by ring
      _ ≤ ‖c-d‖*‖s‖ := mul_le_mul_of_nonneg_left hsB (norm_nonneg _)
      _ ≤ _ := h2
  have hsum : (k*‖c-d‖)*(‖c‖+‖d‖) ≤ (e*(2*L+1))*(‖c‖+‖d‖) := by
    calc
      _ = k*‖c-d‖*‖c‖+k*‖c-d‖*‖d‖ := by ring
      _ ≤ e*(‖p‖+‖q‖+‖d‖)+e*(‖q‖+‖p‖+‖c‖) := add_le_add hc hd
      _ = e*(2*(‖p‖+‖q‖)+‖c‖+‖d‖) := by ring
      _ ≤ e*(2*(L*‖c‖+L*‖d‖)+‖c‖+‖d‖) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpB,hqB]) he
      _ = _ := by ring
  by_cases hz : ‖c‖+‖d‖ = 0
  · have hc0 : ‖c‖ = 0 := by linarith [norm_nonneg c,norm_nonneg d]
    have hd0 : ‖d‖ = 0 := by linarith [norm_nonneg c,norm_nonneg d]
    rw [norm_eq_zero.mp hc0, norm_eq_zero.mp hd0]
    simp only [sub_self, norm_zero, mul_zero]
    positivity
  · have hpos : 0 < ‖c‖+‖d‖ :=
      lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hz)
    by_contra! hn
    exact (not_lt_of_ge hsum) (mul_lt_mul_of_pos_right hn hpos)

/-- Arbitrarily different seeds, depths and chart translations are allowed.
Only scale noncollapse, upper scale control and two observable errors enter. -/
theorem cloud_lipschitz (c d a A b B w v : ℂ) (n m : ℕ) (k L e : ℝ)
    (hk : 0 ≤ k) (hL : 0 ≤ L) (he : 0 ≤ e)
    (ha : ‖a‖^2 ≤ L) (hA : ‖A‖^2 ≤ L)
    (hla : k ≤ ‖a‖^4) (hlA : k ≤ ‖A‖^4)
    (h2 : ‖centered c a b (n+3) w 2-centered d A B (m+3) v 2‖ ≤ e)
    (h4 : ‖defect c a b (n+3) w-defect d A B (m+3) v‖ ≤ e) :
    k*‖c-d‖ ≤ e*(2*L+1) := by
  obtain ⟨hc2,_,_⟩ := observed_moments c a b n w
  obtain ⟨hd2,_,_⟩ := observed_moments d A B m v
  rw [hc2,hd2] at h2
  rw [defect_cloud,defect_cloud] at h4
  apply cross_defect_lipschitz c d (a^2*(-c)) (A^2*(-d)) (a^4*c) (A^4*d) k L e
  · ring
  · ring
  · exact hk
  · exact hL
  · exact he
  · rw [norm_mul,norm_pow,norm_neg]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · rw [norm_mul,norm_pow,norm_neg]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  · rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right hla (norm_nonneg _)
  · rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right hlA (norm_nonneg _)
  · exact h2
  · exact h4

/-- A precise proposed analytic interface: arbitrarily close cloud moments
in uniformly noncollapsing similarity charts, not a supplied parameter equality. -/
def ApproxClouds (c d : ℂ) (k L : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (a A b B w v : ℂ) (n m : ℕ),
    ‖a‖^2 ≤ L ∧ ‖A‖^2 ≤ L ∧ k ≤ ‖a‖^4 ∧ k ≤ ‖A‖^4 ∧
    ‖centered c a b (n+3) w 2-centered d A B (m+3) v 2‖ ≤ e ∧
    ‖defect c a b (n+3) w-defect d A B (m+3) v‖ ≤ e

theorem eq_of_approxClouds (c d : ℂ) (k L : ℝ) (hk : 0 < k) (hL : 0 ≤ L)
    (h : ApproxClouds c d k L) : c = d := by
  by_contra hne
  have hnorm : 0 < ‖c-d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden : 0 < 2*(2*L+1) := by linarith
  let e := k*‖c-d‖/(2*(2*L+1))
  have he : 0 < e := div_pos (mul_pos hk hnorm) hden
  obtain ⟨a,A,b,B,w,v,n,m,ha,hA,hla,hlA,h2,h4⟩ := h e he
  have hbound := cloud_lipschitz c d a A b B w v n m k L e
    hk.le hL he.le ha hA hla hlA h2 h4
  have hid : e*(2*L+1) = k*‖c-d‖/2 := by
    dsimp [e]
    have hne' : 2*L+1 ≠ 0 := by linarith
    field_simp [hne'] <;> ring
  rw [hid] at hbound
  linarith [mul_pos hk hnorm]

open Set Topology

/-- The actual Mandelbrot locus and its compactness come from the earlier
escape-function proof, not from an assumed canonical quotient. -/
theorem singleton_fiber_of_intensity
    {Y : Type*} (q : QuadraticMixedSusceptibility.mandelbrot → Y)
    (hf : ∀ y, IsPreconnected (q ⁻¹' {y})) (c : QuadraticMixedSusceptibility.mandelbrot)
    (hobs : ∀ d : QuadraticMixedSusceptibility.mandelbrot, q d = q c →
      parameterIntensity (c : ℂ) = parameterIntensity (d : ℂ)) :
    q ⁻¹' ({q c} : Set Y) = {c} := by
  let S : Set ℂ := Subtype.val '' (q ⁻¹' ({q c} : Set Y))
  have hS : IsPreconnected S := (hf (q c)).image Subtype.val continuous_subtype_val.continuousOn
  have hsub : S ⊆ {(c : ℂ), (starRingEnd ℂ) (c : ℂ)} := by
    rintro _ ⟨d, hd, rfl⟩
    have hdq : q d = q c := hd
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
      parameter_eq_or_conj (c : ℂ) (d : ℂ) (hobs d hdq)
  have hfin : S.Finite :=
    ((Set.finite_singleton ((starRingEnd ℂ) (c : ℂ))).insert (c : ℂ)).subset hsub
  have hcS : (c : ℂ) ∈ S := ⟨c,rfl,rfl⟩
  ext d
  constructor
  · intro hd
    change d = c
    apply Subtype.ext
    by_contra hne
    have hdS : (d : ℂ) ∈ S := ⟨d,hd,rfl⟩
    exact (hS.infinite_of_nontrivial ⟨(d : ℂ),hdS,(c : ℂ),hcS,hne⟩) hfin
  · intro hd
    change d = c at hd
    subst d
    rfl

theorem connected_basis_of_intensity
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : QuadraticMixedSusceptibility.mandelbrot → Y) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hf : ∀ y, IsPreconnected (q ⁻¹' {y}))
    (c : QuadraticMixedSusceptibility.mandelbrot)
    (hobs : ∀ d : QuadraticMixedSusceptibility.mandelbrot, q d = q c →
      parameterIntensity (c : ℂ) = parameterIntensity (d : ℂ)) :
    ∀ U ∈ 𝓝 c, ∃ V : Set QuadraticMixedSusceptibility.mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V :=
  LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber
    q hq hsurj hf c (singleton_fiber_of_intensity q hf c hobs)

/-- The proposed comparison may use either orientation for each parameter.
This uses no canonical-fiber identification and does not establish that
marked towers actually supply the comparison. -/
theorem connected_basis_of_approxClouds
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : QuadraticMixedSusceptibility.mandelbrot → Y) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hf : ∀ y, IsPreconnected (q ⁻¹' {y}))
    (c : QuadraticMixedSusceptibility.mandelbrot) (k L : ℝ)
    (hk : 0 < k) (hL : 0 ≤ L)
    (hobs : ∀ d : QuadraticMixedSusceptibility.mandelbrot, q d = q c →
      ApproxClouds (c : ℂ) (d : ℂ) k L ∨
        ApproxClouds (c : ℂ) ((starRingEnd ℂ) (d : ℂ)) k L) :
    ∀ U ∈ 𝓝 c, ∃ V : Set QuadraticMixedSusceptibility.mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V := by
  apply connected_basis_of_intensity q hq hsurj hf c
  intro d hd
  rcases hobs d hd with h | h
  · exact congrArg parameterIntensity (eq_of_approxClouds (c : ℂ) (d : ℂ) k L hk hL h)
  · calc
      _ = parameterIntensity ((starRingEnd ℂ) (d : ℂ)) :=
        congrArg parameterIntensity (eq_of_approxClouds (c : ℂ)
          ((starRingEnd ℂ) (d : ℂ)) k L hk hL h)
      _ = _ := parameterIntensity_conj (d : ℂ)


/-! ## Joukowski alias and common-chart radial-diversity rigidity -/

theorem average_add (c : ℂ) (g h : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => g z+h z) n w =
      average c g n w+average c h n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [average, ih]
    ring

theorem average_scale (c a : ℂ) (g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => a*g z) n w = a*average c g n w := by
  simpa only [add_zero] using average_affine c a 0 g n w

theorem average_const (c v : ℂ) (n : ℕ) (w : ℂ) :
    average c (fun _ => v) n w = v := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [average, ih]
    ring

theorem average_conj (c : ℂ) (g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => (starRingEnd ℂ) (g z)) n w =
      (starRingEnd ℂ) (average c g n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [average, ih]
    simp
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1+1 by norm_num]
      simp only [map_add,map_one]
    rw [htwo]

def joukowski (z : ℂ) : ℂ := z+z⁻¹

theorem joukowski_square (z : ℂ) (hz : z ≠ 0) :
    joukowski (z^2) = (joukowski z)^2-2 := by
  unfold joukowski
  field_simp [hz] <;> ring

theorem joukowski_neg (z : ℂ) : joukowski (-z) = -joukowski z := by
  unfold joukowski
  rw [inv_neg]
  ring

/-- All balanced inverse generations intertwine, for every test function.
There is no missing critical multiplicity or arbitrary matching assumption. -/
theorem average_joukowski (g : ℂ → ℂ) (n : ℕ) (w : ℂ) (hw : w ≠ 0) :
    average (-2) g n (joukowski w) =
      average 0 (fun z => g (joukowski z)) n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    let r := root 0 w
    have hr : r^2 = w := by simpa [r] using root_sq 0 w
    have hrne : r ≠ 0 := by
      intro h
      apply hw
      rw [← hr,h]
      norm_num
    have hj := joukowski_square r hrne
    rw [hr] at hj
    have hjs : (joukowski r)^2 = joukowski w-(-2) := by
      linear_combination -hj
    change average (-2) (average (-2) g n) 1 (joukowski w) =
      (average 0 (fun z => g (joukowski z)) n r +
       average 0 (fun z => g (joukowski z)) n (-r))/2
    rw [average_one_eq_pair (-2) (joukowski w) (joukowski r) (average (-2) g n) hjs,
        ← joukowski_neg r, ih r hrne, ih (-r) (neg_ne_zero.mpr hrne)]

/-- The radius of the seed for a prescribed leaf radius R. -/
def squareHeight (R : ℝ) : ℕ → ℝ
  | 0 => R
  | n+1 => (squareHeight R n)^2

theorem squareHeight_pos (R : ℝ) (hR : 0 < R) (n : ℕ) :
    0 < squareHeight R n := by
  induction n with
  | zero => exact hR
  | succ n ih =>
    change 0 < (squareHeight R n)^2
    positivity

theorem root_on_shell (R : ℝ) (hR : 0 < R) (n : ℕ) (w : ℂ)
    (hw : ‖w‖ = squareHeight R (n+1)) :
    ‖root 0 w‖ = squareHeight R n := by
  have h : ‖root 0 w‖^2 = (squareHeight R n)^2 := by
    rw [← norm_pow,root_sq,sub_zero,hw,squareHeight]
  exact (sq_eq_sq₀ (norm_nonneg _) (squareHeight_pos R hR n).le).mp h

/-- Functions equal on the leaf shell give the same empirical integral. -/
theorem average_on_shell (R : ℝ) (hR : 0 < R) (g h : ℂ → ℂ)
    (he : ∀ z, ‖z‖ = R → g z = h z) (n : ℕ) (w : ℂ)
    (hw : ‖w‖ = squareHeight R n) :
    average 0 g n w = average 0 h n w := by
  induction n generalizing w with
  | zero => exact he w hw
  | succ n ih =>
    have hr := root_on_shell R hR n w hw
    have hn : ‖-root 0 w‖ = squareHeight R n := by simpa only [norm_neg] using hr
    change (average 0 g n (root 0 w)+average 0 g n (-root 0 w))/2 =
      (average 0 h n (root 0 w)+average 0 h n (-root 0 w))/2
    rw [ih _ hr,ih _ hn]

/-- Complex notation for a genuinely real-affine chart. -/
def realAffine (a b t z : ℂ) : ℂ := a*z+b*(starRingEnd ℂ) z+t

def circleChart (R : ℝ) (z : ℂ) : ℂ :=
  z+((R^2)⁻¹ : ℝ)*(starRingEnd ℂ) z

theorem joukowski_on_shell (R : ℝ) (hR : 0 < R) (z : ℂ) (hzR : ‖z‖ = R) :
    joukowski z = circleChart R z := by
  have hz : z ≠ 0 := by
    intro he
    rw [he,norm_zero] at hzR
    linarith
  have hp : z*(starRingEnd ℂ) z = ((R^2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hzR]
  have hR2 : (R^2 : ℝ) ≠ 0 := pow_ne_zero _ hR.ne'
  have hc : ((R^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR2
  have hi : z*((((R^2)⁻¹ : ℝ) : ℂ)*(starRingEnd ℂ) z) = 1 := by
    calc
      _ = (((R^2)⁻¹ : ℝ) : ℂ)*(z*(starRingEnd ℂ) z) := by ring
      _ = _ := by
        rw [hp]
        push_cast
        exact inv_mul_cancel₀ (by exact_mod_cast hR2 : (R : ℂ)^2 ≠ 0)
  have hinv : z⁻¹ = (((R^2)⁻¹ : ℝ) : ℂ)*(starRingEnd ℂ) z := by
    calc
      _ = z⁻¹*(z*((((R^2)⁻¹ : ℝ) : ℂ)*(starRingEnd ℂ) z)) := by rw [hi,mul_one]
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hz,one_mul]
  unfold joukowski circleChart
  rw [hinv]

theorem circleChart_displacement (R : ℝ) (hR : 0 < R) (z : ℂ) (hzR : ‖z‖ = R) :
    ‖circleChart R z-z‖ = 1/R := by
  have h : circleChart R z-z = (((R^2)⁻¹ : ℝ) : ℂ)*(starRingEnd ℂ) z := by
    unfold circleChart
    ring
  have hc : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by simp
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hR 2)),hc,hzR]
  field_simp [hR.ne'] <;> ring

/-- The two singular-value bounds; for R>1 this is nondegenerate.
The map is real-linear, with a nonzero anticonformal part. -/
theorem circleChart_distortion (R : ℝ) (hR : 0 < R) (x y : ℂ) :
    (1-(R^2)⁻¹)*‖x-y‖ ≤ ‖circleChart R x-circleChart R y‖ ∧
      ‖circleChart R x-circleChart R y‖ ≤ (1+(R^2)⁻¹)*‖x-y‖ := by
  let z := x-y
  let t := (((R^2)⁻¹ : ℝ) : ℂ)*(starRingEnd ℂ) z
  have he : circleChart R x-circleChart R y = z+t := by
    simp only [circleChart,z,t,map_sub]
    ring
  have ht : ‖t‖ = (R^2)⁻¹*‖z‖ := by
    have hc : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by simp
    dsimp only [t]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hR 2)),hc]
  have hl := norm_sub_le (z+t) t
  rw [add_sub_cancel_right,ht] at hl
  have hu := norm_add_le z t
  rw [ht] at hu
  rw [he]
  change (1-(R^2)⁻¹)*‖z‖ ≤ ‖z+t‖ ∧ ‖z+t‖ ≤ (1+(R^2)⁻¹)*‖z‖
  constructor <;> linarith only [hl,hu]

/-- Exact affine alias for actual parameters 0 and -2 at every depth.
The seeds are allowed to vary with depth. R>1 makes the map invertible,
and arbitrarily large R makes its distortion arbitrarily small. -/
theorem all_depth_affine_alias (R : ℝ) (hR : 1 < R) (n : ℕ) :
    ∃ w v : ℂ, ‖w‖ = squareHeight R n ∧
      ∀ g : ℂ → ℂ, average (-2) g n v =
        average 0 (fun z => g (circleChart R z)) n w := by
  let w : ℂ := (squareHeight R n : ℂ)
  have hp : 0 < R := by linarith
  have hw : ‖w‖ = squareHeight R n := by
    dsimp only [w]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (squareHeight_pos R hp n)]
  have hne : w ≠ 0 := by
    intro h
    rw [h,norm_zero] at hw
    exact (squareHeight_pos R hp n).ne' hw.symm
  refine ⟨w,joukowski w,hw,?_⟩
  intro g
  rw [average_joukowski g n w hne]
  exact average_on_shell R hp _ _
    (fun z hz => congrArg g (joukowski_on_shell R hp z hz)) n w hw

/-- Both parameters in the alias belong to the actual Mandelbrot locus. -/
theorem alias_parameters_in_mandelbrot :
    (0 : ℂ) ∈ QuadraticMixedSusceptibility.mandelbrot ∧
      (-2 : ℂ) ∈ QuadraticMixedSusceptibility.mandelbrot := by
  have h0 : ∀ n, QuadraticEscape.orbit 0 n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [QuadraticEscape.orbit,ih]
  have h2 : ∀ n, QuadraticEscape.orbit (-2) n 0 = 0 ∨
      QuadraticEscape.orbit (-2) n 0 = -2 ∨ QuadraticEscape.orbit (-2) n 0 = 2 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rcases ih with h|h|h
      · right; left
        simp [QuadraticEscape.orbit,h]
      · right; right
        norm_num [QuadraticEscape.orbit,h]
      · right; right
        norm_num [QuadraticEscape.orbit,h]
  constructor
  · refine ⟨0,?_⟩
    intro n
    rw [h0 n,norm_zero]
  · refine ⟨2,?_⟩
    intro n
    rcases h2 n with h|h|h <;> rw [h] <;> norm_num

/-- Mean-square radius, represented as a real-valued complex integral. -/
def radialEnergy (c : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  average c (fun z => z*(starRingEnd ℂ) z) n w

theorem radialEnergy_shell (R : ℝ) (hR : 0 < R) (n : ℕ) (w : ℂ)
    (hw : ‖w‖ = squareHeight R n) :
    radialEnergy 0 n w = ((R^2 : ℝ) : ℂ) := by
  unfold radialEnergy
  calc
    _ = average 0 (fun _ => ((R^2 : ℝ) : ℂ)) n w := by
      apply average_on_shell R hR _ _ _ n w hw
      intro z hz
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    _ = _ := average_const 0 _ n w

theorem realAffine_mean (c a b t : ℂ) (n : ℕ) (w : ℂ) :
    average c (realAffine a b t) (n+3) w = t := by
  unfold realAffine
  rw [average_add,average_add,average_scale,average_scale,average_conj,
    mean_succ c (n+2),average_const]
  simp

/-- Radial energy is the only cross term in the second harmonic moment. -/
theorem realLinear_second (c a b : ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => (a*z+b*(starRingEnd ℂ) z)^2) (n+3) w =
      -a^2*c-b^2*(starRingEnd ℂ) c+2*a*b*radialEnergy c (n+3) w := by
  have hfun : (fun z : ℂ => (a*z+b*(starRingEnd ℂ) z)^2) =
      (fun z => a^2*z^2+b^2*(starRingEnd ℂ) (z^2)+(2*a*b)*(z*(starRingEnd ℂ) z)) := by
    funext z
    rw [map_pow]
    ring
  rw [hfun,average_add,average_add,average_scale,average_scale,average_scale,
    average_conj,second_at_two c (n+1)]
  simp only [map_neg,radialEnergy]
  ring

theorem scaled_power_average (c a : ℂ) (n k : ℕ) (w : ℂ) :
    average c (fun z => (a*z)^k) n w =
      a^k*average c (fun z => z^k) n w := by
  simp only [mul_pow]
  exact average_scale c (a^k) (fun z => z^k) n w

theorem conj_scaled_power_average (c b : ℂ) (n k : ℕ) (w : ℂ) :
    average c (fun z => (b*(starRingEnd ℂ) z)^k) n w =
      b^k*(starRingEnd ℂ) (average c (fun z => z^k) n w) := by
  simp only [mul_pow,← map_pow]
  rw [average_scale,average_conj]

theorem eq_of_scaled_second_fourth (c d a : ℂ) (ha : a ≠ 0)
    (h2 : -d = a^2*(-c)) (h4 : d^2-d = a^4*(c^2-c)) :
    d = c := by
  have hD := decode_scaled d 1 one_ne_zero
  simp only [one_pow,one_mul] at hD
  have hC := decode_scaled c a ha
  rw [← h2,← h4] at hC
  exact hD.symm.trans hC

/-- A shared real-affine observation chart for two radially distinct
complete inverse clouds must be conformal or anticonformal. All four
depths and all four seeds may differ. No branch labeling survives. -/
theorem two_cloud_real_affine_rigidity
    (c d a b t w₁ w₂ v₁ v₂ : ℂ) (n₁ n₂ m₁ m₂ : ℕ)
    (hnon : a ≠ 0 ∨ b ≠ 0)
    (hE : radialEnergy c (n₁+3) w₁ ≠ radialEnergy c (n₂+3) w₂)
    (h₁ : ∀ g : ℂ → ℂ, average d g (m₁+3) v₁ =
      average c (fun z => g (realAffine a b t z)) (n₁+3) w₁)
    (h₂ : ∀ g : ℂ → ℂ, average d g (m₂+3) v₂ =
      average c (fun z => g (realAffine a b t z)) (n₂+3) w₂) :
    t = 0 ∧ a*b = 0 ∧ (d = c ∨ d = (starRingEnd ℂ) c) := by
  have hm := h₁ (fun z => z)
  change average d (fun z => z) (m₁+3) v₁ =
    average c (realAffine a b t) (n₁+3) w₁ at hm
  rw [mean_succ d (m₁+2),realAffine_mean] at hm
  have ht : t = 0 := hm.symm
  have hp := h₁ (fun z => z^2)
  have hq := h₂ (fun z => z^2)
  rw [second_at_two d (m₁+1)] at hp
  rw [second_at_two d (m₂+1)] at hq
  simp only [realAffine,ht,add_zero] at hp hq
  rw [realLinear_second] at hp hq
  have hzero : (2*a*b)*(radialEnergy c (n₁+3) w₁-radialEnergy c (n₂+3) w₂) = 0 := by
    linear_combination hq-hp
  have hz : 2*a*b = 0 := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hE)
  have hab : a*b = 0 := by linear_combination hz/2
  refine ⟨ht,hab,?_⟩
  have hfirst := h₁ (fun z => z^2)
  have hfourth := h₁ (fun z => z^4)
  rw [second_at_two d (m₁+1)] at hfirst
  rw [fourth_at_three] at hfourth
  rcases mul_eq_zero.mp hab with ha|hb
  · have hbne : b ≠ 0 := hnon.resolve_left (fun h => h ha)
    simp only [realAffine,ha,zero_mul,zero_add,ht,add_zero] at hfirst hfourth
    rw [conj_scaled_power_average,second_at_two c (n₁+1)] at hfirst
    rw [conj_scaled_power_average,fourth_at_three] at hfourth
    simp only [map_neg,map_pow,map_sub] at hfirst hfourth
    exact Or.inr (eq_of_scaled_second_fourth ((starRingEnd ℂ) c) d b hbne hfirst hfourth)
  · have hane : a ≠ 0 := hnon.resolve_right (fun h => h hb)
    simp only [realAffine,hb,zero_mul,add_zero,ht] at hfirst hfourth
    rw [scaled_power_average,second_at_two c (n₁+1)] at hfirst
    rw [scaled_power_average,fourth_at_three] at hfourth
    exact Or.inl (eq_of_scaled_second_fourth c d a hane hfirst hfourth)

/-- Quantitative suppression of the anticonformal/conformal product.
Only two second-moment errors enter; not even a whole-cloud matching is
required. A common chart is essential. -/
theorem radial_contrast_anisotropy
    (c d a b w v : ℂ) (n m : ℕ) (e : ℝ)
    (h₁ : ‖average c (fun z => (a*z+b*(starRingEnd ℂ) z)^2) (n+3) w+d‖ ≤ e)
    (h₂ : ‖average c (fun z => (a*z+b*(starRingEnd ℂ) z)^2) (m+3) v+d‖ ≤ e) :
    ‖a‖*‖b‖*‖radialEnergy c (n+3) w-radialEnergy c (m+3) v‖ ≤ e := by
  let X := average c (fun z => (a*z+b*(starRingEnd ℂ) z)^2) (n+3) w
  let Y := average c (fun z => (a*z+b*(starRingEnd ℂ) z)^2) (m+3) v
  have hid : X-Y = (2*a*b)*(radialEnergy c (n+3) w-radialEnergy c (m+3) v) := by
    dsimp only [X,Y]
    rw [realLinear_second,realLinear_second]
    ring
  have hbound : ‖X-Y‖ ≤ 2*e := by
    calc
      _ = ‖(X+d)-(Y+d)‖ := by congr 1; ring
      _ ≤ ‖X+d‖+‖Y+d‖ := norm_sub_le _ _
      _ ≤ 2*e := by
        change ‖X+d‖ ≤ e at h₁
        change ‖Y+d‖ ≤ e at h₂
        linarith only [h₁,h₂]
  have hn : ‖(2*a*b)*(radialEnergy c (n+3) w-radialEnergy c (m+3) v)‖ =
      2*‖a‖*‖b‖*‖radialEnergy c (n+3) w-radialEnergy c (m+3) v‖ := by
    simp only [norm_mul]
    norm_num
  rw [hid,hn] at hbound
  linarith only [hbound]

/-- If the dominant coefficient is noncollapsing and radial contrast is
positive, the smaller coefficient has a quantitative upper bound. -/
theorem radial_contrast_minor_coefficient (a b : ℂ) (Δ s e : ℝ)
    (hΔ : 0 ≤ Δ) (hs : s ≤ max ‖a‖ ‖b‖)
    (hprod : ‖a‖*‖b‖*Δ ≤ e) :
    s*Δ*min ‖a‖ ‖b‖ ≤ e := by
  have hm : max ‖a‖ ‖b‖ * min ‖a‖ ‖b‖ = ‖a‖*‖b‖ := by
    rcases le_total ‖a‖ ‖b‖ with h|h
    · rw [max_eq_right h,min_eq_left h,mul_comm]
    · rw [max_eq_left h,min_eq_right h]
  calc
    _ = s*min ‖a‖ ‖b‖*Δ := by ring
    _ ≤ (max ‖a‖ ‖b‖ * min ‖a‖ ‖b‖)*Δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs (le_min (norm_nonneg _) (norm_nonneg _))) hΔ
    _ = ‖a‖*‖b‖*Δ := by rw [hm]
    _ ≤ e := hprod


/-! ## Mean-error transport and uniform reference populations -/

/-- A predicate holds at every actual leaf, including repeated leaves. -/
def leafwise (c : ℂ) (p : ℂ → Prop) : ℕ → ℂ → Prop
  | 0, w => p w
  | n+1, w => leafwise c p n (root c w) ∧ leafwise c p n (-root c w)

/-- Real averages use exactly the same balanced inverse multiplicities. -/
def realAverage (c : ℂ) (g : ℂ → ℝ) : ℕ → ℂ → ℝ
  | 0, w => g w
  | n+1, w => (realAverage c g n (root c w)+realAverage c g n (-root c w))/2

theorem leafwise_imp (c : ℂ) (p q : ℂ → Prop) (h : ∀ z, p z → q z)
    (n : ℕ) (w : ℂ) (hp : leafwise c p n w) : leafwise c q n w := by
  induction n generalizing w with
  | zero => exact h w hp
  | succ n ih => exact ⟨ih _ hp.1,ih _ hp.2⟩

theorem realAverage_mono (c : ℂ) (g h : ℂ → ℝ) (n : ℕ) (w : ℂ)
    (hp : leafwise c (fun z => g z ≤ h z) n w) :
    realAverage c g n w ≤ realAverage c h n w := by
  induction n generalizing w with
  | zero => exact hp
  | succ n ih =>
    change (realAverage c g n (root c w)+realAverage c g n (-root c w))/2 ≤
      (realAverage c h n (root c w)+realAverage c h n (-root c w))/2
    exact div_le_div_of_nonneg_right (add_le_add (ih _ hp.1) (ih _ hp.2)) (by norm_num)

theorem realAverage_add (c : ℂ) (g h : ℂ → ℝ) (n : ℕ) (w : ℂ) :
    realAverage c (fun z => g z+h z) n w =
      realAverage c g n w+realAverage c h n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [realAverage,ih]; ring

theorem realAverage_scale (c : ℂ) (a : ℝ) (g : ℂ → ℝ) (n : ℕ) (w : ℂ) :
    realAverage c (fun z => a*g z) n w = a*realAverage c g n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [realAverage,ih]; ring

theorem realAverage_const (c : ℂ) (v : ℝ) (n : ℕ) (w : ℂ) :
    realAverage c (fun _ => v) n w = v := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [realAverage,ih]; ring

theorem realAverage_cast (c : ℂ) (g : ℂ → ℝ) (n : ℕ) (w : ℂ) :
    average c (fun z => (g z : ℂ)) n w = (realAverage c g n w : ℂ) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [average,realAverage,ih]
    push_cast <;> ring

theorem average_sub (c : ℂ) (g h : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    average c (fun z => g z-h z) n w = average c g n w-average c h n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

theorem average_norm_le_realAverage (c : ℂ) (g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    ‖average c g n w‖ ≤ realAverage c (fun z => ‖g z‖) n w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    let A := average c g n (root c w)
    let B := average c g n (-root c w)
    change ‖(A+B)/2‖ ≤ _
    calc
      _ = ‖A+B‖/2 := by rw [norm_div]; norm_num
      _ ≤ (‖A‖+‖B‖)/2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ _ := by
        change (‖A‖+‖B‖)/2 ≤
          (realAverage c (fun z => ‖g z‖) n (root c w)+
           realAverage c (fun z => ‖g z‖) n (-root c w))/2
        exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem radialEnergy_real (c : ℂ) (n : ℕ) (w : ℂ) :
    radialEnergy c n w = (realAverage c (fun z => ‖z‖^2) n w : ℂ) := by
  unfold radialEnergy
  have hf : (fun z : ℂ => z*(starRingEnd ℂ) z) =
      (fun z => ((‖z‖^2 : ℝ) : ℂ)) := by
    funext z
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [hf,realAverage_cast]

theorem square_error (x y : ℂ) (B : ℝ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖x^2-y^2‖ ≤ 2*B*‖x-y‖ := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,norm_mul]
  calc
    _ ≤ ‖x-y‖*(B+B) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hx hy)) (norm_nonneg _)
    _ = _ := by ring

theorem fourth_error (x y : ℂ) (B : ℝ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖x^4-y^4‖ ≤ 4*B^3*‖x-y‖ := by
  have hx2 : ‖x^2‖ ≤ B^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hy2 : ‖y^2‖ ≤ B^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  calc
    _ = ‖(x^2)^2-(y^2)^2‖ := by congr 1 <;> ring
    _ ≤ 2*B^2*‖x^2-y^2‖ := square_error _ _ _ hx2 hy2
    _ ≤ 2*B^2*(2*B*‖x-y‖) :=
      mul_le_mul_of_nonneg_left (square_error x y B hx hy) (by positivity)
    _ = _ := by ring

theorem averaged_difference_bound (c : ℂ) (g h : ℂ → ℂ) (r : ℂ → ℝ)
    (K e : ℝ) (n : ℕ) (w : ℂ) (hK : 0 ≤ K)
    (hp : leafwise c (fun z => ‖g z-h z‖ ≤ K*r z) n w)
    (hr : realAverage c r n w ≤ e) :
    ‖average c g n w-average c h n w‖ ≤ K*e := by
  rw [← average_sub]
  calc
    _ ≤ realAverage c (fun z => ‖g z-h z‖) n w :=
      average_norm_le_realAverage c _ n w
    _ ≤ realAverage c (fun z => K*r z) n w := realAverage_mono c _ _ n w hp
    _ = K*realAverage c r n w := realAverage_scale c K r n w
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hK

/-- Mean chart error, not maximum error, controls the low-order observables.
The functions need not be linear, injective, continuous or branch-preserving. -/
theorem mean_error_moments (c : ℂ) (g h : ℂ → ℂ) (B e : ℝ)
    (n : ℕ) (w : ℂ) (hB : 0 ≤ B)
    (hb : leafwise c (fun z => ‖g z‖ ≤ B ∧ ‖h z‖ ≤ B) n w)
    (he : realAverage c (fun z => ‖g z-h z‖) n w ≤ e) :
    ‖average c (fun z => (g z)^2) n w-average c (fun z => (h z)^2) n w‖ ≤ 2*B*e ∧
    ‖average c (fun z => (g z)^4) n w-average c (fun z => (h z)^4) n w‖ ≤ 4*B^3*e := by
  constructor
  · exact averaged_difference_bound c _ _ (fun z => ‖g z-h z‖) (2*B) e n w
      (by positivity)
      (leafwise_imp c _ _ (fun z hz => square_error _ _ B hz.1 hz.2) n w hb) he
  · exact averaged_difference_bound c _ _ (fun z => ‖g z-h z‖) (4*B^3) e n w
      (by positivity)
      (leafwise_imp c _ _ (fun z hz => fourth_error _ _ B hz.1 hz.2) n w hb) he

theorem mean_error_triangle (c : ℂ) (f g h : ℂ → ℂ) (δ e : ℝ)
    (n : ℕ) (w : ℂ)
    (hfg : leafwise c (fun z => ‖f z-g z‖ ≤ δ) n w)
    (hgh : realAverage c (fun z => ‖g z-h z‖) n w ≤ e) :
    realAverage c (fun z => ‖f z-h z‖) n w ≤ δ+e := by
  have hp : leafwise c (fun z => ‖f z-h z‖ ≤ δ+‖g z-h z‖) n w := by
    apply leafwise_imp c _ _ _ n w hfg
    intro z hz
    have hid : f z-h z = (f z-g z)+(g z-h z) := by ring
    rw [hid]
    exact (norm_add_le _ _).trans (by linarith only [hz])
  have hle := realAverage_mono c _ _ n w hp
  rw [realAverage_add,realAverage_const] at hle
  linarith only [hle,hgh]

theorem root_upper_bound (c w : ℂ) (C U V : ℝ)
    (hc : ‖c‖ ≤ C) (hw : ‖w‖ ≤ U) (hV : 0 ≤ V) (hUV : U+C ≤ V^2) :
    ‖root c w‖ ≤ V := by
  have h := norm_sub_le w c
  rw [← root_sq c w,norm_pow] at h
  have hs : ‖root c w‖^2 ≤ V^2 := h.trans ((add_le_add hw hc).trans hUV)
  by_contra! hn
  have hpos := mul_pos (sub_pos.mpr hn)
    (by linarith : 0 < ‖root c w‖+V)
  nlinarith only [hs,hpos]

theorem root_lower_bound (c w : ℂ) (C U V : ℝ)
    (hc : ‖c‖ ≤ C) (hw : U ≤ ‖w‖) (hUV : V^2+C ≤ U) :
    V ≤ ‖root c w‖ := by
  have h := norm_add_le ((root c w)^2) c
  have hr : (root c w)^2+c = w := by rw [root_sq,sub_add_cancel]
  rw [hr,norm_pow] at h
  have hs : V^2 ≤ ‖root c w‖^2 := by linarith only [h,hw,hc,hUV]
  by_contra! hn
  have hpos := mul_pos (sub_pos.mpr hn)
    (by linarith [norm_nonneg (root c w)] : 0 < V+‖root c w‖)
  nlinarith only [hs,hpos]

theorem leafwise_three_steps (c w : ℂ) (P Q S T : ℂ → Prop)
    (hw : P w)
    (h₁ : ∀ z, P z → Q (root c z) ∧ Q (-root c z))
    (h₂ : ∀ z, Q z → S (root c z) ∧ S (-root c z))
    (h₃ : ∀ z, S z → T (root c z) ∧ T (-root c z)) :
    leafwise c T 3 w := by
  have htwo (z : ℂ) (hz : Q z) : leafwise c T 2 z :=
    ⟨h₃ _ (h₂ z hz).1,h₃ _ (h₂ z hz).2⟩
  exact ⟨htwo _ (h₁ w hw).1,htwo _ (h₁ w hw).2⟩

/-- Uniform finite reference contrast for every parameter in the radius-three
disk, in particular the actual Mandelbrot set. These reference seeds are
not asserted to lie in a protected renormalization carrier. -/
theorem reference_cloud_radial_contrast (c : ℂ) (hc : ‖c‖ ≤ 3) :
    leafwise c (fun z => ‖z‖ ≤ 6) 3 0 ∧
    leafwise c (fun z => ‖z‖ ≤ 6) 3 200000 ∧
    7 ≤ ‖radialEnergy c 3 0-radialEnergy c 3 200000‖ := by
  have up (U V : ℝ) (hV : 0 ≤ V) (hUV : U+3 ≤ V^2)
      (z : ℂ) (hz : ‖z‖ ≤ U) : ‖root c z‖ ≤ V ∧ ‖-root c z‖ ≤ V := by
    have h := root_upper_bound c z 3 U V hc hz hV hUV
    exact ⟨h,by simpa only [norm_neg] using h⟩
  have down (U V : ℝ) (hUV : V^2+3 ≤ U)
      (z : ℂ) (hz : U ≤ ‖z‖) : V ≤ ‖root c z‖ ∧ V ≤ ‖-root c z‖ := by
    have h := root_lower_bound c z 3 U V hc hz hUV
    exact ⟨h,by simpa only [norm_neg] using h⟩
  have hs : leafwise c (fun z => ‖z‖ ≤ 3) 3 0 :=
    leafwise_three_steps c 0 _ _ _ _ (by norm_num : ‖(0 : ℂ)‖ ≤ 3)
      (up 3 3 (by norm_num) (by norm_num))
      (up 3 3 (by norm_num) (by norm_num))
      (up 3 3 (by norm_num) (by norm_num))
  have hfu : leafwise c (fun z => ‖z‖ ≤ 6) 3 200000 :=
    leafwise_three_steps c 200000 _ _ _ _ (by norm_num : ‖(200000 : ℂ)‖ ≤ 200000)
      (up 200000 500 (by norm_num) (by norm_num))
      (up 500 23 (by norm_num) (by norm_num))
      (up 23 6 (by norm_num) (by norm_num))
  have hfl : leafwise c (fun z => 4 ≤ ‖z‖) 3 200000 :=
    leafwise_three_steps c 200000 _ _ _ _ (by norm_num : 200000 ≤ ‖(200000 : ℂ)‖)
      (down 200000 400 (by norm_num))
      (down 400 19 (by norm_num))
      (down 19 4 (by norm_num))
  have he₁ := realAverage_mono c (fun z => ‖z‖^2) (fun _ => 9) 3 0
    (leafwise_imp c _ _ (fun z hz => by
      have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
      norm_num at h
      exact h) 3 0 hs)
  have he₂ := realAverage_mono c (fun _ => 16) (fun z => ‖z‖^2) 3 200000
    (leafwise_imp c _ _ (fun z hz => by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hz 2
      norm_num at h
      exact h) 3 200000 hfl)
  rw [realAverage_const] at he₁ he₂
  refine ⟨leafwise_imp c _ _ (fun z hz => hz.trans (by norm_num)) 3 0 hs,hfu,?_⟩
  rw [radialEnergy_real,radialEnergy_real,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (by linarith only [he₁,he₂])]
  linarith only [he₁,he₂]

set_option maxHeartbeats 1000000

/-- Robust oriented decoder from actual second/fourth harmonic readings.
No division by a possibly vanishing parameter is used. -/
theorem oriented_moment_error
    (c d a : ℂ) (s A C B η : ℝ)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hη : 0 ≤ η)
    (has : s ≤ ‖a‖) (haA : ‖a‖ ≤ A) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C)
    (h₂ : ‖a^2*(-c)-(-d)‖ ≤ 2*B*η)
    (h₄ : ‖a^4*(c^2-c)-(d^2-d)‖ ≤ 4*B^3*η) :
    s^4*‖c-d‖ ≤ (2*B+2*B*(A^2+1)*C+4*B^3)*η*(2*A^2+1) := by
  let P := a^2*(-c)
  let Q := -d
  let e := (2*B+2*B*(A^2+1)*C+4*B^3)*η
  have ha₂ : ‖a‖^2 ≤ A^2 := pow_le_pow_left₀ (norm_nonneg _) haA 2
  have hp : ‖P‖ ≤ A^2*C := by
    dsimp only [P]
    rw [norm_mul,norm_pow,norm_neg]
    exact mul_le_mul ha₂ hc (norm_nonneg _) (by positivity)
  have hq : ‖Q‖ ≤ C := by simpa only [Q,norm_neg] using hd
  have hpq : ‖P+Q‖ ≤ (A^2+1)*C := by
    calc
      _ ≤ ‖P‖+‖Q‖ := norm_add_le _ _
      _ ≤ A^2*C+C := add_le_add hp hq
      _ = _ := by ring
  have hsq : ‖P^2-Q^2‖ ≤ 2*B*η*((A^2+1)*C) := by
    rw [show P^2-Q^2 = (P-Q)*(P+Q) by ring,norm_mul]
    exact mul_le_mul h₂ hpq (norm_nonneg _) (by positivity)
  have hT : ‖a^4*c-d‖ ≤ 2*B*η*((A^2+1)*C)+4*B^3*η := by
    have hid : a^4*c-d = (P^2-Q^2)-(a^4*(c^2-c)-(d^2-d)) := by
      dsimp only [P,Q]
      ring
    rw [hid]
    exact (norm_sub_le _ _).trans (add_le_add hsq h₄)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he₂ : ‖P-Q‖ ≤ e := h₂.trans (by
    dsimp only [e]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 2*B*(A^2+1)*C) hη,
      mul_nonneg (by positivity : 0 ≤ 4*B^3) hη])
  have heT : ‖a^4*c-d‖ ≤ e := hT.trans (by
    dsimp only [e]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 2*B) hη])
  change s^4*‖c-d‖ ≤ e*(2*A^2+1)
  apply cross_defect_lipschitz c d P Q (a^4*c) d (s^4) (A^2) e
  · dsimp [P]; ring
  · dsimp [Q]; ring
  · positivity
  · positivity
  · exact he
  · dsimp only [P]
    rw [norm_mul,norm_pow,norm_neg]
    exact mul_le_mul_of_nonneg_right ha₂ (norm_nonneg _)
  · dsimp only [Q]
    rw [norm_neg]
    have hA₂ : 1 ≤ A^2 := by nlinarith [sq_nonneg (A-1)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA₂ (norm_nonneg d)
  · rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le has 4) (norm_nonneg _)
  · have hs₄ : s^4 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hs₁ 4
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs₄ (norm_nonneg d)
  · exact he₂
  · exact heT

/-- A common nonlinear observation map can disguise unequal parameters only
by paying a mean error in its fit by one noncollapsing real-linear chart.
The three h-moment hypotheses follow from equality of the two transported
empirical measures with arbitrary complete depth-at-least-three d-clouds.
No pointwise closeness or full inverse-tree matching is required. -/
theorem nonlinear_chart_radial_rigidity
    (c d a b w v : ℂ) (h : ℂ → ℂ) (n m : ℕ)
    (s A C R B Δ e : ℝ)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hΔ : 0 < Δ) (he : 0 ≤ e)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hmax : s ≤ max ‖a‖ ‖b‖)
    (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C)
    (hBR : (‖a‖+‖b‖)*R ≤ B)
    (hgap : Δ ≤ ‖radialEnergy c (n+3) w-radialEnergy c (m+3) v‖)
    (hw : leafwise c (fun z => ‖z‖ ≤ R ∧ ‖h z‖ ≤ B) (n+3) w)
    (hv : leafwise c (fun z => ‖z‖ ≤ R ∧ ‖h z‖ ≤ B) (m+3) v)
    (hwfit : realAverage c (fun z => ‖a*z+b*(starRingEnd ℂ) z-h z‖) (n+3) w ≤ e)
    (hvfit : realAverage c (fun z => ‖a*z+b*(starRingEnd ℂ) z-h z‖) (m+3) v ≤ e)
    (hw₂ : average c (fun z => (h z)^2) (n+3) w = -d)
    (hv₂ : average c (fun z => (h z)^2) (m+3) v = -d)
    (hw₄ : average c (fun z => (h z)^4) (n+3) w = d^2-d) :
    s^4*min ‖c-d‖ ‖(starRingEnd ℂ) c-d‖ ≤
      (2*B+2*B*(A^2+1)*C+4*B^3)*(e+R*(2*B*e/(s*Δ)))*(2*A^2+1) := by
  let L := fun z : ℂ => a*z+b*(starRingEnd ℂ) z
  have bound (z : ℂ) (hz : ‖z‖ ≤ R) :
      ‖L z‖ ≤ B ∧ ‖a*z‖ ≤ B ∧ ‖b*(starRingEnd ℂ) z‖ ≤ B := by
    have hconj : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by simp
    have h₁ : ‖a*z‖ ≤ ‖a‖*R := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have h₂ : ‖b*(starRingEnd ℂ) z‖ ≤ ‖b‖*R := by
      rw [norm_mul,hconj]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have hsum : ‖a*z‖+‖b*(starRingEnd ℂ) z‖ ≤ B := by
      calc
        _ ≤ ‖a‖*R+‖b‖*R := add_le_add h₁ h₂
        _ = (‖a‖+‖b‖)*R := by ring
        _ ≤ B := hBR
    exact ⟨(norm_add_le _ _).trans hsum,by linarith [norm_nonneg (b*(starRingEnd ℂ) z)],
      by linarith [norm_nonneg (a*z)]⟩
  have hwl : leafwise c (fun z => ‖L z‖ ≤ B ∧ ‖h z‖ ≤ B) (n+3) w :=
    leafwise_imp c _ _ (fun z hz => ⟨(bound z hz.1).1,hz.2⟩) _ _ hw
  have hvl : leafwise c (fun z => ‖L z‖ ≤ B ∧ ‖h z‖ ≤ B) (m+3) v :=
    leafwise_imp c _ _ (fun z hz => ⟨(bound z hz.1).1,hz.2⟩) _ _ hv
  have hp := (mean_error_moments c L h B e (n+3) w hB hwl hwfit).1
  have hq := (mean_error_moments c L h B e (m+3) v hB hvl hvfit).1
  rw [hw₂,sub_neg_eq_add] at hp
  rw [hv₂,sub_neg_eq_add] at hq
  have hprod := radial_contrast_anisotropy c d a b w v n m (2*B*e) hp hq
  have hprod' : ‖a‖*‖b‖*Δ ≤ 2*B*e :=
    (mul_le_mul_of_nonneg_left hgap (by positivity)).trans hprod
  have hmin := radial_contrast_minor_coefficient a b Δ s (2*B*e) hΔ.le hmax hprod'
  let δ := 2*B*e/(s*Δ)
  let η := e+R*δ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hminor : min ‖a‖ ‖b‖ ≤ δ := by
    dsimp only [δ]
    apply (le_div_iff₀ (mul_pos hs hΔ)).mpr
    calc
      _ = s*Δ*min ‖a‖ ‖b‖ := by ring
      _ ≤ _ := hmin
  change s^4*min ‖c-d‖ ‖(starRingEnd ℂ) c-d‖ ≤
    (2*B+2*B*(A^2+1)*C+4*B^3)*η*(2*A^2+1)
  rcases le_total ‖b‖ ‖a‖ with hba|hab
  · rw [max_eq_left hba] at hmax
    rw [min_eq_right hba] at hminor
    let f := fun z : ℂ => a*z
    have hstep : leafwise c (fun z => ‖f z-L z‖ ≤ R*δ) (n+3) w := by
      apply leafwise_imp c _ _ _ _ _ hw
      intro z hz
      have hconj : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by simp
      have hid : f z-L z = -(b*(starRingEnd ℂ) z) := by dsimp [f,L]; ring
      rw [hid,norm_neg,norm_mul,hconj]
      calc
        _ ≤ δ*R := mul_le_mul hminor hz.1 (norm_nonneg _) hδ
        _ = _ := by ring
    have hfit := mean_error_triangle c f L h (R*δ) e (n+3) w hstep hwfit
    have hfit' : realAverage c (fun z => ‖f z-h z‖) (n+3) w ≤ η := by
      dsimp only [η]; linarith only [hfit]
    have hfb : leafwise c (fun z => ‖f z‖ ≤ B ∧ ‖h z‖ ≤ B) (n+3) w :=
      leafwise_imp c _ _ (fun z hz => ⟨(bound z hz.1).2.1,hz.2⟩) _ _ hw
    obtain ⟨h₂,h₄⟩ := mean_error_moments c f h B η (n+3) w hB hfb hfit'
    dsimp only [f] at h₂ h₄
    rw [scaled_power_average,second_at_two c (n+1),hw₂] at h₂
    rw [scaled_power_average,fourth_at_three,hw₄] at h₄
    have hparam := oriented_moment_error c d a s A C B η hs hs₁ hA hC hB hη
      hmax ha hc hd h₂ h₄
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hparam
  · rw [max_eq_right hab] at hmax
    rw [min_eq_left hab] at hminor
    let f := fun z : ℂ => b*(starRingEnd ℂ) z
    have hstep : leafwise c (fun z => ‖f z-L z‖ ≤ R*δ) (n+3) w := by
      apply leafwise_imp c _ _ _ _ _ hw
      intro z hz
      have hid : f z-L z = -(a*z) := by dsimp [f,L]; ring
      rw [hid,norm_neg,norm_mul]
      calc
        _ ≤ δ*R := mul_le_mul hminor hz.1 (norm_nonneg _) hδ
        _ = _ := by ring
    have hfit := mean_error_triangle c f L h (R*δ) e (n+3) w hstep hwfit
    have hfit' : realAverage c (fun z => ‖f z-h z‖) (n+3) w ≤ η := by
      dsimp only [η]; linarith only [hfit]
    have hfb : leafwise c (fun z => ‖f z‖ ≤ B ∧ ‖h z‖ ≤ B) (n+3) w :=
      leafwise_imp c _ _ (fun z hz => ⟨(bound z hz.1).2.2,hz.2⟩) _ _ hw
    obtain ⟨h₂,h₄⟩ := mean_error_moments c f h B η (n+3) w hB hfb hfit'
    dsimp only [f] at h₂ h₄
    rw [conj_scaled_power_average,second_at_two c (n+1),hw₂] at h₂
    rw [conj_scaled_power_average,fourth_at_three,hw₄] at h₄
    simp only [map_neg,map_pow,map_sub] at h₂ h₄
    have hcc : ‖(starRingEnd ℂ) c‖ ≤ C := by simpa using hc
    have hparam := oriented_moment_error ((starRingEnd ℂ) c) d b s A C B η hs hs₁ hA hC hB hη
      hmax hb hcc hd h₂ h₄
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hparam


/-! ## Relative-contrast fiber collapse: the precise remaining H4 interface -/

/-- No uniform lower bound on radial contrast is demanded. The contrast may
decay if the effective fitting error e+2BR e/(s Δ) tends to zero. The source
clouds, depths, observation map and chart coefficients may change at every
tolerance. The four scale/support constants are fixed for the parameter pair. -/
def RelativeCloudObservation (c d : ℂ) (s A R B : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ →
    ∃ (a b w v : ℂ) (h : ℂ → ℂ) (n m : ℕ) (Δ e : ℝ),
      0 < Δ ∧ 0 ≤ e ∧ ‖a‖ ≤ A ∧ ‖b‖ ≤ A ∧ s ≤ max ‖a‖ ‖b‖ ∧
      (‖a‖+‖b‖)*R ≤ B ∧
      Δ ≤ ‖radialEnergy c (n+3) w-radialEnergy c (m+3) v‖ ∧
      leafwise c (fun z => ‖z‖ ≤ R ∧ ‖h z‖ ≤ B) (n+3) w ∧
      leafwise c (fun z => ‖z‖ ≤ R ∧ ‖h z‖ ≤ B) (m+3) v ∧
      realAverage c (fun z => ‖a*z+b*(starRingEnd ℂ) z-h z‖) (n+3) w ≤ e ∧
      realAverage c (fun z => ‖a*z+b*(starRingEnd ℂ) z-h z‖) (m+3) v ≤ e ∧
      average c (fun z => (h z)^2) (n+3) w = -d ∧
      average c (fun z => (h z)^2) (m+3) v = -d ∧
      average c (fun z => (h z)^4) (n+3) w = d^2-d ∧
      e+R*(2*B*e/(s*Δ)) ≤ τ

theorem eq_or_conj_of_relativeCloudObservation
    (c d : ℂ) (s A C R B : ℝ)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C)
    (hobs : RelativeCloudObservation c d s A R B) :
    d = c ∨ d = (starRingEnd ℂ) c := by
  by_contra! hne
  have hpos₁ : 0 < ‖c-d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.1.symm)
  have hpos₂ : 0 < ‖(starRingEnd ℂ) c-d‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne.2.symm)
  let D := s^4*min ‖c-d‖ ‖(starRingEnd ℂ) c-d‖
  have hD : 0 < D := by
    dsimp only [D]
    exact mul_pos (pow_pos hs _) (lt_min hpos₁ hpos₂)
  let K := (2*B+2*B*(A^2+1)*C+4*B^3)*(2*A^2+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let τ := D/(2*(K+1))
  have hτ : 0 < τ := by
    dsimp only [τ]
    exact div_pos hD (by linarith)
  obtain ⟨a,b,w,v,h,n,m,Δ,e,hΔ,he,ha,hb,hmax,hBR,hgap,hw,hv,hwfit,hvfit,hw₂,hv₂,hw₄,hfit⟩ :=
    hobs τ hτ
  have hbound := nonlinear_chart_radial_rigidity c d a b w v h n m s A C R B Δ e
    hs hs₁ hA hC hR hB hΔ he ha hb hmax hc hd hBR hgap hw hv hwfit hvfit hw₂ hv₂ hw₄
  have hle : D ≤ K*τ := by
    calc
      _ ≤ (2*B+2*B*(A^2+1)*C+4*B^3)*(e+R*(2*B*e/(s*Δ)))*(2*A^2+1) := hbound
      _ ≤ (2*B+2*B*(A^2+1)*C+4*B^3)*τ*(2*A^2+1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfit (by positivity)) (by positivity)
      _ = _ := by dsimp only [K]; ring
  have hle' : D ≤ (K+1)*τ :=
    hle.trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le)
  have hid : (K+1)*τ = D/2 := by
    dsimp only [τ]
    have hk : K+1 ≠ 0 := by linarith
    field_simp [hk] <;> ring
  rw [hid] at hle'
  linarith only [hD,hle']

/-- Actual Mandelbrot local-connectivity endpoint, conditional on the
relative-contrast observation interface on the chosen monotone fiber.
No canonical quotient or physical realization of the interface is supplied.
The four constants can depend on each parameter pair, not on tolerance. -/
theorem connected_basis_of_relativeCloudObservation
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : QuadraticMixedSusceptibility.mandelbrot → Y) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hf : ∀ y, IsPreconnected (q ⁻¹' {y}))
    (c : QuadraticMixedSusceptibility.mandelbrot)
    (hobs : ∀ d : QuadraticMixedSusceptibility.mandelbrot, q d = q c →
      ∃ s A R B : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ A ∧ 0 ≤ R ∧ 0 ≤ B ∧
        RelativeCloudObservation (c : ℂ) (d : ℂ) s A R B) :
    ∀ U ∈ 𝓝 c, ∃ V : Set QuadraticMixedSusceptibility.mandelbrot,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V := by
  apply connected_basis_of_intensity q hq hsurj hf c
  intro d hd
  obtain ⟨s,A,R,B,hs,hs₁,hA,hR,hB,hpair⟩ := hobs d hd
  have hc₃ := QuadraticMixedSusceptibility.mandelbrot_norm_le_three c.property
  have hd₃ := QuadraticMixedSusceptibility.mandelbrot_norm_le_three d.property
  rcases eq_or_conj_of_relativeCloudObservation (c : ℂ) (d : ℂ) s A 3 R B
      hs hs₁ hA (by norm_num) hR hB hc₃ hd₃ hpair with heq|heq
  · rw [heq]
  · rw [heq,parameterIntensity_conj]


/-! ## Referee certificates: actual root multisets, chart invertibility, and scope -/

/-- Allow an entirely different root selection. -/
def averageWith (r : ℂ → ℂ) (g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, w => g w
  | n+1, w => (averageWith r g n (r w)+averageWith r g n (-r w))/2

theorem average_root_choice_independent (c : ℂ) (r g : ℂ → ℂ)
    (hr : ∀ w, (r w)^2 = w-c) (n : ℕ) (w : ℂ) :
    averageWith r g n w = average c g n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change (averageWith r g n (r w)+averageWith r g n (-r w))/2 = _
    rw [ih,ih]
    exact (average_one_eq_pair c w (r w) (average c g n) (hr w)).symm

/-- List enumeration retains every leaf occurrence, including ramification. -/
def inverseLeaves (c : ℂ) : ℕ → ℂ → List ℂ
  | 0, w => [w]
  | n+1, w => inverseLeaves c n (root c w) ++ inverseLeaves c n (-root c w)

theorem inverseLeaves_length (c : ℂ) (n : ℕ) (w : ℂ) :
    (inverseLeaves c n w).length = 2^n := by
  induction n generalizing w with
  | zero => simp [inverseLeaves]
  | succ n ih =>
    simp only [inverseLeaves,List.length_append,ih,pow_succ]
    omega

theorem average_eq_leaf_sum (c : ℂ) (g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    average c g n w = ((inverseLeaves c n w).map g).sum / (2:ℂ)^n := by
  induction n generalizing w with
  | zero => simp [inverseLeaves,average]
  | succ n ih =>
    simp only [inverseLeaves,average,List.map_append,List.sum_append,ih,pow_succ]
    have hn : (2:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hn] <;> ring

/-- Polynomial of the actual global quadratic iterate (not a local return germ). -/
def orbitPolynomial (c : ℂ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.X
  | n+1 => (orbitPolynomial c n)^2+Polynomial.C c

theorem orbitPolynomial_eval (c z : ℂ) (n : ℕ) :
    (orbitPolynomial c n).eval z = QuadraticEscape.orbit c n z := by
  induction n with
  | zero => simp [orbitPolynomial,QuadraticEscape.orbit]
  | succ n ih =>
    simp only [orbitPolynomial,QuadraticEscape.orbit,Polynomial.eval_add,
      Polynomial.eval_pow,Polynomial.eval_C,ih]

/-- Exact monic factorization, including algebraic multiplicity at collisions.
The list-based average is therefore the normalized empirical integral over
the entire polynomial root multiset, not just a set of selected preimages. -/
theorem inverseLeaves_factorization (c : ℂ) (n : ℕ) (w : ℂ) :
    ((inverseLeaves c n w).map (fun z => Polynomial.X-Polynomial.C z)).prod =
      orbitPolynomial c n-Polynomial.C w := by
  induction n generalizing w with
  | zero => simp [inverseLeaves,orbitPolynomial]
  | succ n ih =>
    simp only [inverseLeaves,List.map_append,List.prod_append,ih,map_neg,orbitPolynomial]
    have hr : (Polynomial.C (root c w))^2 =
        Polynomial.C w-Polynomial.C c := by
      rw [← map_pow,root_sq,map_sub]
    calc
      _ = (orbitPolynomial c n)^2-(Polynomial.C (root c w))^2 := by ring
      _ = _ := by rw [hr]; ring

/-- Both singular values of the Joukowski affine chart are positive for
the exterior shells used by the counterexample. -/
theorem circleChart_minor_pos (R : ℝ) (hR : 1 < R) :
    0 < 1-(R^2)⁻¹ := by
  have hR2 : 1 < R^2 := by nlinarith [sq_nonneg (R-1)]
  have hpos : 0 < R^2 := by linarith
  have h : (R^2)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hpos).mpr (by simpa only [one_mul] using hR2)
  linarith

theorem circleChart_bijective (R : ℝ) (hR : 1 < R) :
    Function.Bijective (circleChart R) := by
  have hR0 : 0 < R := by linarith
  have hminor := circleChart_minor_pos R hR
  refine ⟨?_,?_⟩
  · intro x y hxy
    have h := (circleChart_distortion R hR0 x y).1
    rw [hxy,sub_self,norm_zero] at h
    by_contra hne
    have hnorm : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (not_lt_of_ge h) (mul_pos hminor hnorm)
  · intro z
    let q : ℝ := (R^2)⁻¹
    let x : ℂ := ⟨z.re/(1+q),z.im/(1-q)⟩
    have hp : 1+q ≠ 0 := by dsimp [q]; positivity
    have hm : 1-q ≠ 0 := hminor.ne'
    have hre (w : ℂ) : (circleChart R w).re = (1+q)*w.re := by
      change (w+(q : ℂ)*(starRingEnd ℂ) w).re = (1+q)*w.re
      have hcr : ((starRingEnd ℂ) w).re = w.re := by simp
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hcr]
      ring
    have him (w : ℂ) : (circleChart R w).im = (1-q)*w.im := by
      change (w+(q : ℂ)*(starRingEnd ℂ) w).im = (1-q)*w.im
      have hci : ((starRingEnd ℂ) w).im = -w.im := by simp
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hci]
      ring
    refine ⟨x,?_⟩
    apply Complex.ext
    · rw [hre]
      change (1+q)*(z.re/(1+q)) = z.re
      field_simp [hp]
    · rw [him]
      change (1-q)*(z.im/(1-q)) = z.im
      field_simp [hm]

/-- The two-real-number invariant classifies *exactly* modulo reflection. -/
theorem parameterIntensity_eq_iff (c d : ℂ) :
    parameterIntensity c = parameterIntensity d ↔
      d = c ∨ d = (starRingEnd ℂ) c := by
  constructor
  · exact parameter_eq_or_conj c d
  · rintro (h|h)
    · rw [h]
    · rw [h,parameterIntensity_conj]

/-- The relative observation condition is not logically weaker than
equality modulo conjugation: on the radius-three disk, the identity and
conjugation themselves supply exact witnesses with the two reference seeds.
Its utility is solely as a possible analytic way to *verify* rigidity. -/
theorem relativeCloudObservation_of_eq_or_conj (c d : ℂ) (hc : ‖c‖ ≤ 3)
    (h : d = c ∨ d = (starRingEnd ℂ) c) :
    RelativeCloudObservation c d 1 1 6 6 := by
  intro τ hτ
  obtain ⟨hw,hv,hgap⟩ := reference_cloud_radial_contrast c hc
  rcases h with heq|heq
  · subst d
    refine ⟨1,0,0,200000,(fun z => z),0,0,7,0,
      by norm_num,le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,
      hgap,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact leafwise_imp c _ _ (fun z hz => ⟨hz,hz⟩) 3 0 hw
    · exact leafwise_imp c _ _ (fun z hz => ⟨hz,hz⟩) 3 200000 hv
    · simpa only [one_mul,zero_mul,add_zero,sub_self,norm_zero,realAverage_const] using
        (show (0 : ℝ) ≤ 0 from le_rfl)
    · simpa only [one_mul,zero_mul,add_zero,sub_self,norm_zero,realAverage_const] using
        (show (0 : ℝ) ≤ 0 from le_rfl)
    · exact second_at_two c 1 0
    · exact second_at_two c 1 200000
    · exact fourth_at_three c 0 0
    · simpa using hτ.le
  · subst d
    refine ⟨0,1,0,200000,(fun z => (starRingEnd ℂ) z),0,0,7,0,
      by norm_num,le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,
      hgap,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact leafwise_imp c _ _ (fun z hz => ⟨hz,by simpa using hz⟩) 3 0 hw
    · exact leafwise_imp c _ _ (fun z hz => ⟨hz,by simpa using hz⟩) 3 200000 hv
    · simpa only [one_mul,zero_mul,zero_add,sub_self,norm_zero,realAverage_const] using
        (show (0 : ℝ) ≤ 0 from le_rfl)
    · simpa only [one_mul,zero_mul,zero_add,sub_self,norm_zero,realAverage_const] using
        (show (0 : ℝ) ≤ 0 from le_rfl)
    · have hh := conj_scaled_power_average c 1 3 2 0
      rw [second_at_two c 1 0,map_neg] at hh
      simpa only [one_mul,one_pow] using hh
    · have hh := conj_scaled_power_average c 1 3 2 200000
      rw [second_at_two c 1 200000,map_neg] at hh
      simpa only [one_mul,one_pow] using hh
    · have hh := conj_scaled_power_average c 1 3 4 0
      rw [fourth_at_three c 0 0,map_sub,map_pow] at hh
      simpa only [one_mul,one_pow] using hh
    · simpa using hτ.le

theorem relativeCloudObservation_eq_iff (c d : ℂ) (hc : ‖c‖ ≤ 3) (hd : ‖d‖ ≤ 3) :
    RelativeCloudObservation c d 1 1 6 6 ↔
      d = c ∨ d = (starRingEnd ℂ) c := by
  constructor
  · exact eq_or_conj_of_relativeCloudObservation c d 1 1 3 6 6
      (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) hc hd
  · exact relativeCloudObservation_of_eq_or_conj c d hc

end
end BlindInverseCloud
