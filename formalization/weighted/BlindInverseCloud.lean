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

end
end BlindInverseCloud
