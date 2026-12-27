import FastSatelliteParameters
import QuadraticCenterMultiplier

/-!
# The multiplier of a cycle never stalls on the closed unit disc

Follow a cycle of exact period `P` of `z ^ 2 + c` as the parameter `c` moves.  If its multiplier `λ`
has modulus at most one and `λ ≠ 1`, then `dλ/dc ≠ 0` (`multiplier_transverse_closed`).  So the
multiplier is a local coordinate in the parameter plane at every such cycle.

The proof uses the function `Q(z) = ∑ 1 / (z - bᵢ) ^ 2 + aᵢ / (z - bᵢ)` on the cycle `b₀, b₁, …`, with
the coefficients fixed by `aᵢ₊₁ = aᵢ / (2 bᵢ) - 1 / (2 bᵢ ^ 2)`.

1. `Data.push`: if `∑ aᵢ = 0`, then summing `Q / (2 z) ^ 2` over the two preimages gives back `Q`.
2. `Data.sum_eq`: `∑ aᵢ` is the logarithmic derivative of the multiplier.
3. `Data.integral_defect_le`: the mass of `|Q|` that is lost in this summation is at most
   `4 π log⁺ |λ|` (counted in the source plane, where it appears twice).
4. `Data.sum_ne_zero`: for `|λ| ≤ 1` nothing is lost, so `Q (-z) / Q z` is real, hence constant near
   the cycle, hence zero, which is impossible.  So `∑ aᵢ ≠ 0`.

At multiplier zero the archive's `center_multiplier_derivative_ne_zero` is used instead.
-/

open Set Filter Topology QuadraticEscape MeasureTheory Metric
namespace Transversality
open RayLanding JuliaExterior MandelbrotConnected PortraitRigidity FastSatellites AttractingParameters

/-- Pushing the principal parts forward by `w ↦ w ^ 2 + c`. -/
theorem push_simple {b c w : ℂ} (hw : w ≠ 0) (hb : b ≠ 0) (h1 : w ≠ b) (h2 : w ≠ -b) :
    (1 / (w - b) + 1 / (-w - b)) / (2 * w) ^ 2 =
      1 / (2 * b) * (1 / (w ^ 2 + c - (b ^ 2 + c)) - 1 / (w ^ 2 + c - c)) := by
  have k1 : w - b ≠ 0 := sub_ne_zero.2 h1
  have k2 : -w - b ≠ 0 := fun h => h2 (by linear_combination -h)
  have k3 : w ^ 2 + c - (b ^ 2 + c) ≠ 0 := by
    intro h; apply mul_ne_zero k1 k2; linear_combination -h
  have k4 : w ^ 2 + c - c ≠ 0 := by rw [add_sub_cancel_right]; exact pow_ne_zero _ hw
  field_simp
  ring

theorem push_double {b c w : ℂ} (hw : w ≠ 0) (hb : b ≠ 0) (h1 : w ≠ b) (h2 : w ≠ -b) :
    (1 / (w - b) ^ 2 + 1 / (-w - b) ^ 2) / (2 * w) ^ 2 =
      1 / (w ^ 2 + c - (b ^ 2 + c)) ^ 2 -
        1 / (2 * b ^ 2) * (1 / (w ^ 2 + c - (b ^ 2 + c)) - 1 / (w ^ 2 + c - c)) := by
  have k1 : w - b ≠ 0 := sub_ne_zero.2 h1
  have k2 : -w - b ≠ 0 := fun h => h2 (by linear_combination -h)
  have k3 : w ^ 2 + c - (b ^ 2 + c) ≠ 0 := by
    intro h; apply mul_ne_zero k1 k2; linear_combination -h
  have k4 : w ^ 2 + c - c ≠ 0 := by rw [add_sub_cancel_right]; exact pow_ne_zero _ hw
  field_simp
  ring

/-- The quadratic differential attached to a cycle `b` and simple coefficients `a`. -/
noncomputable def diff (P : ℕ) (a b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range P, (1 / (z - b i) ^ 2 + a i / (z - b i))

/-- A cycle with simple coefficients that make its differential invariant up to a pole at `c`. -/
structure Data (c : ℂ) (P : ℕ) (a b : ℕ → ℂ) : Prop where
  hP : 0 < P
  step : ∀ i, b (i + 1) = b i ^ 2 + c
  per : b P = b 0
  inj : ∀ i < P, ∀ j < P, b i = b j → i = j
  ne : ∀ i, b i ≠ 0
  coef : ∀ i, a (i + 1) = a i / (2 * b i) - 1 / (2 * b i ^ 2)
  aper : a P = a 0

theorem sum_shift {P : ℕ} {g : ℕ → ℂ} (h : g P = g 0) :
    ∑ i ∈ Finset.range P, g (i + 1) = ∑ i ∈ Finset.range P, g i := by
  have h1 := Finset.sum_range_succ g P
  have h2 := Finset.sum_range_succ' g P
  rw [h1, h] at h2
  exact (add_right_cancel h2).symm

/-- The differential is invariant under pushing forward, if the simple coefficients add up to zero. -/
theorem Data.push {c : ℂ} {P : ℕ} {a b : ℕ → ℂ} (h : Data c P a b)
    (h0 : ∑ i ∈ Finset.range P, a i = 0) {w : ℂ} (hw : w ≠ 0)
    (h1 : ∀ i, w ≠ b i) (h2 : ∀ i, w ≠ -b i) :
    (diff P a b w + diff P a b (-w)) / (2 * w) ^ 2 = diff P a b (w ^ 2 + c) := by
  have e1 : (diff P a b w + diff P a b (-w)) / (2 * w) ^ 2 =
      ∑ i ∈ Finset.range P, (1 / (w ^ 2 + c - b (i + 1)) ^ 2 +
        a (i + 1) * (1 / (w ^ 2 + c - b (i + 1))) - a (i + 1) * (1 / (w ^ 2 + c - c))) := by
    rw [diff, diff, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k1 := push_simple (c := c) hw (h.ne i) (h1 i) (h2 i)
    have k2 := push_double (c := c) hw (h.ne i) (h1 i) (h2 i)
    rw [← h.step i] at k1 k2
    have hb := h.ne i
    have e2 : (1 / (w - b i) ^ 2 + a i / (w - b i) + (1 / (-w - b i) ^ 2 + a i / (-w - b i))) /
        (2 * w) ^ 2 = (1 / (w - b i) ^ 2 + 1 / (-w - b i) ^ 2) / (2 * w) ^ 2 +
          a i * ((1 / (w - b i) + 1 / (-w - b i)) / (2 * w) ^ 2) := by ring
    rw [e2, k1, k2, h.coef i]
    generalize 1 / (w ^ 2 + c - b (i + 1)) ^ 2 = A
    generalize 1 / (w ^ 2 + c - b (i + 1)) = B
    generalize 1 / (w ^ 2 + c - c) = C
    ring
  rw [e1, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_shift h.aper, h0, zero_mul, sub_zero,
    sum_shift (g := fun i => 1 / (w ^ 2 + c - b i) ^ 2 + a i * (1 / (w ^ 2 + c - b i)))
      (by simp only [h.per, h.aper]), diff]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_image {f f' : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z) (hi : InjOn f s) (g : ℂ → ℝ) :
    ∫ w in f '' s, g w = ∫ z in s, ‖f' z‖ ^ 2 * g (f z) := by
  have h1 : ∀ z ∈ s, HasFDerivWithinAt f
      ((ContinuousLinearMap.toSpanSingleton ℂ (f' z)).restrictScalars ℝ) s z :=
    fun z hz => ((hf z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs h1 hi]
  refine setIntegral_congr_fun hs fun z _ => ?_
  have : |((ContinuousLinearMap.toSpanSingleton ℂ (f' z)).restrictScalars ℝ).det| =
      ‖f' z‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars]
    simp [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  simp only [this, smul_eq_mul]

theorem volume_slit (c : ℂ) : volume {w : ℂ | (w - c).im = 0} = 0 := by
  have h1 : volume {w : ℂ | w.im = 0} = 0 := by
    have := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.imLm) (by
      intro h
      have : Complex.I ∈ LinearMap.ker Complex.imLm := by rw [h]; trivial
      simp at this)
    convert this using 2; ext w; simp
  have h2 : {w : ℂ | (w - c).im = 0} = (fun w => w - c) ⁻¹' {w : ℂ | w.im = 0} := rfl
  have h3 := (measurePreserving_sub_right (volume : Measure ℂ) c).measure_preimage
    (s := {w : ℂ | w.im = 0}) (measurableSet_eq_fun (by fun_prop) (by fun_prop)).nullMeasurableSet
  rw [h2, h3, h1]

/-- Integrating over the full preimage of a set under `z ↦ z ^ 2 + c` counts the set twice. -/
theorem integral_preimage (c : ℂ) {A : Set ℂ} (hA : MeasurableSet A) {g : ℂ → ℝ}
    (hg : IntegrableOn (fun z => ‖2 * z‖ ^ 2 * g (z ^ 2 + c)) ((fun z => z ^ 2 + c) ⁻¹' A)) :
    ∫ z in (fun z => z ^ 2 + c) ⁻¹' A, ‖2 * z‖ ^ 2 * g (z ^ 2 + c) = 2 * ∫ w in A, g w := by
  set f : ℂ → ℂ := fun z => z ^ 2 + c with hf
  have hfm : Measurable f := by fun_prop
  have hB := hfm hA
  have half : ∀ e : ℝ, (e = 1 ∨ e = -1) →
      ∫ z in f ⁻¹' A ∩ {z | 0 < e * z.re}, ‖2 * z‖ ^ 2 * g (f z) = ∫ w in A, g w := by
    intro e he
    have hm : MeasurableSet (f ⁻¹' A ∩ {z : ℂ | 0 < e * z.re}) :=
      hB.inter (measurableSet_lt measurable_const (by fun_prop))
    rw [← integral_image hm (f := f) (f' := fun z => 2 * z) (fun z _ => by
      have := ((hasDerivAt_id z).pow 2).add_const c
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at this
      exact this)]
    · apply setIntegral_congr_set
      have hsub : f '' (f ⁻¹' A ∩ {z : ℂ | 0 < e * z.re}) ⊆ A := by
        rintro _ ⟨z, hz, rfl⟩; exact hz.1
      refine (LE.le.eventuallyLE hsub).antisymm ?_
      rw [ae_le_set]
      refine measure_mono_null ?_ (volume_slit c)
      rintro w ⟨hw, hn⟩
      by_contra him
      apply hn
      obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = w - c := ⟨(w - c) ^ ((1 : ℂ) / 2), by
        rw [← Complex.cpow_nat_mul]; norm_num⟩
      have hre : z.re ≠ 0 := by
        intro h0; apply him
        show (w - c).im = 0
        rw [← hz, sq, Complex.mul_im, h0]; ring
      have hz' : f z = w := by simp only [hf, hz, sub_add_cancel]
      have hz'' : f (-z) = w := by simp only [hf, neg_sq, hz, sub_add_cancel]
      rcases lt_or_gt_of_ne (show e * z.re ≠ 0 from mul_ne_zero (by rcases he with rfl | rfl <;> norm_num) hre) with h | h
      · exact ⟨-z, ⟨by rw [mem_preimage, hz'']; exact hw, by
          show 0 < e * (-z).re
          rw [Complex.neg_re]; linarith⟩, hz''⟩
      · exact ⟨z, ⟨by rw [mem_preimage, hz']; exact hw, h⟩, hz'⟩
    · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
      have h1 : (x - y) * (x + y) = 0 := by
        have : x ^ 2 + c = y ^ 2 + c := hxy
        linear_combination this
      rcases mul_eq_zero.1 h1 with h | h
      · exact sub_eq_zero.1 h
      · exfalso
        have : x.re + y.re = 0 := by rw [← Complex.add_re, h]; rfl
        have hx' : 0 < e * x.re := hx
        have hy' : 0 < e * y.re := hy
        have : e * x.re + e * y.re = 0 := by rw [← mul_add, this, mul_zero]
        linarith
  have hsplit : (f ⁻¹' A : Set ℂ) =ᵐ[volume]
      ((f ⁻¹' A ∩ {z : ℂ | 0 < 1 * z.re}) ∪ (f ⁻¹' A ∩ {z : ℂ | 0 < -1 * z.re}) : Set ℂ) := by
    have hsub : ((f ⁻¹' A ∩ {z : ℂ | 0 < 1 * z.re}) ∪ (f ⁻¹' A ∩ {z : ℂ | 0 < -1 * z.re})) ⊆
      f ⁻¹' A := union_subset inter_subset_left inter_subset_left
    refine Filter.EventuallyLE.antisymm ?_ (LE.le.eventuallyLE hsub)
    rw [ae_le_set]
    have h0 : volume {w : ℂ | w.re = 0} = 0 := by
      have := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.reLm) (by
        intro h
        have : (1 : ℂ) ∈ LinearMap.ker Complex.reLm := by rw [h]; trivial
        simp at this)
      convert this using 2; ext w; simp
    refine measure_mono_null ?_ h0
    rintro z ⟨hz, hn⟩
    show z.re = 0
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact hn (Or.inr ⟨hz, by show 0 < -1 * z.re; linarith⟩)
    · exact hn (Or.inl ⟨hz, by show 0 < 1 * z.re; linarith⟩)
  rw [setIntegral_congr_set hsplit, setIntegral_union, half 1 (Or.inl rfl), half (-1) (Or.inr rfl)]
  · ring
  · rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    have h1' : 0 < 1 * z.re := h1
    have h2' : 0 < -1 * z.re := h2
    linarith
  · exact hB.inter (measurableSet_lt measurable_const (by fun_prop))
  · exact hg.mono_set inter_subset_left
  · exact hg.mono_set inter_subset_left

theorem integral_ring {s r C : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    ∫ z in {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ < r}, (1 / ‖z‖ ^ 2 + C / ‖z‖) =
      2 * Real.pi * (Real.log (r / s) + C * (r - s)) := by
  have hm : MeasurableSet {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ < r} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  rw [← integral_indicator hm]
  have e1 : ({z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ < r}.indicator fun z => 1 / ‖z‖ ^ 2 + C / ‖z‖) =
      fun z : ℂ => (Ico s r).indicator (fun x => 1 / x ^ 2 + C / x) ‖z‖ := by
    ext z; simp only [indicator, mem_setOf_eq, mem_Ico]
  rw [e1, integral_fun_norm_addHaar volume (fun x => (Ico s r).indicator (fun x => 1 / x ^ 2 + C / x) x)]
  have e2 : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
      (Ico s r).indicator (fun x => 1 / x ^ 2 + C / x) y =
        (Ico s r).indicator (fun x => 1 / x + C) y := by
    intro y hy
    have hy' : y ≠ 0 := ne_of_gt hy
    simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul, indicator]
    split_ifs
    · field_simp
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi e2, setIntegral_indicator measurableSet_Ico]
  have e3 : Ioi (0 : ℝ) ∩ Ico s r = Ico s r :=
    inter_eq_right.2 fun x hx => lt_of_lt_of_le hs hx.1
  have e4 : ∫ x in Ico s r, (1 / x + C) = Real.log (r / s) + C * (r - s) := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsr,
      intervalIntegral.integral_add]
    · rw [integral_one_div_of_pos hs (hs.trans_le hsr)]; simp [mul_comm]
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hsr]
      exact continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (hs.trans_le hx.1)
    · exact intervalIntegrable_const
  rw [e3, e4]
  simp [Measure.real, Complex.volume_ball]
  ring

section
variable {c : ℂ} {P : ℕ} {a b : ℕ → ℂ}

theorem Data.near (h : Data c P a b) {i : ℕ} (hi : i < P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z, z ≠ b i → ‖z - b i‖ < r →
      ‖diff P a b z‖ ≤ 1 / ‖z - b i‖ ^ 2 + C / ‖z - b i‖ := by
  set g : ℂ → ℂ := fun z => ∑ j ∈ (Finset.range P).erase i, (1 / (z - b j) ^ 2 + a j / (z - b j))
  have hg : ContinuousAt g (b i) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hj
    have hne : b i - b j ≠ 0 := sub_ne_zero.2 fun e => hj.1 (h.inj i hi j hj.2 e).symm
    have h0 : ContinuousAt (fun z => z - b j) (b i) := by fun_prop
    have h1 : ContinuousAt (fun z => 1 / (z - b j) ^ 2) (b i) :=
      ContinuousAt.div continuousAt_const (h0.pow 2) (pow_ne_zero _ hne)
    have h2 : ContinuousAt (fun z => a j / (z - b j)) (b i) :=
      ContinuousAt.div continuousAt_const h0 hne
    exact h1.add h2
  have h1 : ∀ᶠ z in 𝓝 (b i), ‖g z‖ < ‖g (b i)‖ + 1 :=
    (hg.norm).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨‖a i‖ + (‖g (b i)‖ + 1), by positivity, ?_⟩
  have : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min e 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min he one_pos))
  filter_upwards [this] with r hr z hz hzr
  have hz0 : 0 < ‖z - b i‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hz1 : ‖z - b i‖ < 1 := hzr.trans (hr.trans_le (min_le_right _ _))
  have hgz := (h2 (y := z) (by rw [dist_eq_norm]; exact hzr.trans (hr.trans_le (min_le_left _ _)))).le
  have e1 : diff P a b z = (1 / (z - b i) ^ 2 + a i / (z - b i)) + g z := by
    rw [diff, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)]
  rw [e1]
  have k1 : ‖(1 : ℂ) / (z - b i) ^ 2‖ = 1 / ‖z - b i‖ ^ 2 := by simp
  have k2 : ‖a i / (z - b i)‖ = ‖a i‖ / ‖z - b i‖ := norm_div _ _
  have k3 : ‖g z‖ ≤ (‖g (b i)‖ + 1) / ‖z - b i‖ := by
    rw [le_div_iff₀ hz0]
    nlinarith [norm_nonneg (g z), norm_nonneg (g (b i))]
  calc _ ≤ ‖(1 : ℂ) / (z - b i) ^ 2‖ + ‖a i / (z - b i)‖ + ‖g z‖ := norm_add₃_le
    _ ≤ _ := by rw [k1, k2, add_div]; linarith

theorem integral_ring_le {u : ℂ} {s r C : ℝ} (hs : 0 < s) (hr : 0 < r) (hC : 0 ≤ C) {g : ℂ → ℝ}
    (hg : ∀ z, s ≤ ‖z - u‖ → ‖z - u‖ < r → g z ≤ 1 / ‖z - u‖ ^ 2 + C / ‖z - u‖)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) :
    IntegrableOn g {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ < r} ∧ ∫ z in {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ < r}, g z ≤
      2 * Real.pi * (max 0 (Real.log (r / s)) + C * r) := by
  have hpi := Real.pi_pos
  rcases lt_or_ge r s with h | h
  · have : {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ < r} = ∅ := by
      ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩; linarith
    rw [this]; refine ⟨integrableOn_empty, ?_⟩; simp only [Measure.restrict_empty, integral_zero_measure]
    have := le_max_left 0 (Real.log (r / s))
    positivity
  have hn : Continuous fun z : ℂ => ‖z - u‖ := by fun_prop
  have hm : MeasurableSet {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ < r} :=
    (measurableSet_le measurable_const hn.measurable).inter
      (measurableSet_lt hn.measurable measurable_const)
  have hcont : IntegrableOn (fun z => 1 / ‖z - u‖ ^ 2 + C / ‖z - u‖)
      {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ < r} := by
    have hK : IsCompact {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ ≤ r} := by
      refine (isCompact_closedBall u r).of_isClosed_subset ?_ fun z hz => ?_
      · exact (isClosed_le continuous_const hn).inter
          (isClosed_le hn continuous_const)
      · rw [mem_closedBall, dist_eq_norm]; exact hz.2
    refine (ContinuousOn.integrableOn_compact hK ?_).mono_set fun z hz => ⟨hz.1, hz.2.le⟩
    have : ∀ z ∈ {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ ≤ r}, ‖z - u‖ ≠ 0 :=
      fun z hz => (hs.trans_le hz.1).ne'
    exact (continuousOn_const.div (by fun_prop) fun z hz => pow_ne_zero _ (this z hz)).add
      (continuousOn_const.div (by fun_prop) this)
  have hi : IntegrableOn g {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ < r} := by
    refine Integrable.mono' hcont hgm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hm]
    exact Eventually.of_forall fun z hz => by
      rw [Real.norm_of_nonneg (hg0 z)]; exact hg z hz.1 hz.2
  refine ⟨hi, ?_⟩
  refine (setIntegral_mono_on hi hcont hm fun z hz => hg z hz.1 hz.2).trans ?_
  have e1 : ∫ z in {z : ℂ | s ≤ ‖z - u‖ ∧ ‖z - u‖ < r}, (1 / ‖z - u‖ ^ 2 + C / ‖z - u‖) =
      ∫ z in {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ < r}, (1 / ‖z‖ ^ 2 + C / ‖z‖) := by
    have := (measurePreserving_sub_right (volume : Measure ℂ) u).setIntegral_preimage_emb
      (MeasurableEquiv.subRight u).measurableEmbedding
      (fun z => 1 / ‖z‖ ^ 2 + C / ‖z‖) {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ < r}
    exact this
  rw [e1, integral_ring hs h]
  have := le_max_right 0 (Real.log (r / s))
  gcongr
  linarith

/-- The mass lost by the differential under pushing forward, seen in the source plane. -/
noncomputable def defect (P : ℕ) (a b : ℕ → ℂ) (c z : ℂ) : ℝ :=
  ‖diff P a b z‖ + ‖diff P a b (-z)‖ - ‖2 * z‖ ^ 2 * ‖diff P a b (z ^ 2 + c)‖

theorem Data.defect_nonneg (h : Data c P a b) (h0 : ∑ i ∈ Finset.range P, a i = 0) {z : ℂ}
    (hz : ∀ i, z ^ 2 + c ≠ b i) : 0 ≤ defect P a b c z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [defect]
  have h1 := h.push h0 hz0 (fun i e => hz (i + 1) (by rw [h.step, e]))
    (fun i e => hz (i + 1) (by rw [h.step, e, neg_sq]))
  have h2 : (2 * z) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hz0)
  rw [div_eq_iff h2] at h1
  have h3 : ‖2 * z‖ ^ 2 * ‖diff P a b (z ^ 2 + c)‖ = ‖diff P a b z + diff P a b (-z)‖ := by
    rw [h1, norm_mul (diff P a b (z ^ 2 + c)), norm_pow, mul_comm]
  rw [defect, h3]
  linarith [norm_add_le (diff P a b z) (diff P a b (-z))]

theorem Data.exists_index (h : Data c P a b) (i : ℕ) : ∃ j < P, b i = b j := by
  have hp : ∀ i, b (i + P) = b i := by
    intro i; induction i with
    | zero => rw [zero_add]; exact h.per
    | succ n ih => rw [show n + 1 + P = n + P + 1 by ring, h.step, ih, ← h.step]
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i P with hi | hi
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨j, hj, e⟩ := ih (i - P) (Nat.sub_lt (h.hP.trans_le hi) h.hP)
      exact ⟨j, hj, by rw [← e, ← hp (i - P), Nat.sub_add_cancel hi]⟩

theorem continuousOn_diff {s : Set ℂ} (hs : ∀ z ∈ s, ∀ i < P, z ≠ b i) :
    ContinuousOn (diff P a b) s := by
  refine continuousOn_finsetSum _ fun i hi => ?_
  have : ∀ z ∈ s, z - b i ≠ 0 := fun z hz => sub_ne_zero.2 (hs z hz i (Finset.mem_range.1 hi))
  exact (continuousOn_const.div (by fun_prop) fun z hz => pow_ne_zero _ (this z hz)).add
    (continuousOn_const.div (by fun_prop) this)

theorem measurable_diff : Measurable (diff P a b) := by
  unfold diff
  exact Finset.measurable_sum _ fun i _ => by fun_prop

theorem integral_biUnion_le {ι : Type*} (s : Finset ι) {S : ι → Set ℂ} {g : ℂ → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hS : ∀ i ∈ s, MeasurableSet (S i)) (hi : ∀ i ∈ s, IntegrableOn g (S i)) :
    IntegrableOn g (⋃ i ∈ s, S i) ∧ ∫ z in ⋃ i ∈ s, S i, g z ≤ ∑ i ∈ s, ∫ z in S i, g z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi' => hS i (Finset.mem_insert_of_mem hi'))
      (fun i hi' => hi i (Finset.mem_insert_of_mem hi'))
    have h3 := hi j (Finset.mem_insert_self _ _)
    have hm : MeasurableSet (S j) := hS j (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    refine ⟨h3.union h1, ?_⟩
    rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_right
      ((s.measurableSet_biUnion fun i hi' => hS i (Finset.mem_insert_of_mem hi')).diff hm) h3
      (h1.mono_set sdiff_subset)]
    have h4 : ∫ z in (⋃ i ∈ s, S i) \ S j, g z ≤ ∫ z in ⋃ i ∈ s, S i, g z :=
      setIntegral_mono_set h1 (Eventually.of_forall hg0) (LE.le.eventuallyLE sdiff_subset)
    linarith

end

section
variable {c : ℂ} {P : ℕ} {a b : ℕ → ℂ}

/-- The sizes of the discs removed around the points of the cycle. -/
noncomputable def wt (b : ℕ → ℂ) (i : ℕ) : ℝ := ∏ j ∈ Finset.range i, ‖2 * b j‖

noncomputable def nxt (P : ℕ) (b : ℕ → ℂ) (i : ℕ) : ℝ := if i + 1 = P then 1 else wt b (i + 1)

theorem Data.wt_pos (h : Data c P a b) (i : ℕ) : 0 < wt b i :=
  Finset.prod_pos fun j _ => norm_pos_iff.2 (mul_ne_zero two_ne_zero (h.ne j))

theorem Data.nxt_pos (h : Data c P a b) (i : ℕ) : 0 < nxt P b i := by
  unfold nxt; split_ifs
  · exact one_pos
  · exact h.wt_pos _

def far (P : ℕ) (b : ℕ → ℂ) (t : ℝ) : Set ℂ :=
  {w | ‖w‖ ≤ 1 / t ∧ ∀ i ∈ Finset.range P, t * wt b i ≤ ‖w - b i‖}

theorem isCompact_far (P : ℕ) (b : ℕ → ℂ) (t : ℝ) : IsCompact (far P b t) := by
  refine (isCompact_closedBall (0 : ℂ) (1 / t)).of_isClosed_subset ?_ fun w hw => ?_
  · refine (isClosed_le continuous_norm continuous_const).inter ?_
    have : {w : ℂ | ∀ i ∈ Finset.range P, t * wt b i ≤ ‖w - b i‖} =
        ⋂ i ∈ Finset.range P, {w : ℂ | t * wt b i ≤ ‖w - b i‖} := by ext w; simp
    show IsClosed {w : ℂ | ∀ i ∈ Finset.range P, t * wt b i ≤ ‖w - b i‖}
    rw [this]
    exact isClosed_biInter fun i _ => isClosed_le continuous_const
      (by fun_prop : Continuous fun w : ℂ => ‖w - b i‖)
  · rw [mem_closedBall_zero_iff]; exact hw.1

theorem Data.far_ne (h : Data c P a b) {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ far P b t) (i : ℕ) :
    w ≠ b i := by
  obtain ⟨j, hj, e⟩ := h.exists_index i
  rintro rfl
  have := hw.2 j (Finset.mem_range.2 hj)
  rw [e, sub_self, norm_zero] at this
  exact absurd this (not_le.2 (mul_pos ht (h.wt_pos j)))

theorem Data.sub_rings (h : Data c P a b) {t : ℝ} (ht : 0 < t) (ht1 : t * (1 + ‖c‖) ≤ 1) :
    (fun z => z ^ 2 + c) ⁻¹' far P b t \ far P b t ⊆ ⋃ i ∈ Finset.range P,
      {z : ℂ | t * nxt P b i / (2 * ‖b i‖ + t * wt b i) ≤ ‖z - b i‖ ∧ ‖z - b i‖ < t * wt b i} := by
  rintro z ⟨h1, h2⟩
  have h1' : z ^ 2 + c ∈ far P b t := h1
  have hz : ‖z‖ ≤ 1 / t := by
    by_contra hlt
    push Not at hlt
    have h3 : ‖z‖ ^ 2 ≤ 1 / t + ‖c‖ := by
      have := norm_sub_le (z ^ 2 + c) c
      rw [add_sub_cancel_right, norm_pow] at this
      linarith [h1'.1]
    have h4 : (1 / t) ^ 2 < ‖z‖ ^ 2 := by gcongr
    have h5 : 1 / t + ‖c‖ ≤ (1 / t) ^ 2 := by
      rw [div_pow, one_pow, div_add' _ _ _ ht.ne', div_le_div_iff₀ ht (by positivity)]
      have k1 : t ≤ 1 := by nlinarith [norm_nonneg c, mul_nonneg ht.le (norm_nonneg c)]
      have k2 : 1 + ‖c‖ * t ≤ 1 + ‖c‖ := by nlinarith [norm_nonneg c]
      have k3 : t * (1 + ‖c‖ * t) ≤ 1 := (mul_le_mul_of_nonneg_left k2 ht.le).trans ht1
      nlinarith
    linarith
  have h3 : ∃ i ∈ Finset.range P, ‖z - b i‖ < t * wt b i := by
    by_contra hn
    push Not at hn
    exact h2 ⟨hz, hn⟩
  obtain ⟨i, hi, hlt⟩ := h3
  refine mem_iUnion₂.2 ⟨i, hi, ?_, hlt⟩
  have h4 : t * nxt P b i ≤ ‖z ^ 2 + c - b (i + 1)‖ := by
    unfold nxt; split_ifs with e
    · have := h1'.2 0 (Finset.mem_range.2 h.hP)
      rw [e, h.per]
      simpa [wt] using this
    · exact h1'.2 (i + 1) (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
  have hp : 0 < 2 * ‖b i‖ + t * wt b i := by
    have := norm_nonneg (b i); have := mul_pos ht (h.wt_pos i); linarith
  rw [div_le_iff₀ hp]
  have h5 : z ^ 2 + c - b (i + 1) = (z - b i) * (z + b i) := by rw [h.step]; ring
  rw [h5, norm_mul] at h4
  have h6 : ‖z + b i‖ ≤ 2 * ‖b i‖ + t * wt b i := by
    calc ‖z + b i‖ = ‖(z - b i) + 2 * b i‖ := by congr 1; ring
      _ ≤ ‖z - b i‖ + ‖2 * b i‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, Complex.norm_two]; linarith
  exact h4.trans (by gcongr)

theorem Data.integral_defect_far (h : Data c P a b) (h0 : ∑ i ∈ Finset.range P, a i = 0) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ K ⊆ (fun z => z ^ 2 + c) ⁻¹' far P b t, 
      ∫ z in K, defect P a b c z ≤ 2 * ∑ i ∈ Finset.range P, 2 * Real.pi *
        (max 0 (Real.log (wt b i * (2 * ‖b i‖ + t * wt b i) / nxt P b i)) + C * (t * wt b i)) := by
  have h1 : ∀ i, ∃ C : ℝ, i < P → 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z, z ≠ b i → ‖z - b i‖ < r →
      ‖diff P a b z‖ ≤ 1 / ‖z - b i‖ ^ 2 + C / ‖z - b i‖ := by
    intro i
    rcases lt_or_ge i P with hi | hi
    · obtain ⟨C, hC⟩ := h.near hi; exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h (not_lt.2 hi)⟩
  choose C hC using h1
  have hle : ∀ i ∈ Finset.range P, C i ≤ ∑ j ∈ Finset.range P, C j := fun i hi =>
    Finset.single_le_sum (fun j hj => (hC j (Finset.mem_range.1 hj)).1) hi
  refine ⟨∑ i ∈ Finset.range P, C i, ?_⟩
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range P, ∀ z, z ≠ b i → ‖z - b i‖ < t * wt b i →
      ‖diff P a b z‖ ≤ 1 / ‖z - b i‖ ^ 2 + C i / ‖z - b i‖ := by
    rw [Finset.eventually_all]
    intro i hi
    have : Tendsto (fun t : ℝ => t * wt b i) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => t * wt b i) (𝓝 0) (𝓝 (0 * wt b i)) :=
          tendsto_id.mul_const _
        rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht (h.wt_pos i)
    exact this.eventually (hC i (Finset.mem_range.1 hi)).2
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (1 + ‖c‖) ≤ 1 := by
    have : Tendsto (fun t : ℝ => t * (1 + ‖c‖)) (𝓝 0) (𝓝 (0 * (1 + ‖c‖))) := tendsto_id.mul_const _
    rw [zero_mul] at this
    exact nhdsWithin_le_nhds (this.eventually (ge_mem_nhds one_pos))
  filter_upwards [h2, h3, self_mem_nhdsWithin] with t ht2 ht3 ht K hK
  have ht' : 0 < t := ht
  set f : ℂ → ℂ := fun z => z ^ 2 + c with hf
  have hfc : Continuous f := by fun_prop
  set A := far P b t
  have hA : IsCompact A := isCompact_far P b t
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hBc : IsCompact (f ⁻¹' A) := by
    refine (isCompact_closedBall (0 : ℂ) (1 / t + ‖c‖ + 1)).of_isClosed_subset
      (hA.isClosed.preimage hfc) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have h4 : ‖z ^ 2 + c‖ ≤ 1 / t := (show f z ∈ A from hz).1
    have := norm_sub_le (z ^ 2 + c) c
    rw [add_sub_cancel_right, norm_pow] at this
    nlinarith [norm_nonneg z, norm_nonneg c, one_div_pos.2 ht', sq_nonneg (‖z‖ - 1)]
  have hBm : MeasurableSet (f ⁻¹' A) := hBc.isClosed.measurableSet
  have ne1 : ∀ z ∈ f ⁻¹' A, ∀ i, z ≠ b i := fun z hz i e =>
    h.far_ne ht' hz (i + 1) (by rw [h.step, e])
  have ne2 : ∀ z ∈ f ⁻¹' A, ∀ i, -z ≠ b i := fun z hz i e =>
    h.far_ne ht' hz (i + 1) (by rw [h.step, ← e]; simp [hf])
  have c1 : ContinuousOn (fun z => ‖diff P a b z‖) (f ⁻¹' A) :=
    (continuousOn_diff fun z hz i _ => ne1 z hz i).norm
  have c2 : ContinuousOn (fun z => ‖diff P a b (-z)‖) (f ⁻¹' A) :=
    ((continuousOn_diff (s := {z | ∀ i, z ≠ b i}) fun z hz i _ => hz i).comp
      continuousOn_neg fun z hz => ne2 z hz).norm
  have c0 : ContinuousOn (fun z => ‖diff P a b z‖) A :=
    (continuousOn_diff fun z hz i _ => h.far_ne ht' hz i).norm
  have c3 : ContinuousOn (fun z => ‖2 * z‖ ^ 2 * ‖diff P a b (z ^ 2 + c)‖) (f ⁻¹' A) :=
    (by fun_prop : Continuous fun z : ℂ => ‖2 * z‖ ^ 2).continuousOn.mul
      (c0.comp hfc.continuousOn fun z hz => hz)
  have i1 := c1.integrableOn_compact (μ := volume) hBc
  have i2 := c2.integrableOn_compact (μ := volume) hBc
  have i3 := c3.integrableOn_compact (μ := volume) hBc
  have i0 := c0.integrableOn_compact (μ := volume) hA
  have e3 : ∫ z in f ⁻¹' A, ‖2 * z‖ ^ 2 * ‖diff P a b (z ^ 2 + c)‖ =
      2 * ∫ w in A, ‖diff P a b w‖ :=
    integral_preimage c hAm (g := fun w => ‖diff P a b w‖) i3
  have e2 : ∫ z in f ⁻¹' A, ‖diff P a b (-z)‖ = ∫ z in f ⁻¹' A, ‖diff P a b z‖ := by
    have := (Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℂ).measurableEmbedding (fun z => ‖diff P a b z‖) (f ⁻¹' A)
    have hs : (Neg.neg ⁻¹' (f ⁻¹' A) : Set ℂ) = f ⁻¹' A := by
      ext z; simp only [mem_preimage, hf, neg_sq]
    rw [hs] at this
    exact this
  have hd : IntegrableOn (defect P a b c) (f ⁻¹' A) := (i1.add i2).sub i3
  have s1 : ∫ z in K, defect P a b c z ≤ ∫ z in f ⁻¹' A, defect P a b c z := by
    refine setIntegral_mono_set hd ?_ (LE.le.eventuallyLE hK)
    rw [EventuallyLE, ae_restrict_iff' hBm]
    exact Eventually.of_forall fun z hz => h.defect_nonneg h0 fun i => h.far_ne ht' hz i
  have s2 : ∫ z in f ⁻¹' A, defect P a b c z =
      2 * ((∫ z in f ⁻¹' A, ‖diff P a b z‖) - ∫ w in A, ‖diff P a b w‖) := by
    have : ∫ z in f ⁻¹' A, defect P a b c z = ((∫ z in f ⁻¹' A, ‖diff P a b z‖) +
        ∫ z in f ⁻¹' A, ‖diff P a b (-z)‖) -
          ∫ z in f ⁻¹' A, ‖2 * z‖ ^ 2 * ‖diff P a b (z ^ 2 + c)‖ := by
      rw [← integral_add i1 i2]
      exact integral_sub (i1.add i2) i3
    rw [this, e2, e3]; ring
  have s3 : ∫ z in f ⁻¹' A, ‖diff P a b z‖ ≤
      (∫ z in f ⁻¹' A \ A, ‖diff P a b z‖) + ∫ w in A, ‖diff P a b w‖ := by
    rw [← integral_inter_add_sdiff hAm i1, add_comm]
    have : ∫ z in f ⁻¹' A ∩ A, ‖diff P a b z‖ ≤ ∫ w in A, ‖diff P a b w‖ :=
      setIntegral_mono_set i0 (Eventually.of_forall fun _ => norm_nonneg _)
        (LE.le.eventuallyLE inter_subset_right)
    linarith
  have hmeas : Measurable fun z => ‖diff P a b z‖ := measurable_diff.norm
  have ring : ∀ i ∈ Finset.range P, _ := fun i hi =>
    integral_ring_le (u := b i) (s := t * nxt P b i / (2 * ‖b i‖ + t * wt b i)) (r := t * wt b i)
      (C := ∑ j ∈ Finset.range P, C j) (g := fun z => ‖diff P a b z‖)
      (by have := h.nxt_pos i; have := h.wt_pos i; positivity)
      (mul_pos ht' (h.wt_pos i))
      (((hC i (Finset.mem_range.1 hi)).1).trans (hle i hi))
      (fun z hz1 hz2 => by
        have hz0 : 0 < ‖z - b i‖ := lt_of_lt_of_le
          (by have := h.nxt_pos i; have := h.wt_pos i; positivity) hz1
        refine (ht2 i hi z (sub_ne_zero.1 (norm_pos_iff.1 hz0)) hz2).trans ?_
        have := hle i hi
        gcongr)
      hmeas (fun _ => norm_nonneg _)
  have hRm : ∀ i ∈ Finset.range P, MeasurableSet {z : ℂ |
      t * nxt P b i / (2 * ‖b i‖ + t * wt b i) ≤ ‖z - b i‖ ∧ ‖z - b i‖ < t * wt b i} := by
    intro i _
    have hn : Continuous fun z : ℂ => ‖z - b i‖ := by fun_prop
    exact (measurableSet_le measurable_const hn.measurable).inter
      (measurableSet_lt hn.measurable measurable_const)
  obtain ⟨u1, u2⟩ := integral_biUnion_le (Finset.range P) (g := fun z => ‖diff P a b z‖)
    (fun _ => norm_nonneg _) hRm fun i hi => (ring i hi).1
  have s4 : ∫ z in f ⁻¹' A \ A, ‖diff P a b z‖ ≤ _ :=
    (setIntegral_mono_set u1 (Eventually.of_forall fun _ => norm_nonneg _)
      (LE.le.eventuallyLE (h.sub_rings ht' ht3))).trans u2
  have s5 := s4.trans (Finset.sum_le_sum fun i hi => (ring i hi).2)
  have e5 : ∀ i, t * wt b i / (t * nxt P b i / (2 * ‖b i‖ + t * wt b i)) =
      wt b i * (2 * ‖b i‖ + t * wt b i) / nxt P b i := by
    intro i
    have := (h.nxt_pos i).ne'; have := (h.wt_pos i).ne'
    have : 2 * ‖b i‖ + t * wt b i ≠ 0 := by
      have := h.wt_pos i; positivity
    field_simp
  simp only [e5] at s5
  linarith

end

section
variable {c : ℂ} {P : ℕ} {a b : ℕ → ℂ}

theorem Data.ratio (h : Data c P a b) {i : ℕ} (_ : i < P) :
    wt b i * (2 * ‖b i‖ + 0 * wt b i) / nxt P b i =
      if i + 1 = P then ‖∏ j ∈ Finset.range P, 2 * b j‖ else 1 := by
  have e : wt b i * (2 * ‖b i‖ + 0 * wt b i) = wt b (i + 1) := by
    rw [wt, wt, Finset.prod_range_succ, norm_mul, Complex.norm_two]; ring
  rw [e, nxt]
  split_ifs with hP
  · rw [div_one, hP, wt, norm_prod]
  · exact div_self (h.wt_pos _).ne'

/-- **The total mass lost by the differential is at most `4 π log⁺ |λ|`** (counted in the source
plane, where it appears twice). -/
theorem Data.integral_defect_le (h : Data c P a b) (h0 : ∑ i ∈ Finset.range P, a i = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKb : ∀ z ∈ K, ∀ i, z ^ 2 + c ≠ b i) :
    ∫ z in K, defect P a b c z ≤
      4 * Real.pi * max 0 (Real.log ‖∏ j ∈ Finset.range P, 2 * b j‖) := by
  obtain ⟨C, hC⟩ := h.integral_defect_far h0
  have hsub : ∀ᶠ t : ℝ in 𝓝[>] 0, K ⊆ (fun z => z ^ 2 + c) ⁻¹' far P b t := by
    have hcomp : IsCompact ((fun z => z ^ 2 + c) '' K) := hK.image (by fun_prop)
    obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
    have k1 : ∀ᶠ t : ℝ in 𝓝[>] 0, M ≤ 1 / t := by
      have := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
      filter_upwards [this.eventually_ge_atTop M] with t ht
      rwa [one_div]
    have k2 : ∀ i ∈ Finset.range P, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ K, t * wt b i ≤ ‖z ^ 2 + c - b i‖ := by
      intro i _
      rcases K.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne
        (f := fun z => ‖z ^ 2 + c - b i‖) (by fun_prop)
      have hpos : 0 < ‖z0 ^ 2 + c - b i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hKb z0 hz0 i))
      have : Tendsto (fun t : ℝ => t * wt b i) (𝓝 0) (𝓝 (0 * wt b i)) := tendsto_id.mul_const _
      rw [zero_mul] at this
      filter_upwards [nhdsWithin_le_nhds (this.eventually (ge_mem_nhds hpos))] with t ht z hz
      exact le_trans ht (hmin hz)
    filter_upwards [k1, (Finset.eventually_all _).2 k2] with t h1 h2 z hz
    exact ⟨(hM _ (mem_image_of_mem _ hz)).trans h1, fun i hi => h2 i hi z hz⟩
  have hev := (hC.and hsub).mono fun t ht => ht.1 K ht.2
  have hlim : Tendsto (fun t : ℝ => 2 * ∑ i ∈ Finset.range P, 2 * Real.pi *
      (max 0 (Real.log (wt b i * (2 * ‖b i‖ + t * wt b i) / nxt P b i)) + C * (t * wt b i)))
      (𝓝[>] 0) (𝓝 (2 * ∑ i ∈ Finset.range P, 2 * Real.pi *
      (max 0 (Real.log (wt b i * (2 * ‖b i‖ + 0 * wt b i) / nxt P b i)) + C * (0 * wt b i)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine (tendsto_finsetSum _ fun i hi => ?_).const_mul _
    refine Tendsto.const_mul _ ?_
    have hc1 : ContinuousAt (fun t : ℝ => wt b i * (2 * ‖b i‖ + t * wt b i) / nxt P b i) 0 := by
      fun_prop
    have hne : wt b i * (2 * ‖b i‖ + 0 * wt b i) / nxt P b i ≠ 0 := by
      have h1 := h.wt_pos i
      have h2 := norm_pos_iff.2 (h.ne i)
      have h3 := h.nxt_pos i
      rw [zero_mul, add_zero]; positivity
    have hc2 : ContinuousAt (fun t : ℝ =>
        max 0 (Real.log (wt b i * (2 * ‖b i‖ + t * wt b i) / nxt P b i))) 0 :=
      continuousAt_const.max (hc1.log hne)
    have hc3 : ContinuousAt (fun t : ℝ => C * (t * wt b i)) 0 := by fun_prop
    exact hc2.add hc3
  refine (ge_of_tendsto hlim hev).trans (le_of_eq ?_)
  have e : ∀ i ∈ Finset.range P, 2 * Real.pi *
      (max 0 (Real.log (wt b i * (2 * ‖b i‖ + 0 * wt b i) / nxt P b i)) + C * (0 * wt b i)) =
      if i = P - 1 then 2 * Real.pi * max 0 (Real.log ‖∏ j ∈ Finset.range P, 2 * b j‖) else 0 := by
    intro i hi
    rw [h.ratio (Finset.mem_range.1 hi)]
    have := h.hP
    by_cases hi1 : i + 1 = P
    · rw [if_pos hi1, if_pos (by omega)]; ring
    · rw [if_neg hi1, if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' , if_pos (Finset.mem_range.2 (by have := h.hP; omega))]
  ring

end

section
variable {c : ℂ} {P : ℕ} {a b : ℕ → ℂ}

theorem analyticOnNhd_diff : AnalyticOnNhd ℂ (diff P a b) (range b)ᶜ := by
  intro z hz
  have : ∀ i, z - b i ≠ 0 := fun i => sub_ne_zero.2 fun e => hz ⟨i, e.symm⟩
  unfold diff
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h1 : AnalyticAt ℂ (fun z => z - b i) z := analyticAt_id.sub analyticAt_const
  exact (analyticAt_const.div (h1.pow 2) (pow_ne_zero _ (this i))).add
    (analyticAt_const.div h1 (this i))

theorem Data.finite_range (h : Data c P a b) : (range b).Finite := by
  refine ((Finset.range P).finite_toSet.image b).subset ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, e⟩ := h.exists_index i
  exact ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 hj), e.symm⟩

theorem Data.neg_notMem (h : Data c P a b) (i : ℕ) : -b i ∉ range b := by
  rintro ⟨j, e⟩
  obtain ⟨i', hi', ei⟩ := h.exists_index i
  obtain ⟨j', hj', ej⟩ := h.exists_index j
  rw [ei] at e
  rw [ej] at e
  have h1 : b (i' + 1) = b (j' + 1) := by rw [h.step, h.step, e, neg_sq]
  have h2 : i' = j' := by
    have k : ∀ n < P, ∃ m < P, b (n + 1) = b m ∧ (m = n + 1 ∨ (n + 1 = P ∧ m = 0)) := by
      intro n hn
      rcases lt_or_ge (n + 1) P with h3 | h3
      · exact ⟨n + 1, h3, rfl, Or.inl rfl⟩
      · have : n + 1 = P := by omega
        exact ⟨0, h.hP, by rw [this, h.per], Or.inr ⟨this, rfl⟩⟩
    obtain ⟨m, hm, e1, h3⟩ := k i' hi'
    obtain ⟨n, hn, e2, h4⟩ := k j' hj'
    have := h.inj m hm n hn (by rw [← e1, ← e2, h1])
    omega
  rw [h2] at e
  exact h.ne j' (by linear_combination e / 2)

/-- The differential multiplied by the square of the distance to a point of the cycle. -/
theorem Data.exists_factor (h : Data c P a b) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (b 0) ∧ g (b 0) = 1 ∧
    ∀ᶠ z in 𝓝[≠] (b 0), (z - b 0) ^ 2 * diff P a b z = g z := by
  set r : ℂ → ℂ := fun z => ∑ j ∈ (Finset.range P).erase 0, (1 / (z - b j) ^ 2 + a j / (z - b j))
  have hr : AnalyticAt ℂ r (b 0) := by
    refine Finset.analyticAt_fun_sum _ fun j hj => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hj
    have hne : b 0 - b j ≠ 0 := sub_ne_zero.2 fun e => hj.1 (h.inj 0 h.hP j hj.2 e).symm
    have h1 : AnalyticAt ℂ (fun z => z - b j) (b 0) := analyticAt_id.sub analyticAt_const
    exact (analyticAt_const.div (h1.pow 2) (pow_ne_zero _ hne)).add
      (analyticAt_const.div h1 hne)
  have h1 : AnalyticAt ℂ (fun z => z - b 0) (b 0) := analyticAt_id.sub analyticAt_const
  refine ⟨fun z => 1 + a 0 * (z - b 0) + (z - b 0) ^ 2 * r z,
    (analyticAt_const.add (analyticAt_const.mul h1)).add ((h1.pow 2).mul hr), by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z - b 0 ≠ 0 := sub_ne_zero.2 hz
  rw [diff, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 h.hP)]
  show (z - b 0) ^ 2 * (1 / (z - b 0) ^ 2 + a 0 / (z - b 0) + r z) = _
  field_simp

theorem continuousOn_defect : ContinuousOn (defect P a b c) {z | ∀ i, z ^ 2 + c ≠ b i ∧ z ≠ b i ∧ -z ≠ b i} := by
  have h1 : ContinuousOn (diff P a b) {z | ∀ i, z ≠ b i} :=
    continuousOn_diff fun z hz i _ => hz i
  refine ContinuousOn.sub (ContinuousOn.add (h1.mono fun z hz i => (hz i).2.1).norm
    (h1.comp continuousOn_neg fun z hz i => (hz i).2.2).norm) ?_
  exact (by fun_prop : Continuous fun z : ℂ => ‖2 * z‖ ^ 2).continuousOn.mul
    (h1.comp (by fun_prop : Continuous fun z : ℂ => z ^ 2 + c).continuousOn fun z hz i => (hz i).1).norm

/-- If the multiplier has modulus at most one, no mass is lost anywhere. -/
theorem Data.defect_eq_zero (h : Data c P a b) (h0 : ∑ i ∈ Finset.range P, a i = 0)
    (hl : ‖∏ j ∈ Finset.range P, 2 * b j‖ ≤ 1) {z : ℂ} (hz : ∀ i, z ^ 2 + c ≠ b i) :
    defect P a b c z = 0 := by
  set U := {z | ∀ i, z ^ 2 + c ≠ b i} with hU
  have hUe : U = ((fun z => z ^ 2 + c) ⁻¹' range b)ᶜ := by
    ext z; simp [hU, eq_comm]
  have hUo : IsOpen U := by
    rw [hUe]
    exact (h.finite_range.isClosed.preimage (by fun_prop)).isOpen_compl
  have hcont : ContinuousOn (defect P a b c) U := continuousOn_defect.mono fun z hz i =>
    ⟨hz i, fun e => hz (i + 1) (by rw [h.step, e]), fun e => hz (i + 1) (by rw [h.step, ← e, neg_sq])⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hz)
  have hK := isCompact_closedBall z r
  have h1 := h.integral_defect_le h0 hK fun w hw => hsub hw
  have hlog : max 0 (Real.log ‖∏ j ∈ Finset.range P, 2 * b j‖) = 0 :=
    max_eq_left (Real.log_nonpos (norm_nonneg _) hl)
  rw [hlog, mul_zero] at h1
  have hnn : ∀ w ∈ closedBall z r, 0 ≤ defect P a b c w := fun w hw => h.defect_nonneg h0 (hsub hw)
  have hint : IntegrableOn (defect P a b c) (closedBall z r) :=
    (hcont.mono hsub).integrableOn_compact hK
  have h2 : ∫ w in closedBall z r, defect P a b c w = 0 :=
    le_antisymm h1 (setIntegral_nonneg measurableSet_closedBall hnn)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall hnn)) hint] at h2
  have h3 : defect P a b c =ᵐ[volume.restrict (ball z r)] fun _ => 0 :=
    ae_mono (Measure.restrict_mono ball_subset_closedBall le_rfl) h2
  exact Measure.eqOn_open_of_ae_eq h3 isOpen_ball
    (hcont.mono (ball_subset_closedBall.trans hsub)) continuousOn_const (mem_ball_self hr)

/-- **There is no invariant differential on a cycle whose multiplier has modulus at most one.** -/
theorem Data.sum_ne_zero (h : Data c P a b)
    (hl : ‖∏ j ∈ Finset.range P, 2 * b j‖ ≤ 1) : ∑ i ∈ Finset.range P, a i ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hg1, hgQ⟩ := h.exists_factor
  have hneg : AnalyticAt ℂ (fun z => diff P a b (-z)) (b 0) :=
    (analyticOnNhd_diff _ (h.neg_notMem 0)).comp_of_eq analyticAt_id.neg rfl
  set φ : ℂ → ℂ := fun z => (z - b 0) ^ 2 * diff P a b (-z) / g z with hφ
  have hφa : AnalyticAt ℂ φ (b 0) :=
    (((analyticAt_id.sub analyticAt_const).pow 2).mul hneg).div hg (by rw [hg1]; exact one_ne_zero)
  have hφ0 : φ (b 0) = 0 := by simp [hφ]
  have hgne : ∀ᶠ z in 𝓝 (b 0), g z ≠ 0 :=
    hg.continuousAt.eventually_ne (by rw [hg1]; exact one_ne_zero)
  have hoff : ∀ᶠ z in 𝓝[≠] (b 0), ∀ i, z ^ 2 + c ≠ b i := by
    have hf : ((fun z : ℂ => z ^ 2 + c) ⁻¹' range b).Finite := by
      refine h.finite_range.preimage' fun w _ => ?_
      have : {z : ℂ | z ^ 2 + c = w} ⊆ (Polynomial.X ^ 2 + Polynomial.C (c - w) : Polynomial ℂ).rootSet ℂ := by
        intro z hz
        have hne : (Polynomial.X ^ 2 + Polynomial.C (c - w) : Polynomial ℂ) ≠ 0 :=
          (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero
        rw [Polynomial.mem_rootSet_of_ne hne]
        have : z ^ 2 + c = w := hz
        simp [← this]
      exact (Polynomial.rootSet_finite _ _).subset this
    have := hf.isClosed.isOpen_compl
    have h2 : ∀ᶠ z in 𝓝[≠] (b 0), z ∉ ((fun z : ℂ => z ^ 2 + c) ⁻¹' range b) \ {b 0} := by
      refine nhdsWithin_le_nhds ((hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds ?_)
      simp
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hz1 i e
    exact hz ⟨⟨i, e.symm⟩, hz1⟩
  have hreal : ∀ᶠ z in 𝓝[≠] (b 0), ∃ t : ℝ, 0 ≤ t ∧ φ z = t := by
    filter_upwards [hoff, hgQ, nhdsWithin_le_nhds hgne, self_mem_nhdsWithin] with z hz h1 h2 h3
    have hz0 : z - b 0 ≠ 0 := sub_ne_zero.2 h3
    have hQ : diff P a b z ≠ 0 := by
      intro e; rw [e, mul_zero] at h1; exact h2 h1.symm
    have hzz : z ≠ 0 := by
      rintro rfl
      have hd := h.defect_eq_zero h0 hl hz
      simp only [defect, neg_zero, mul_zero, norm_zero] at hd
      have := norm_pos_iff.2 hQ
      nlinarith
    have hd := h.defect_eq_zero h0 hl hz
    have hp := h.push h0 hzz (fun i e => hz (i + 1) (by rw [h.step, e]))
      (fun i e => hz (i + 1) (by rw [h.step, e, neg_sq]))
    rw [div_eq_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero hzz))] at hp
    have h4 : ‖diff P a b z + diff P a b (-z)‖ = ‖diff P a b z‖ + ‖diff P a b (-z)‖ := by
      rw [hp, norm_mul (diff P a b (z ^ 2 + c)), norm_pow]
      rw [defect] at hd; linarith
    obtain ⟨t, ht, e⟩ := (sameRay_iff_norm_add.2 h4).exists_nonneg_left hQ
    refine ⟨t, ht, ?_⟩
    have e' : diff P a b (-z) = t * diff P a b z := by rw [← e]; simp
    show (z - b 0) ^ 2 * diff P a b (-z) / g z = t
    rw [e', ← h1]
    field_simp
  have hconst : ∀ᶠ z in 𝓝 (b 0), φ z = 0 := by
    rcases hφa.eventually_constant_or_nhds_le_map_nhds with h1 | h1
    · filter_upwards [h1] with z hz; rw [hz, hφ0]
    · exfalso
      rw [hφ0] at h1
      have hreal' : ∀ᶠ z in 𝓝 (b 0), (φ z).im = 0 := by
        rw [eventually_nhdsWithin_iff] at hreal
        filter_upwards [hreal] with z hz
        by_cases e : z = b 0
        · rw [e, hφ0]; rfl
        · obtain ⟨t, -, ht⟩ := hz e; rw [ht]; exact Complex.ofReal_im t
      have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), w.im = 0 := h1 hreal'
      obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1 h2
      have := h3 (y := ((e / 2 : ℝ) : ℂ) * Complex.I) (by
        rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]; linarith)
      simp at this; linarith
  have hzero : ∀ᶠ z in 𝓝[≠] (b 0), diff P a b (-z) = 0 := by
    filter_upwards [nhdsWithin_le_nhds hconst, nhdsWithin_le_nhds hgne, self_mem_nhdsWithin]
      with z h1 h2 h3
    have hz0 : z - b 0 ≠ 0 := sub_ne_zero.2 h3
    rcases div_eq_zero_iff.1 h1 with h4 | h4
    · exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hz0)
    · exact absurd h4 h2
  have hconn : IsPreconnected (range b)ᶜ :=
    (h.finite_range.countable.isConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hz1 : ∀ᶠ z in 𝓝 (-b 0), diff P a b z = 0 := by
    have h1 : ∀ᶠ z in 𝓝[≠] (-b 0), diff P a b z = 0 := by
      have : Tendsto (fun z : ℂ => -z) (𝓝[≠] (-b 0)) (𝓝[≠] (b 0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun z : ℂ => -z) (𝓝 (-b 0)) (𝓝 (- -b 0)) := continuous_neg.tendsto _
          rw [neg_neg] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz e
          exact hz (by rw [mem_singleton_iff] at e ⊢; rw [← e, neg_neg])
      filter_upwards [this.eventually hzero] with z hz
      rwa [neg_neg] at hz
    exact (analyticOnNhd_diff _ (h.neg_notMem 0)).frequently_zero_iff_eventually_zero.1 h1.frequently
  have hall := analyticOnNhd_diff.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
    (h.neg_notMem 0) hz1
  have hlast : ∀ᶠ z in 𝓝[≠] (b 0), False := by
    filter_upwards [hoff, hgQ, nhdsWithin_le_nhds hgne] with z hz h1 h2
    have : diff P a b z = 0 := hall (by
      rintro ⟨i, e⟩; exact hz (i + 1) (by rw [h.step, e]))
    rw [this, mul_zero] at h1; exact h2 h1.symm
  exact hlast.exists.elim fun _ h => h

end

/-- The product formula for the multiplier. -/
theorem deriv_orbit_eq_prod (c y : ℂ) (n : ℕ) :
    deriv (orbit c n) y = ∏ j ∈ Finset.range n, 2 * orbit c j y := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.prod_empty]; exact (hasDerivAt_id y).deriv
  | succ n ih => rw [deriv_orbit_succ, ih, Finset.prod_range_succ]; ring

/-- The simple coefficients exist as soon as the multiplier is not one. -/
theorem exists_data {P : ℕ} (hP : 0 < P) {c y : ℂ} (hy : orbit c P y = y)
    (hmin : ∀ i, 0 < i → i < P → orbit c i y ≠ y) (h0 : ∀ i < P, orbit c i y ≠ 0)
    (h1 : deriv (orbit c P) y ≠ 1) : ∃ a, Data c P a fun i => orbit c i y := by
  set b : ℕ → ℂ := fun i => orbit c i y with hb
  have hne : ∀ i, b i ≠ 0 := by
    intro i
    have : b i = b (i % P) := by
      show orbit c i y = orbit c (i % P) y
      conv_lhs => rw [← Nat.mod_add_div i P, orbit_add', orbit_mul_of_fixed hy]
    rw [this]; exact h0 _ (Nat.mod_lt _ hP)
  set s : ℂ → ℕ → ℂ := fun x n => Nat.rec x (fun i u => u / (2 * b i) - 1 / (2 * b i ^ 2)) n with hs
  have hs1 : ∀ x n, s x (n + 1) = s x n / (2 * b n) - 1 / (2 * b n ^ 2) := fun x n => rfl
  have hlin : ∀ x n, s x n = s 0 n + x / ∏ j ∈ Finset.range n, 2 * b j := by
    intro x n
    induction n with
    | zero => simp [hs]
    | succ n ih =>
      have hp : ∏ j ∈ Finset.range n, 2 * b j ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero two_ne_zero (hne j)
      rw [hs1, hs1, ih, Finset.prod_range_succ]
      have := hne n
      field_simp
      ring
  set L := ∏ j ∈ Finset.range P, 2 * b j with hL
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero two_ne_zero (hne j)
  have hL1 : L - 1 ≠ 0 := sub_ne_zero.2 (by rwa [deriv_orbit_eq_prod] at h1)
  refine ⟨s (s 0 P * L / (L - 1)), hP, fun i => rfl, hy, ?_, hne, fun i => hs1 _ i, ?_⟩
  · have key : ∀ i j, i < j → j < P → b i ≠ b j := by
      intro i j hij hj e
      apply hmin (P - j + i) (by omega) (by omega)
      have : orbit c (P - j + j) y = y := by rw [Nat.sub_add_cancel hj.le, hy]
      rw [orbit_add'] at this ⊢
      show orbit c (P - j) (b i) = y
      rw [e]; exact this
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (key i j h hj)
    · exact h
    · exact absurd e.symm (key j i h hi)
  · rw [hlin]
    show s 0 P + s 0 P * L / (L - 1) / L = s 0 P * L / (L - 1)
    field_simp
    ring

/-- The sum of the simple coefficients is the logarithmic derivative of the multiplier. -/
theorem Data.sum_eq {c : ℂ} {P : ℕ} {a b s : ℕ → ℂ} (h : Data c P a b)
    (hs : ∀ i, s (i + 1) = 2 * b i * s i + 1) (hsP : s P = s 0) :
    ∑ i ∈ Finset.range P, a i = ∑ i ∈ Finset.range P, s i / b i := by
  have h1 : ∀ i, a i * s i = s i / b i + a (i + 1) * s (i + 1) - a (i + 1) := by
    intro i
    have := h.ne i
    rw [h.coef, hs]; field_simp; ring
  have h2 := sum_shift (P := P) (g := fun i => a i * s i) (by simp only [hsP, h.aper])
  have h3 := sum_shift (P := P) h.aper
  have h4 : ∑ i ∈ Finset.range P, a i * s i = ∑ i ∈ Finset.range P, s i / b i +
      ∑ i ∈ Finset.range P, a (i + 1) * s (i + 1) - ∑ i ∈ Finset.range P, a (i + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => h1 i
  rw [h2, h3] at h4
  linear_combination h4

theorem hasDerivAt_moving_orbit {ζ : ℂ → ℂ} {c : ℂ} (hζ : DifferentiableAt ℂ ζ c) :
    ∃ s : ℕ → ℂ, (∀ i, HasDerivAt (fun w => orbit w i (ζ w)) (s i) c) ∧
      ∀ i, s (i + 1) = 2 * orbit c i (ζ c) * s i + 1 := by
  set s : ℕ → ℂ := fun n => Nat.rec (deriv ζ c) (fun i u => 2 * orbit c i (ζ c) * u + 1) n
  refine ⟨s, fun i => ?_, fun i => rfl⟩
  induction i with
  | zero => exact hζ.hasDerivAt
  | succ i ih =>
    have := (ih.pow 2).add (hasDerivAt_id c)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    exact this

/-- **Transversality.**  Follow a cycle of exact period `P` of `z ^ 2 + c` as the parameter moves.
If its multiplier has modulus at most one and is neither zero nor one, then the derivative of the
multiplier with respect to the parameter is not zero. -/
theorem multiplier_transverse {P : ℕ} (hP : 0 < P) {c : ℂ} {ζ : ℂ → ℂ}
    (hζ : DifferentiableAt ℂ ζ c) (hfix : ∀ᶠ w in 𝓝 c, orbit w P (ζ w) = ζ w)
    (hmin : ∀ i, 0 < i → i < P → orbit c i (ζ c) ≠ ζ c)
    (hl : ‖deriv (orbit c P) (ζ c)‖ ≤ 1) (h1 : deriv (orbit c P) (ζ c) ≠ 1)
    (h0 : deriv (orbit c P) (ζ c) ≠ 0) {d : ℂ}
    (hd : HasDerivAt (fun w => deriv (orbit w P) (ζ w)) d c) : d ≠ 0 := by
  have hy : orbit c P (ζ c) = ζ c := hfix.self_of_nhds
  have hne := orbit_ne_zero_of_deriv h0
  obtain ⟨a, h⟩ := exists_data hP hy hmin hne h1
  obtain ⟨s, hs, hs1⟩ := hasDerivAt_moving_orbit hζ
  have hsP : s P = s 0 := by
    have h2 : (fun w => orbit w P (ζ w)) =ᶠ[𝓝 c] fun w => orbit w 0 (ζ w) := hfix
    exact (hs P).unique ((hs 0).congr_of_eventuallyEq h2)
  have h2 : HasDerivAt (fun w => deriv (orbit w P) (ζ w))
      (∑ i ∈ Finset.range P, (∏ j ∈ (Finset.range P).erase i, 2 * orbit c j (ζ c)) • (2 * s i)) c := by
    have := HasDerivAt.fun_finsetProd (u := Finset.range P)
      (f := fun j w => 2 * orbit w j (ζ w)) (f' := fun j => 2 * s j) (x := c)
      fun i _ => (hs i).const_mul 2
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact deriv_orbit_eq_prod w (ζ w) P
  have h3 : d = deriv (orbit c P) (ζ c) * ∑ i ∈ Finset.range P, a i := by
    rw [hd.unique h2, h.sum_eq hs1 hsP, Finset.mul_sum, deriv_orbit_eq_prod]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := h.ne i
    rw [← Finset.mul_prod_erase _ _ hi, smul_eq_mul]
    field_simp
  rw [h3]
  refine mul_ne_zero h0 (h.sum_ne_zero ?_)
  rwa [deriv_orbit_eq_prod] at hl

theorem returnOrbit_eq (c z : ℂ) (n : ℕ) :
    LoopsQuadraticTransversality.returnOrbit c z n = orbit c n z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LoopsQuadraticTransversality.returnOrbit, ih]; rfl

theorem returnMultiplier_eq (c z : ℂ) (n : ℕ) :
    LoopsQuadraticTransversality.returnMultiplier c z n = deriv (orbit c n) z := by
  have h := LoopsQuadraticTransversality.returnMultiplier_hasDerivAt c z n
  simp only [returnOrbit_eq] at h
  exact h.deriv.symm

theorem critOrbit_eq (c : ℂ) (n : ℕ) :
    LoopsQuadraticTransversality.orbit c n = orbit c n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LoopsQuadraticTransversality.orbit, ih]; rfl

theorem deriv_orbit_step {c z : ℂ} {P : ℕ} (h : orbit c P z = z) (j : ℕ) :
    deriv (orbit c P) (orbit c j z) = deriv (orbit c P) z := by
  have h1 : ∀ z, orbit c P z = z → deriv (orbit c P) (orbit c 1 z) = deriv (orbit c P) z := by
    intro z h
    cases P with
    | zero => rw [show orbit c 0 = id from rfl, deriv_id, deriv_id]
    | succ n =>
      rw [deriv_orbit_eq_prod, deriv_orbit_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [← orbit_add']
      · rw [← orbit_add', h]; rfl
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [add_comm, orbit_add', h1 _ ?_, ih]
    rw [← orbit_add', add_comm, orbit_add', h]

/-- **Transversality on the closed disc.**  Follow a cycle of exact period `P` of `z ^ 2 + c` as the
parameter moves.  If its multiplier has modulus at most one and is not equal to one, then the
derivative of the multiplier with respect to the parameter is not zero. -/
theorem multiplier_transverse_closed {P : ℕ} (hP : 0 < P) {c : ℂ} {ζ : ℂ → ℂ}
    (hζ : AnalyticAt ℂ ζ c) (hfix : ∀ᶠ w in 𝓝 c, orbit w P (ζ w) = ζ w)
    (hmin : ∀ i, 0 < i → i < P → orbit c i (ζ c) ≠ ζ c)
    (hl : ‖deriv (orbit c P) (ζ c)‖ ≤ 1) (h1 : deriv (orbit c P) (ζ c) ≠ 1) {d : ℂ}
    (hd : HasDerivAt (fun w => deriv (orbit w P) (ζ w)) d c) : d ≠ 0 := by
  by_cases h0 : deriv (orbit c P) (ζ c) = 0
  swap
  · exact multiplier_transverse hP hζ.differentiableAt hfix hmin hl h1 h0 hd
  have hy : orbit c P (ζ c) = ζ c := hfix.self_of_nhds
  rw [deriv_orbit_eq_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨j, hj, h2⟩ := h0
  have hj0 : orbit c j (ζ c) = 0 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hjP := Finset.mem_range.1 hj
  set ζ' : ℂ → ℂ := fun w => orbit w j (ζ w) with hζ'
  have han : AnalyticAt ℂ ζ' c := by
    have : ∀ j, AnalyticAt ℂ (fun w => orbit w j (ζ w)) c := by
      intro j
      induction j with
      | zero => exact hζ
      | succ j ih => exact (ih.pow 2).add analyticAt_id
    exact this j
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := ⟨P - 1, by omega⟩
  have hret : (fun w => LoopsQuadraticTransversality.returnOrbit w (ζ' w) (n + 1)) =ᶠ[𝓝 c] ζ' := by
    filter_upwards [hfix] with w hw
    rw [returnOrbit_eq]
    show orbit w (n + 1) (orbit w j (ζ w)) = orbit w j (ζ w)
    rw [← orbit_add', add_comm, orbit_add', hw]
  have k1 := LoopsQuadraticCenterMultiplier.moving_center_hasDerivAt c n ζ' han hj0 hret
  have k2 := LoopsQuadraticCenterMultiplier.moving_center_multiplier_hasDerivAt c n ζ' _ k1 hj0
  have hc0 : orbit c (n + 1) 0 = 0 := by
    have := hret.self_of_nhds
    simp only [returnOrbit_eq] at this
    rwa [show ζ' c = 0 from hj0] at this
  have k3 := LoopsQuadraticCenterMultiplier.center_multiplier_derivative_ne_zero c n
    (by rw [critOrbit_eq, hc0]) (by
      intro k hk hkn e
      rw [critOrbit_eq] at e
      apply hmin k hk hkn
      have e1 : orbit c (n + 1 - j) 0 = ζ c := by
        rw [← hj0, ← orbit_add', Nat.sub_add_cancel hjP.le, hy]
      rw [← e1, ← orbit_add', add_comm, orbit_add', e])
  have k4 : (fun w => deriv (orbit w (n + 1)) (ζ w)) =ᶠ[𝓝 c]
      fun w => LoopsQuadraticTransversality.returnMultiplier w (ζ' w) (n + 1) := by
    filter_upwards [hfix] with w hw
    rw [returnMultiplier_eq]
    exact (deriv_orbit_step hw j).symm
  rw [hd.unique (k2.congr_of_eventuallyEq k4)]
  exact k3

end Transversality
