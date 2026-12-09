import PrimeEndImpressionDecomposition

/-!
# Two-sided endpoint impressions in local external coordinates

Coordinates are centered real angular lifts, with positive exterior
height. The radial line is included in both sides. Local transport
is supplied by the affine angular-height identity, not by an assumed
boundary extension. The quadratic specializations use the actual orbit.
-/

namespace DecorationTwoSidedImpressions

open Set Metric PrimeEndSectorFilters PrimeEndImpressionDecomposition

def sideWedge (b : Bool) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < r ∧ 0 < p.2 ∧ p.2 < r ∧
    (if b then 0 ≤ p.1 else p.1 ≤ 0)}

def dilation (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (s * p.1, s * p.2)

def sideImpression {Y : Type*} [TopologicalSpace Y]
    (ψ : ℝ × ℝ → Y) (b : Bool) : Set Y :=
  {z | ∀ r > 0, z ∈ closure (ψ '' sideWedge b r)}

theorem sideWedge_mono (b : Bool) {r t : ℝ} (h : r ≤ t) :
    sideWedge b r ⊆ sideWedge b t := by
  intro p hp
  exact ⟨hp.1.trans_le h, hp.2.1, hp.2.2.1.trans_le h, hp.2.2.2⟩

/-- The two closed angular sides (both punctured at height zero)
cover exactly the ordinary centered wedge, including its radial line. -/
theorem sideWedges_union (r : ℝ) :
    sideWedge false r ∪ sideWedge true r = wedge (0 : ℝ) r := by
  ext p
  change ((|p.1| < r ∧ 0 < p.2 ∧ p.2 < r ∧ p.1 ≤ 0) ∨
    (|p.1| < r ∧ 0 < p.2 ∧ p.2 < r ∧ 0 ≤ p.1)) ↔
      (p.1 ∈ ball (0 : ℝ) r ∧ 0 < p.2 ∧ p.2 < r)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  constructor
  · rintro (⟨ha, hh, hu, _⟩ | ⟨ha, hh, hu, _⟩) <;> exact ⟨ha, hh, hu⟩
  · rintro ⟨ha, hh, hu⟩
    by_cases h : 0 ≤ p.1
    · exact Or.inr ⟨ha, hh, hu, h⟩
    · exact Or.inl ⟨ha, hh, hu, le_of_lt (lt_of_not_ge h)⟩

/-- Positive affine rescaling is onto the corresponding same-sign
wedge. Thus the reverse inclusion does not assume a boundary lift. -/
theorem dilation_image_sideWedge (b : Bool) (s r : ℝ) (hs : 0 < s) :
    dilation s '' sideWedge b r = sideWedge b (s * r) := by
  apply Subset.antisymm
  · rintro q ⟨p, hp, rfl⟩
    rcases hp with ⟨ha, hh, hu, hsign⟩
    change |s * p.1| < s * r ∧ 0 < s * p.2 ∧ s * p.2 < s * r ∧
      (if b then 0 ≤ s * p.1 else s * p.1 ≤ 0)
    refine ⟨?_, mul_pos hs hh, mul_lt_mul_of_pos_left hu hs, ?_⟩
    · rw [abs_mul, abs_of_pos hs]
      exact mul_lt_mul_of_pos_left ha hs
    · cases b
      · exact mul_nonpos_of_nonneg_of_nonpos hs.le hsign
      · exact mul_nonneg hs.le hsign
  · intro q hq
    rcases hq with ⟨ha, hh, hu, hsign⟩
    refine ⟨(q.1 / s, q.2 / s), ?_, ?_⟩
    · change |q.1 / s| < r ∧ 0 < q.2 / s ∧ q.2 / s < r ∧
        (if b then 0 ≤ q.1 / s else q.1 / s ≤ 0)
      refine ⟨?_, div_pos hh hs, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hs]
        exact (div_lt_iff₀ hs).2 (by simpa [mul_comm] using ha)
      · exact (div_lt_iff₀ hs).2 (by simpa [mul_comm] using hu)
      · cases b
        · exact div_nonpos_of_nonpos_of_nonneg hsign hs.le
        · exact div_nonneg hsign hs.le
    · apply Prod.ext <;> dsimp [dilation] <;> field_simp [ne_of_gt hs] <;> ring

/-- Finite union commutes with these decreasing closure intersections.
No continuity of the chart, and no radial landing, is needed here. -/
theorem full_impression_eq_two_sides {Y : Type*} [MetricSpace Y]
    (ψ : ℝ × ℝ → Y) :
    fullImpression ψ (0 : ℝ) = sideImpression ψ false ∪ sideImpression ψ true := by
  apply Subset.antisymm
  · intro z hz
    by_cases hL : z ∈ sideImpression ψ false
    · exact Or.inl hL
    · apply Or.inr
      intro r hr
      by_contra hR
      have hL' : ¬ ∀ t > 0, z ∈ closure (ψ '' sideWedge false t) := hL
      push_neg at hL'
      obtain ⟨t, ht, hLt⟩ := hL'
      have h := hz (min r t) (lt_min hr ht)
      rw [← sideWedges_union, image_union, closure_union] at h
      rcases h with h | h
      · exact hLt (closure_mono (image_mono (sideWedge_mono false
          (min_le_right r t))) h)
      · exact hR (closure_mono (image_mono (sideWedge_mono true
          (min_le_left r t))) h)
  · intro z hz r hr
    change z ∈ closure (ψ '' wedge (0 : ℝ) r)
    rw [← sideWedges_union, image_union, closure_union]
    rcases hz with h | h
    · exact Or.inl (h r hr)
    · exact Or.inr (h r hr)

/-- Restriction to any positive cofinal radius family does not change
a side impression. In particular it is legitimate to use only a
single local angular chart and its exact rescaled radii. -/
theorem side_impression_eq_iInter {Y ι : Type*} [TopologicalSpace Y]
    (ψ : ℝ × ℝ → Y) (b : Bool) (r : ι → ℝ)
    (hp : ∀ i, 0 < r i) (hsmall : ∀ ε > 0, ∃ i, r i ≤ ε) :
    sideImpression ψ b = ⋂ i, closure (ψ '' sideWedge b (r i)) := by
  ext z
  constructor
  · intro hz
    exact mem_iInter.mpr (fun i => hz (r i) (hp i))
  · intro hz ε he
    obtain ⟨i, hi⟩ := hsmall ε he
    exact closure_mono (image_mono (sideWedge_mono b hi)) (mem_iInter.mp hz i)

/-- Derive exact physical impression covariance from a local
angular-height law. Compactness is needed only for the initial
source-side closure; the physical map is continuous. No global
inverse and no continuity at height zero is assumed. -/
theorem side_impression_covariance {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Continuous f) (ψ : ℝ × ℝ → X) (χ : ℝ × ℝ → Y)
    (b : Bool) (s R : ℝ) (hs : 0 < s) (hR : 0 < R)
    (hc : IsCompact (closure (ψ '' sideWedge b R)))
    (hcomm : ∀ p ∈ sideWedge b R, f (ψ p) = χ (dilation s p)) :
    f '' sideImpression ψ b = sideImpression χ b := by
  let I := {r : ℝ // 0 < r ∧ r ≤ R}
  letI : Nonempty I := ⟨⟨R, hR, le_rfl⟩⟩
  let K : I → Set X := fun i => closure (ψ '' sideWedge b i.val)
  have hK (i : I) : IsCompact (K i) :=
    hc.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono (sideWedge_mono b i.property.2)))
  have hd : Directed (· ⊇ ·) K := by
    intro i j
    let k : I := ⟨min i.val j.val, lt_min i.property.1 j.property.1,
      (min_le_left _ _).trans i.property.2⟩
    exact ⟨k, closure_mono (image_mono (sideWedge_mono b (min_le_left _ _))),
      closure_mono (image_mono (sideWedge_mono b (min_le_right _ _)))⟩
  have hsource : sideImpression ψ b = ⋂ i, K i := by
    apply side_impression_eq_iInter ψ b (fun i : I => i.val)
      (fun i => i.property.1)
    intro ε he
    exact ⟨⟨min ε R, lt_min he hR, min_le_right _ _⟩, min_le_left _ _⟩
  have htarget : sideImpression χ b = ⋂ i : I,
      closure (χ '' sideWedge b (s * i.val)) := by
    apply side_impression_eq_iInter χ b (fun i : I => s * i.val)
      (fun i => mul_pos hs i.property.1)
    intro ε he
    refine ⟨⟨min (ε / s) R, lt_min (div_pos he hs) hR, min_le_right _ _⟩, ?_⟩
    change s * min (ε / s) R ≤ ε
    have h := mul_le_mul_of_nonneg_left (min_le_left (ε / s) R) hs.le
    have heq : s * (ε / s) = ε := by field_simp [ne_of_gt hs]
    rw [heq] at h
    exact h
  have himage (i : I) :
      f '' (ψ '' sideWedge b i.val) = χ '' sideWedge b (s * i.val) := by
    apply Subset.antisymm
    · rintro y ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨dilation s p, ?_, (hcomm p (sideWedge_mono b i.property.2 hp)).symm⟩
      rw [← dilation_image_sideWedge b s i.val hs]
      exact ⟨p, hp, rfl⟩
    · rintro y ⟨q, hq, rfl⟩
      rw [← dilation_image_sideWedge b s i.val hs] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨ψ p, ⟨p, hp, rfl⟩, hcomm p (sideWedge_mono b i.property.2 hp)⟩
  have hcl (i : I) : f '' K i = closure (χ '' sideWedge b (s * i.val)) := by
    change f '' closure (ψ '' sideWedge b i.val) = _
    rw [image_closure_eq_compact f hf _ (hK i), himage i]
  calc
    f '' sideImpression ψ b = f '' (⋂ i, K i) := by rw [hsource]
    _ = ⋂ i, f '' K i := LoopsLeastCarrier.directed_image_intersection f hf K hK hd
    _ = ⋂ i : I, closure (χ '' sideWedge b (s * i.val)) := by simp only [hcl]
    _ = sideImpression χ b := htarget.symm

/-- Opposite singleton sides may originate at DIFFERENT rays and use
different iterate counts. This is the precise endpoint-portrait
propagation step for the actual quadratic iterates and scale 2^n. -/
theorem quadratic_full_impression_of_two_seed_sides
    (c z : ℂ) (χ : ℝ × ℝ → ℂ) (ψ : Bool → ℝ × ℝ → ℂ)
    (n : Bool → ℕ) (R : Bool → ℝ) (v : Bool → ℂ)
    (hR : ∀ b, 0 < R b)
    (hc : ∀ b, IsCompact (closure (ψ b '' sideWedge b (R b))))
    (hcomm : ∀ b p, p ∈ sideWedge b (R b) →
      QuadraticEscape.orbit c (n b) (ψ b p) =
        χ (dilation ((2 : ℝ) ^ n b) p))
    (hseed : ∀ b, sideImpression (ψ b) b = {v b})
    (hpoint : ∀ b, QuadraticEscape.orbit c (n b) (v b) = z) :
    fullImpression χ (0 : ℝ) = {z} := by
  have hside (b : Bool) : sideImpression χ b = {z} := by
    have he := side_impression_covariance (QuadraticEscape.orbit c (n b))
      (LoopsSaturatedTelescope.quadratic_orbit_continuous c (n b))
      (ψ b) χ b ((2 : ℝ) ^ n b) (R b) (by positivity) (hR b) (hc b) (hcomm b)
    rw [hseed b, image_singleton, hpoint b] at he
    exact he.symm
  rw [full_impression_eq_two_sides, hside false, hside true, union_self]

/-- A full singleton target impression pulls back to a singleton at a
specified common radial landing point, provided each source side is
preconnected and the local affine coordinate laws hold. The two signs
are not silently identified by an interior inverse branch. -/
theorem quadratic_full_impression_pullback
    (c z : ℂ) (n : ℕ) (ψ χ : ℝ × ℝ → ℂ) (R : ℝ) (hR : 0 < R)
    (hc : ∀ b, IsCompact (closure (ψ '' sideWedge b R)))
    (hcomm : ∀ b p, p ∈ sideWedge b R →
      QuadraticEscape.orbit c n (ψ p) = χ (dilation ((2 : ℝ) ^ n) p))
    (hpre : ∀ b, IsPreconnected (sideImpression ψ b))
    (hz : ∀ b, z ∈ sideImpression ψ b)
    (htarget : fullImpression χ (0 : ℝ) = {QuadraticEscape.orbit c n z}) :
    fullImpression ψ (0 : ℝ) = {z} := by
  have hside (b : Bool) : sideImpression ψ b = {z} := by
    have hcov := side_impression_covariance (QuadraticEscape.orbit c n)
      (LoopsSaturatedTelescope.quadratic_orbit_continuous c n)
      ψ χ b ((2 : ℝ) ^ n) R (by positivity) hR (hc b) (hcomm b)
    have hconst : ∀ w ∈ sideImpression ψ b,
        QuadraticEscape.orbit c n w = QuadraticEscape.orbit c n z := by
      intro w hw
      have hm : QuadraticEscape.orbit c n w ∈ sideImpression χ b := by
        rw [← hcov]
        exact ⟨w, hw, rfl⟩
      have hm' : QuadraticEscape.orbit c n w ∈ fullImpression χ (0 : ℝ) := by
        rw [full_impression_eq_two_sides]
        cases b
        · exact Or.inl hm
        · exact Or.inr hm
      rw [htarget] at hm'
      exact mem_singleton_iff.mp hm'
    apply Subset.antisymm
    · intro w hw
      exact mem_singleton_iff.mpr (quadratic_iterate_connected_fiber c n
        (sideImpression ψ b) (hpre b) _ hconst hw (hz b))
    · intro w hw
      rw [mem_singleton_iff.mp hw]
      exact hz b
  rw [full_impression_eq_two_sides, hside false, hside true, union_self]

end DecorationTwoSidedImpressions
