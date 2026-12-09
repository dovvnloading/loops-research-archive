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
    have heq : s * (ε / s) = ε := by field_simp [ne_of_gt hs] <;> ring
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


/-!
## Positive-height geometry and native angle doubling

A continuous exterior parametrization supplies connected wedge
impressions. A singleton image under a quadratic iterate therefore
forces a singleton source impression without any prior landing
hypothesis. Integer-periodic real lifts implement the circle law.
-/

theorem sideWedge_subset_wedge (b : Bool) (r : ℝ) :
    sideWedge b r ⊆ wedge (0 : ℝ) r := by
  rw [← sideWedges_union]
  cases b
  · exact fun _ hp => Or.inl hp
  · exact fun _ hp => Or.inr hp

theorem sideWedge_nonempty (b : Bool) (r : ℝ) (hr : 0 < r) :
    (sideWedge b r).Nonempty := by
  refine ⟨(0, r / 2), ?_⟩
  change |(0 : ℝ)| < r ∧ 0 < r / 2 ∧ r / 2 < r ∧
    (if b then (0 : ℝ) ≤ 0 else (0 : ℝ) ≤ 0)
  refine ⟨by simpa using hr, by linarith, by linarith, ?_⟩
  cases b <;> exact le_rfl

theorem sideWedge_preconnected (b : Bool) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (sideWedge b r) := by
  cases b
  · have he : sideWedge false r = Ioc (-r) (0 : ℝ) ×ˢ Ioo (0 : ℝ) r := by
      ext p
      change (|p.1| < r ∧ 0 < p.2 ∧ p.2 < r ∧ p.1 ≤ 0) ↔
        ((-r < p.1 ∧ p.1 ≤ 0) ∧ (0 < p.2 ∧ p.2 < r))
      rw [abs_lt]
      constructor
      · rintro ⟨⟨hl, _⟩, hh, hu, hs⟩
        exact ⟨⟨hl, hs⟩, hh, hu⟩
      · rintro ⟨⟨hl, hs⟩, hh, hu⟩
        exact ⟨⟨hl, hs.trans_lt hr⟩, hh, hu, hs⟩
    rw [he]
    exact isPreconnected_Ioc.prod isPreconnected_Ioo
  · have he : sideWedge true r = Ico (0 : ℝ) r ×ˢ Ioo (0 : ℝ) r := by
      ext p
      change (|p.1| < r ∧ 0 < p.2 ∧ p.2 < r ∧ 0 ≤ p.1) ↔
        ((0 ≤ p.1 ∧ p.1 < r) ∧ (0 < p.2 ∧ p.2 < r))
      rw [abs_lt]
      constructor
      · rintro ⟨⟨_, hu'⟩, hh, hu, hs⟩
        exact ⟨⟨hs, hu'⟩, hh, hu⟩
      · rintro ⟨⟨hs, hu'⟩, hh, hu⟩
        exact ⟨⟨(neg_lt_zero.mpr hr).trans_le hs, hu'⟩, hh, hu, hs⟩
    rw [he]
    exact isPreconnected_Ico.prod isPreconnected_Ioo

theorem centered_wedge_preconnected (r : ℝ) :
    IsPreconnected (wedge (0 : ℝ) r) := by
  have he : wedge (0 : ℝ) r = Ioo (-r) r ×ˢ Ioo (0 : ℝ) r := by
    ext p
    change (p.1 ∈ ball (0 : ℝ) r ∧ 0 < p.2 ∧ p.2 < r) ↔
      ((-r < p.1 ∧ p.1 < r) ∧ (0 < p.2 ∧ p.2 < r))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  rw [he]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

/-- Compactness and continuity on positive-radius traces, not at the
ideal endpoint, give a nonempty connected limiting impression. -/
theorem compact_radius_cluster {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (ψ : X → Y) (W : ℝ → Set X) (R : ℝ) (hR : 0 < R)
    (hm : Monotone W) (hne : ∀ r > 0, (W r).Nonempty)
    (hpre : ∀ r > 0, IsPreconnected (W r))
    (hcont : ∀ r > 0, ContinuousOn ψ (W r))
    (hc : IsCompact (closure (ψ '' W R))) :
    ({z | ∀ r > 0, z ∈ closure (ψ '' W r)} : Set Y).Nonempty ∧
      IsPreconnected ({z | ∀ r > 0, z ∈ closure (ψ '' W r)} : Set Y) := by
  let I := {r : ℝ // 0 < r ∧ r ≤ R}
  letI : Nonempty I := ⟨⟨R, hR, le_rfl⟩⟩
  let K : I → Set Y := fun i => closure (ψ '' W i.val)
  have hsub (i : I) : K i ⊆ closure (ψ '' W R) :=
    closure_mono (image_mono (hm i.property.2))
  have hK (i : I) : IsCompact (K i) :=
    hc.of_isClosed_subset isClosed_closure (hsub i)
  have hneK (i : I) : (K i).Nonempty := by
    obtain ⟨p, hp⟩ := hne i.val i.property.1
    exact ⟨ψ p, subset_closure ⟨p, hp, rfl⟩⟩
  have hpK (i : I) : IsPreconnected (K i) :=
    ((hpre i.val i.property.1).image ψ (hcont i.val i.property.1)).closure
  have hd : Directed (· ⊇ ·) K := by
    intro i j
    let k : I := ⟨min i.val j.val, lt_min i.property.1 j.property.1,
      (min_le_left _ _).trans i.property.2⟩
    exact ⟨k, closure_mono (image_mono (hm (min_le_left _ _))),
      closure_mono (image_mono (hm (min_le_right _ _)))⟩
  have he : ({z | ∀ r > 0, z ∈ closure (ψ '' W r)} : Set Y) = ⋂ i, K i := by
    ext z
    constructor
    · intro hz
      exact mem_iInter.mpr (fun i => hz i.val i.property.1)
    · intro hz r hr
      let i : I := ⟨min r R, lt_min hr hR, min_le_right _ _⟩
      exact closure_mono (image_mono (hm (min_le_left r R))) (mem_iInter.mp hz i)
  rw [he]
  exact ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      K hd hneK hK (fun i => (hK i).isClosed),
    LoopsLeastCarrier.directed_carrier_preconnected _ hc K hK hpK hsub hd⟩

theorem side_impression_continuum {Y : Type*} [MetricSpace Y]
    (ψ : ℝ × ℝ → Y) (b : Bool) (R : ℝ) (hR : 0 < R)
    (hcont : ContinuousOn ψ {p | 0 < p.2})
    (hc : IsCompact (closure (ψ '' sideWedge b R))) :
    (sideImpression ψ b).Nonempty ∧ IsPreconnected (sideImpression ψ b) := by
  exact compact_radius_cluster ψ (sideWedge b) R hR
    (fun _ _ h => sideWedge_mono b h) (sideWedge_nonempty b)
    (sideWedge_preconnected b)
    (fun _ _ => hcont.mono (fun _ hp => hp.2.1)) hc

theorem full_impression_continuum {Y : Type*} [MetricSpace Y]
    (ψ : ℝ × ℝ → Y) (R : ℝ) (hR : 0 < R)
    (hcont : ContinuousOn ψ {p | 0 < p.2})
    (hc : IsCompact (closure (ψ '' wedge (0 : ℝ) R))) :
    (fullImpression ψ (0 : ℝ)).Nonempty ∧ IsPreconnected (fullImpression ψ (0 : ℝ)) := by
  apply compact_radius_cluster ψ (wedge (0 : ℝ)) R hR _ _ _ _ hc
  · intro a b hab p hp
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hp.1).trans_le hab),
      hp.2.1, hp.2.2.trans_le hab⟩
  · intro r hr
    exact (sideWedge_nonempty false r hr).mono (sideWedge_subset_wedge false r)
  · intro r _
    exact centered_wedge_preconnected r
  · intro _ _
    exact hcont.mono (fun _ hp => hp.2.1)

/-- The full impression of a continuous exterior chart is forced to
be a singleton by any singleton target impression under an actual
quadratic iterate. Prior radial landing is NOT required. -/
theorem quadratic_full_pullback_without_landing
    (c w : ℂ) (n : ℕ) (ψ χ : ℝ × ℝ → ℂ) (R : ℝ) (hR : 0 < R)
    (hcont : ContinuousOn ψ {p | 0 < p.2})
    (hc : IsCompact (closure (ψ '' wedge (0 : ℝ) R)))
    (hcomm : ∀ p ∈ wedge (0 : ℝ) R,
      QuadraticEscape.orbit c n (ψ p) = χ (dilation ((2 : ℝ) ^ n) p))
    (htarget : fullImpression χ (0 : ℝ) = {w}) :
    ∃ z, QuadraticEscape.orbit c n z = w ∧ fullImpression ψ (0 : ℝ) = {z} := by
  have hside (b : Bool) :
      QuadraticEscape.orbit c n '' sideImpression ψ b = sideImpression χ b := by
    apply side_impression_covariance (QuadraticEscape.orbit c n)
      (LoopsSaturatedTelescope.quadratic_orbit_continuous c n)
      ψ χ b ((2 : ℝ) ^ n) R (by positivity) hR
    · exact hc.of_isClosed_subset isClosed_closure
        (closure_mono (image_mono (sideWedge_subset_wedge b R)))
    · intro p hp
      exact hcomm p (sideWedge_subset_wedge b R hp)
  have hcov : QuadraticEscape.orbit c n '' fullImpression ψ (0 : ℝ) =
      fullImpression χ (0 : ℝ) := by
    rw [full_impression_eq_two_sides ψ, full_impression_eq_two_sides χ,
      image_union, hside false, hside true]
  obtain ⟨hne, hpre⟩ := full_impression_continuum ψ R hR hcont hc
  obtain ⟨z, hz⟩ := hne
  have hconst : ∀ u ∈ fullImpression ψ (0 : ℝ), QuadraticEscape.orbit c n u = w := by
    intro u hu
    have hm : QuadraticEscape.orbit c n u ∈
        QuadraticEscape.orbit c n '' fullImpression ψ (0 : ℝ) := ⟨u, hu, rfl⟩
    rw [hcov, htarget] at hm
    exact mem_singleton_iff.mp hm
  refine ⟨z, hconst z hz, ?_⟩
  apply Subset.antisymm
  · intro u hu
    exact mem_singleton_iff.mpr (quadratic_iterate_connected_fiber c n
      (fullImpression ψ (0 : ℝ)) hpre w hconst hu hz)
  · intro u hu
    rw [mem_singleton_iff.mp hu]
    exact hz

/-- A nested family of closed physical cylinders with singleton
intersection supplies a singleton side whenever sufficiently small
wedges of that side enter each cylinder. -/
theorem side_seed_from_cylinders {Y : Type*} [MetricSpace Y]
    (ψ : ℝ × ℝ → Y) (b : Bool) (R : ℝ) (hR : 0 < R)
    (hcont : ContinuousOn ψ {p | 0 < p.2})
    (hc : IsCompact (closure (ψ '' sideWedge b R)))
    (Q : ℕ → Set Y) (z : Y) (hQ : ∀ n, IsClosed (Q n))
    (hsing : (⋂ n, Q n) = {z})
    (henter : ∀ n, ∃ r > 0, ψ '' sideWedge b r ⊆ Q n) :
    sideImpression ψ b = {z} := by
  have hsub : sideImpression ψ b ⊆ {z} := by
    intro u hu
    rw [← hsing]
    apply mem_iInter.mpr
    intro n
    obtain ⟨r, hr, h⟩ := henter n
    exact closure_minimal h (hQ n) (hu r hr)
  obtain ⟨u, hu⟩ := (side_impression_continuum ψ b R hR hcont hc).1
  have he : u = z := mem_singleton_iff.mp (hsub hu)
  apply Subset.antisymm hsub
  intro v hv
  rw [mem_singleton_iff.mp hv, ← he]
  exact hu

/-- Centered angular availability includes the radial line. -/
def permittedSide (A : Set ℝ) (b : Bool) : Prop :=
  ∃ r > 0, ∀ t : ℝ, |t| < r →
    (if b then 0 ≤ t else t ≤ 0) → t ∈ A

theorem permittedSide_mono {A B : Set ℝ} (h : A ⊆ B) (b : Bool) :
    permittedSide A b → permittedSide B b := by
  rintro ⟨r, hr, hs⟩
  exact ⟨r, hr, fun t ht hb => h (hs t ht hb)⟩

/-- A nondegenerate closed interval containing the center permits at
least one positive-length angular side, including endpoint cases. -/
theorem interval_permits_side (A : Set ℝ) (l u : ℝ)
    (hl : l ≤ 0) (hu : 0 ≤ u) (hne : l < u) (hA : Icc l u ⊆ A) :
    ∃ b, permittedSide A b := by
  by_cases h : l < 0
  · refine ⟨false, -l, neg_pos.mpr h, ?_⟩
    intro t ht hs
    have ht' := abs_lt.mp ht
    apply hA
    change l ≤ t ∧ t ≤ u
    change t ≤ 0 at hs
    exact ⟨by linarith [ht'.1], hs.trans hu⟩
  · have hp : 0 < u := by linarith
    refine ⟨true, u, hp, ?_⟩
    intro t ht hs
    change 0 ≤ t at hs
    apply hA
    exact ⟨hl.trans hs, (abs_lt.mp ht).2.le⟩

/-- Two signs suffice to extract one side that is permitted at every
depth. No finite-horizon stopping rule is asserted. -/
theorem persistent_permitted_side (A : ℕ → Set ℝ) (ha : Antitone A)
    (hne : ∀ n, ∃ b, permittedSide (A n) b) :
    ∃ b, ∀ n, permittedSide (A n) b := by
  classical
  by_cases h : ∀ n, permittedSide (A n) false
  · exact ⟨false, h⟩
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    refine ⟨true, ?_⟩
    intro n
    obtain ⟨b, hb⟩ := hne (max j n)
    cases b
    · exact False.elim (hj (permittedSide_mono (ha (le_max_left j n)) false hb))
    · exact permittedSide_mono (ha (le_max_right j n)) true hb

/-- In the singleton-cylinder class the positive-height trace law,
nondegenerate nested intervals and chart continuity supply at least
one full side seed. The missing sign must still be recovered by
native ray dynamics, not by collapsing distinct angles. -/
theorem singleton_side_from_nested_sectors {Y : Type*} [MetricSpace Y]
    (ψ : ℝ × ℝ → Y) (A : ℕ → Set ℝ) (H : ℕ → ℝ)
    (Q : ℕ → Set Y) (z : Y) (R : ℝ) (hR : 0 < R)
    (ha : Antitone A) (hH : ∀ n, 0 < H n)
    (hinterval : ∀ n, ∃ l u : ℝ, l ≤ 0 ∧ 0 ≤ u ∧ l < u ∧ Icc l u ⊆ A n)
    (htrace : ∀ n (p : ℝ × ℝ), p.1 ∈ A n → 0 < p.2 → p.2 ≤ H n → ψ p ∈ Q n)
    (hQ : ∀ n, IsClosed (Q n)) (hsing : (⋂ n, Q n) = {z})
    (hcont : ContinuousOn ψ {p | 0 < p.2})
    (hc : IsCompact (closure (ψ '' wedge (0 : ℝ) R))) :
    ∃ b, sideImpression ψ b = {z} := by
  obtain ⟨b, hb⟩ := persistent_permitted_side A ha (fun n => by
    obtain ⟨l, u, hl, hu, hne, hsub⟩ := hinterval n
    exact interval_permits_side (A n) l u hl hu hne hsub)
  refine ⟨b, side_seed_from_cylinders ψ b R hR hcont
    (hc.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono (sideWedge_subset_wedge b R)))) Q z hQ hsing ?_⟩
  intro n
  obtain ⟨r, hr, hs⟩ := hb n
  refine ⟨min r (H n), lt_min hr (hH n), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact htrace n p (hs p.1 (hp.1.trans_le (min_le_left _ _)) hp.2.2.2)
    hp.2.1 (hp.2.2.1.le.trans (min_le_right _ _))

/-- A globally integer-periodic real angular lift is just a coordinate
description on positive height; it does not extend to the Julia set. -/
def centeredChart (ψ : ℝ × ℝ → ℂ) (θ : ℝ) : ℝ × ℝ → ℂ :=
  fun p => ψ (θ + p.1, p.2)

theorem quadratic_real_angle_iterate (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (hstep : ∀ t h : ℝ, 0 < h → (ψ (t,h))^2 + c = ψ (2*t,2*h))
    (n : ℕ) (t h : ℝ) (hh : 0 < h) :
    QuadraticEscape.orbit c n (ψ (t,h)) =
      ψ (((2 : ℝ)^n)*t, ((2 : ℝ)^n)*h) := by
  induction n with
  | zero => simp [QuadraticEscape.orbit]
  | succ n ih =>
    change (QuadraticEscape.orbit c n (ψ (t,h)))^2+c = _
    rw [ih, hstep (((2 : ℝ)^n)*t) (((2 : ℝ)^n)*h) (mul_pos (by positivity) hh)]
    have ht : 2 * (((2 : ℝ)^n)*t) = ((2 : ℝ)^(n+1))*t := by
      rw [pow_succ]
      ring
    have he : 2 * (((2 : ℝ)^n)*h) = ((2 : ℝ)^(n+1))*h := by
      rw [pow_succ]
      ring
    rw [ht, he]

/-- The actual circle congruence, with its integer lift retained,
supplies the centered affine law at any positive height. -/
theorem quadratic_centered_angle_law (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (hstep : ∀ t h : ℝ, 0 < h → (ψ (t,h))^2+c = ψ (2*t,2*h))
    (hper : ∀ (t h : ℝ) (k : ℤ), 0 < h → ψ (t+(k:ℝ),h) = ψ (t,h))
    (n : ℕ) (θ η : ℝ) (k : ℤ) (ha : ((2:ℝ)^n)*θ = η+(k:ℝ))
    (p : ℝ × ℝ) (hp : 0 < p.2) :
    QuadraticEscape.orbit c n (centeredChart ψ θ p) =
      centeredChart ψ η (dilation ((2:ℝ)^n) p) := by
  change QuadraticEscape.orbit c n (ψ (θ+p.1,p.2)) =
    ψ (η+((2:ℝ)^n)*p.1, ((2:ℝ)^n)*p.2)
  rw [quadratic_real_angle_iterate c ψ hstep n _ _ hp]
  have he : ((2:ℝ)^n)*(θ+p.1) = η+((2:ℝ)^n)*p.1+(k:ℝ) := by
    calc
      _ = ((2:ℝ)^n)*θ + ((2:ℝ)^n)*p.1 := by ring
      _ = _ := by rw [ha]; ring
  rw [he]
  exact hper _ _ k (mul_pos (by positivity) hp)

/-- Actual preperiodic angles inherit full singleton impressions
without assuming that their external rays already land. -/
theorem quadratic_preperiodic_angle_impression
    (c w : ℂ) (ψ : ℝ × ℝ → ℂ) (θ η R : ℝ) (n : ℕ) (k : ℤ)
    (hR : 0 < R)
    (hstep : ∀ t h : ℝ, 0 < h → (ψ (t,h))^2+c = ψ (2*t,2*h))
    (hper : ∀ (t h : ℝ) (j : ℤ), 0 < h → ψ (t+(j:ℝ),h) = ψ (t,h))
    (ha : ((2:ℝ)^n)*θ = η+(k:ℝ))
    (hcont : ContinuousOn (centeredChart ψ θ) {p | 0 < p.2})
    (hc : IsCompact (closure (centeredChart ψ θ '' wedge (0 : ℝ) R)))
    (htarget : fullImpression (centeredChart ψ η) (0 : ℝ) = {w}) :
    ∃ z, QuadraticEscape.orbit c n z = w ∧
      fullImpression (centeredChart ψ θ) (0 : ℝ) = {z} := by
  apply quadratic_full_pullback_without_landing c w n
    (centeredChart ψ θ) (centeredChart ψ η) R hR hcont hc _ htarget
  intro p hp
  exact quadratic_centered_angle_law c ψ hstep hper n θ η k ha p hp.2.1



/-- The two opposite signs at the fixed-point portrait may have
different seed rays and clocks. The integer congruences are the exact
reachability certificates; no abstract finite vertex is substituted
for the actual exterior angle. -/
theorem quadratic_portrait_two_seed_sides
    (c α : ℂ) (ψ : ℝ × ℝ → ℂ) (seed : Bool → ℝ) (θ : ℝ)
    (R : Bool → ℝ) (hR : ∀ b, 0 < R b)
    (hfix : α^2+c = α)
    (hstep : ∀ t h : ℝ, 0 < h → (ψ (t,h))^2+c = ψ (2*t,2*h))
    (hper : ∀ (t h : ℝ) (k : ℤ), 0 < h → ψ (t+(k:ℝ),h) = ψ (t,h))
    (hc : ∀ b, IsCompact (closure (centeredChart ψ (seed b) '' sideWedge b (R b))))
    (hseed : ∀ b, sideImpression (centeredChart ψ (seed b)) b = {α})
    (hreach : ∀ b, ∃ n : ℕ, ∃ k : ℤ, ((2:ℝ)^n)*seed b = θ+(k:ℝ)) :
    fullImpression (centeredChart ψ θ) (0 : ℝ) = {α} := by
  classical
  choose n k hk using hreach
  have hf : ∀ m : ℕ, QuadraticEscape.orbit c m α = α := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change (QuadraticEscape.orbit c m α)^2+c = α
      rw [ih, hfix]
  refine quadratic_full_impression_of_two_seed_sides c α
    (centeredChart ψ θ) (fun b => centeredChart ψ (seed b))
    n R (fun _ => α) hR hc ?_ hseed (fun b => hf (n b))
  intro b p hp
  exact quadratic_centered_angle_law c ψ hstep hper (n b) (seed b) θ (k b)
    (hk b) p hp.2.1

/-- A singleton full impression is not just a uniqueness-of-cluster
statement: compactness forces the entire positive-height image of a
small wedge into every open neighborhood of its impression point. -/
theorem full_impression_eventually_inside {Y : Type*} [MetricSpace Y]
    (ψ : ℝ × ℝ → Y) (R : ℝ) (hR : 0 < R)
    (hc : IsCompact (closure (ψ '' wedge (0 : ℝ) R)))
    (z : Y) (hsing : fullImpression ψ (0 : ℝ) = {z})
    (V : Set Y) (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ r > 0, ψ '' wedge (0 : ℝ) r ⊆ V := by
  have hm {a b : ℝ} (h : a ≤ b) :
      wedge (0 : ℝ) a ⊆ wedge (0 : ℝ) b := by
    intro p hp
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hp.1).trans_le h),
      hp.2.1, hp.2.2.trans_le h⟩
  let I := {r : ℝ // 0 < r ∧ r ≤ R}
  letI : Nonempty I := ⟨⟨R, hR, le_rfl⟩⟩
  let J := closure (ψ '' wedge (0 : ℝ) R)
  let K : I → Set Y := fun i => closure (ψ '' wedge (0 : ℝ) i.val)
  have hsub (i : I) : K i ⊆ J :=
    closure_mono (image_mono (hm i.property.2))
  have hd : Directed (· ⊇ ·) K := by
    intro i j
    let k : I := ⟨min i.val j.val, lt_min i.property.1 j.property.1,
      (min_le_left _ _).trans i.property.2⟩
    exact ⟨k, closure_mono (image_mono (hm (min_le_left _ _))),
      closure_mono (image_mono (hm (min_le_right _ _)))⟩
  have hlim : (⋂ i, K i) = {z} := by
    rw [← hsing]
    ext u
    constructor
    · intro hu r hr
      let i : I := ⟨min r R, lt_min hr hR, min_le_right _ _⟩
      exact closure_mono (image_mono (hm (min_le_left r R))) (mem_iInter.mp hu i)
    · intro hu
      exact mem_iInter.mpr (fun i => hu i.val i.property.1)
  have hb : IsCompact (J ∩ Vᶜ) := hc.inter_right hV.isClosed_compl
  have hempty : (J ∩ Vᶜ) ∩ (⋂ i, K i) = ∅ := by
    rw [hlim]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have he : u = z := mem_singleton_iff.mp hu.2
    exact hu.1.2 (he.symm ▸ hzV)
  obtain ⟨i, hi⟩ := hb.elim_directed_family_closed K
    (fun _ => isClosed_closure) hempty hd
  refine ⟨i.val, i.property.1, ?_⟩
  intro x hx
  by_contra hnot
  have hxK : x ∈ K i := subset_closure hx
  have hbad : x ∈ (J ∩ Vᶜ) ∩ K i := ⟨⟨hsub i hxK, hnot⟩, hxK⟩
  rw [hi] at hbad
  exact hbad

/-- The stronger preperiodic theorem produces the radial landing
limit, rather than requiring it as a separate hypothesis. -/
theorem quadratic_preperiodic_angle_lands
    (c w : ℂ) (ψ : ℝ × ℝ → ℂ) (θ η R : ℝ) (n : ℕ) (k : ℤ)
    (hR : 0 < R)
    (hstep : ∀ t h : ℝ, 0 < h → (ψ (t,h))^2+c = ψ (2*t,2*h))
    (hper : ∀ (t h : ℝ) (j : ℤ), 0 < h → ψ (t+(j:ℝ),h) = ψ (t,h))
    (ha : ((2:ℝ)^n)*θ = η+(k:ℝ))
    (hcont : ContinuousOn (centeredChart ψ θ) {p | 0 < p.2})
    (hc : IsCompact (closure (centeredChart ψ θ '' wedge (0 : ℝ) R)))
    (htarget : fullImpression (centeredChart ψ η) (0 : ℝ) = {w}) :
    ∃ z, QuadraticEscape.orbit c n z = w ∧
      fullImpression (centeredChart ψ θ) (0 : ℝ) = {z} ∧
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → dist (ψ (θ,h)) z < ε := by
  obtain ⟨z, hz, hsing⟩ := quadratic_preperiodic_angle_impression c w ψ θ η R n k
    hR hstep hper ha hcont hc htarget
  refine ⟨z, hz, hsing, ?_⟩
  intro ε he
  obtain ⟨δ, hδ, hsub⟩ := full_impression_eventually_inside (centeredChart ψ θ)
    R hR hc z hsing (ball z ε) isOpen_ball (by simpa [Metric.mem_ball] using he)
  refine ⟨δ, hδ, ?_⟩
  intro h hh hlt
  have hp : ((0 : ℝ),h) ∈ wedge (0 : ℝ) δ :=
    ⟨by simpa [Metric.mem_ball] using hδ, hh, hlt⟩
  have hm : centeredChart ψ θ (0,h) ∈ ball z ε :=
    hsub ⟨(0,h), hp, rfl⟩
  simpa [centeredChart, Metric.mem_ball] using hm


end DecorationTwoSidedImpressions
