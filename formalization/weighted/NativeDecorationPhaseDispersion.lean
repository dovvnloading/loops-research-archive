import DecorationCriticalCycle
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Phase dispersion of the actual exterior footprint of native decoration
cylinders. All physical maps are the quadratic iterates in QuadraticEscape. -/
namespace NativeDecorationPhaseDispersion

open Set QuadraticEscape LoopsDecorationCriticalCycle

noncomputable section

def footprint (ψ : UnitAddCircle × ℝ → ℂ) (Q : Set ℂ) : Set UnitAddCircle :=
  {θ | ∃ h : ℝ, 0 < h ∧ ψ (θ,h) ∈ Q}

def halfTurn : UnitAddCircle := ((1/2 : ℝ) : UnitAddCircle)

theorem halfTurn_ne_zero : halfTurn ≠ 0 := by
  have hn : ‖halfTurn‖ = (1/2 : ℝ) := by
    simpa [halfTurn] using AddCircle.norm_half_period_eq (1 : ℝ)
  intro h
  rw [h, norm_zero] at hn
  norm_num at hn

theorem double_halfTurn : (2 : ℕ) • halfTurn = 0 := by
  unfold halfTurn
  rw [← AddCircle.coe_nsmul]
  have he : (2 : ℕ) • (1/2 : ℝ) = 1 := by norm_num [nsmul_eq_mul]
  rw [he, AddCircle.coe_period]

/-- The chart symmetry is derived from the actual one-step polynomial,
not assumed as a symmetry of a sector model. -/
theorem chart_halfTurn (c : ℂ) (ψ : UnitAddCircle × ℝ → ℂ)
    (hψ : InjOn ψ {p | 0 < p.2})
    (hconj : ∀ θ h, 0 < h → orbit c 1 (ψ (θ,h)) = ψ ((2:ℕ) • θ, 2*h))
    (θ : UnitAddCircle) (h : ℝ) (hh : 0 < h) :
    ψ (θ + halfTurn,h) = -ψ (θ,h) := by
  have ha : (2 : ℕ) • (θ + halfTurn) = (2:ℕ) • θ := by
    rw [nsmul_add, double_halfTurn, add_zero]
  have he : orbit c 1 (ψ (θ + halfTurn,h)) = orbit c 1 (ψ (θ,h)) := by
    rw [hconj _ _ hh, hconj _ _ hh, ha]
  have hs : (ψ (θ + halfTurn,h))^2 = (ψ (θ,h))^2 := by
    change (ψ (θ + halfTurn,h))^2 + c = (ψ (θ,h))^2 + c at he
    exact add_right_cancel he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with heq | hneg
  · have hp : (θ + halfTurn,h) = (θ,h) := hψ hh hh heq
    have ht : θ + halfTurn = θ := congrArg Prod.fst hp
    exact False.elim (halfTurn_ne_zero (add_left_cancel (ht.trans (add_zero θ).symm)))
  · exact hneg

theorem orbit_even (c : ℂ) (k : ℕ) (z : ℂ) :
    orbit c (k+1) (-z) = orbit c (k+1) z := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    change (orbit c (k+1) (-z))^2 + c = (orbit c (k+1) z)^2 + c
    rw [ih]

private theorem opposite_component_subset (c : ℂ) (k : ℕ) (U : Set ℂ)
    (a : ℂ) (ha : a ∈ orbit c (k+1) ⁻¹' U) :
    (fun z : ℂ => -z) '' connectedComponentIn (orbit c (k+1) ⁻¹' U) a ⊆
      connectedComponentIn (orbit c (k+1) ⁻¹' U) (-a) := by
  let C := connectedComponentIn (orbit c (k+1) ⁻¹' U) a
  have hC : IsPreconnected ((fun z : ℂ => -z) '' C) :=
    isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
  have hm : -a ∈ (fun z : ℂ => -z) '' C :=
    ⟨a, mem_connectedComponentIn ha, rfl⟩
  have hs : (fun z : ℂ => -z) '' C ⊆ orbit c (k+1) ⁻¹' U := by
    rintro _ ⟨z,hz,rfl⟩
    change orbit c (k+1) (-z) ∈ U
    rw [orbit_even]
    exact connectedComponentIn_subset _ _ hz
  exact hC.subset_connectedComponentIn hm hs

/-- Native puzzle pullbacks are closures of open inverse components.
Reflection is valid on those closures, with no assertion about
components of the inverse image of a closed puzzle. -/
theorem opposite_pullback_closures (c : ℂ) (k : ℕ) (U : Set ℂ)
    (a : ℂ) (ha : a ∈ orbit c (k+1) ⁻¹' U) :
    closure (connectedComponentIn (orbit c (k+1) ⁻¹' U) (-a)) =
      (fun z : ℂ => -z) '' closure (connectedComponentIn (orbit c (k+1) ⁻¹' U) a) := by
  have hb : -a ∈ orbit c (k+1) ⁻¹' U := by
    change orbit c (k+1) (-a) ∈ U
    rw [orbit_even]
    exact ha
  have hf := opposite_component_subset c k U a ha
  have hg := opposite_component_subset c k U (-a) hb
  rw [neg_neg] at hg
  have hf' := (image_closure_subset_closure_image continuous_neg).trans (closure_mono hf)
  have hg' := (image_closure_subset_closure_image continuous_neg).trans (closure_mono hg)
  refine Subset.antisymm ?_ hf'
  intro z hz
  have hn := hg' (show -z ∈ (fun z : ℂ => -z) '' closure
    (connectedComponentIn (orbit c (k+1) ⁻¹' U) (-a)) from ⟨z,hz,rfl⟩)
  exact ⟨-z,hn,neg_neg z⟩

theorem chart_iterate (c : ℂ) (ψ : UnitAddCircle × ℝ → ℂ)
    (hconj : ∀ θ h, 0 < h → orbit c 1 (ψ (θ,h)) = ψ ((2:ℕ) • θ, 2*h))
    (n : ℕ) (θ : UnitAddCircle) (h : ℝ) (hh : 0 < h) :
    orbit c n (ψ (θ,h)) = ψ ((2:ℕ)^n • θ,(2:ℝ)^n*h) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    change orbit c 1 (orbit c n (ψ (θ,h))) = _
    rw [ih, hconj _ _ (by positivity)]
    have ha : (2:ℕ) • ((2:ℕ)^n • θ) = (2:ℕ)^(n+1) • θ := by
      rw [pow_succ', mul_smul]
    have hh' : 2*((2:ℝ)^n*h) = (2:ℝ)^(n+1)*h := by
      rw [pow_succ']
      ring
    rw [ha,hh']

/-- Surjectivity of the physical cylinder arrow transports every actual
exterior angle, without assuming a rectangle or sector trace formula. -/
theorem physical_footprint_image (c : ℂ) (ψ : UnitAddCircle × ℝ → ℂ)
    (hψ : InjOn ψ {p | 0 < p.2})
    (hcover : ψ '' {p | 0 < p.2} = (filledLocus c)ᶜ)
    (hconj : ∀ θ h, 0 < h → orbit c 1 (ψ (θ,h)) = ψ ((2:ℕ) • θ, 2*h))
    (n : ℕ) (Q P : Set ℂ) (honto : orbit c n '' Q = P) :
    (fun θ : UnitAddCircle => (2:ℕ)^n • θ) '' footprint ψ Q = footprint ψ P := by
  apply Subset.antisymm
  · rintro _ ⟨θ,⟨h,hh,hz⟩,rfl⟩
    refine ⟨(2:ℝ)^n*h, by positivity, ?_⟩
    rw [← chart_iterate c ψ hconj n θ h hh, ← honto]
    exact ⟨_,hz,rfl⟩
  · rintro θ ⟨h,hh,hz⟩
    have hout : ψ (θ,h) ∈ (filledLocus c)ᶜ := by
      rw [← hcover]
      exact ⟨(θ,h),hh,rfl⟩
    have hm : ψ (θ,h) ∈ orbit c n '' (Q \ filledLocus c) := by
      rw [quadratic_exterior_image, honto]
      exact ⟨hz,hout⟩
    obtain ⟨z,hz',he⟩ := hm
    have hzout : z ∈ ψ '' {p | 0 < p.2} := by
      rw [hcover]
      exact hz'.2
    obtain ⟨u,hu,rfl⟩ := hzout
    have he' : ψ ((2:ℕ)^n • u.1,(2:ℝ)^n*u.2) = ψ (θ,h) :=
      (chart_iterate c ψ hconj n u.1 u.2 hu).symm.trans he
    have hp : ((2:ℕ)^n • u.1,(2:ℝ)^n*u.2) = (θ,h) :=
      hψ (show 0 < (2:ℝ)^n*u.2 by positivity) hh he'
    exact ⟨u.1,⟨u.2,hu,hz'.1⟩,congrArg Prod.fst hp⟩

/-- Distinct fixed angles of multiplication by d have a metric gap of
at least 1/(d-1) turns. This uses the quotient metric, not a choice of cut. -/
theorem fixed_ray_gap (d : ℕ) (hd : 1 < d) (x y : UnitAddCircle)
    (hne : x ≠ y) (hx : d • x = x) (hy : d • y = y) :
    1 ≤ ((d:ℝ)-1) * dist x y := by
  let u := x-y
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hdu : d • u = u := by
    dsimp [u]
    rw [nsmul_sub,hx,hy]
  have he : d-1+1 = d := by omega
  have hz : (d-1) • u = 0 := by
    have hs : (d-1) • u + u = u := by
      rw [← succ_nsmul, he, hdu]
    exact add_right_cancel (hs.trans (zero_add u).symm)
  have hf : IsOfFinAddOrder u := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d-1,by omega,hz⟩
  have ho : addOrderOf u ≤ d-1 := addOrderOf_le_of_nsmul_eq_zero (by omega) hz
  have ho' : (addOrderOf u : ℝ) ≤ (d:ℝ)-1 := by
    have he' : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [← he']
    exact_mod_cast ho
  have hg : (1:ℝ) ≤ addOrderOf u • ‖u‖ :=
    AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hu
  rw [nsmul_eq_mul] at hg
  rw [dist_eq_norm]
  exact hg.trans (mul_le_mul_of_nonneg_right ho' (norm_nonneg u))

theorem circle_nsmul_dist_le (d : ℕ) (x y : UnitAddCircle) :
    dist (d • x) (d • y) ≤ (d:ℝ) * dist x y := by
  simp only [dist_eq_norm, ← nsmul_sub]
  first | exact norm_nsmul_le | exact norm_nsmul_le (x-y)

theorem circle_real_interval_dist (l r x y : ℝ)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ r-l := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have h : ‖((x-y : ℝ) : UnitAddCircle)‖ ≤ ‖x-y‖ :=
    QuotientAddGroup.norm_mk_le_norm
  apply h.trans
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩

/-- All finite native words, not just the constant left word, have a
quantitative obstruction to one common affine inverse angular lift.
The first-level geometry is supplied by the actual open-component seeds
and the dividing-point boundary rays. The induction uses physical images. -/
theorem native_word_phase_dispersion (c : ℂ) (q : ℕ) (hq : 0 < q)
    (ψ : UnitAddCircle × ℝ → ℂ)
    (hψ : InjOn ψ {p | 0 < p.2})
    (hcover : ψ '' {p | 0 < p.2} = (filledLocus c)ᶜ)
    (hconj : ∀ θ h, 0 < h → orbit c 1 (ψ (θ,h)) = ψ ((2:ℕ) • θ, 2*h))
    (Q : List Bool → Set ℂ)
    (hshift : ∀ b w, orbit c q '' Q (b::w) = Q w)
    (U : Set ℂ) (a : ℂ) (ha : a ∈ orbit c q ⁻¹' U)
    (hL : Q [false] = closure (connectedComponentIn (orbit c q ⁻¹' U) a))
    (hR : Q [true] = closure (connectedComponentIn (orbit c q ⁻¹' U) (-a)))
    (α β : UnitAddCircle) (hne : α ≠ β)
    (hα : (2:ℕ)^q • α = α) (hβ : (2:ℕ)^q • β = β)
    (hLα : α ∈ footprint ψ (Q [false])) (hLβ : β ∈ footprint ψ (Q [false]))
    (w : List Bool) (hw : w ≠ []) :
    ∃ x ∈ footprint ψ (Q w), ∃ y ∈ footprint ψ (Q w),
      ((2:ℕ)^q : ℝ) ≤ (((2:ℕ)^q : ℝ)-1) *
        ((2:ℕ)^q : ℝ)^w.length * dist x y := by
  let d : ℕ := 2^q
  have hd : 1 < d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    dsimp [d]
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have hdR : (1:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hg := fixed_ray_gap d hd α β hne hα hβ
  have hbase : (d:ℝ) ≤ ((d:ℝ)-1)*(d:ℝ)*dist α β := by
    have hm := mul_le_mul_of_nonneg_left hg (show 0 ≤ (d:ℝ) by positivity)
    nlinarith only [hm]
  have href : Q [true] = (fun z : ℂ => -z) '' Q [false] := by
    rw [hR,hL]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    subst q
    exact opposite_pullback_closures c k U a ha
  have hright (θ : UnitAddCircle) (ht : θ ∈ footprint ψ (Q [false])) :
      θ + halfTurn ∈ footprint ψ (Q [true]) := by
    obtain ⟨h,hh,hz⟩ := ht
    refine ⟨h,hh,?_⟩
    rw [chart_halfTurn c ψ hψ hconj θ h hh, href]
    exact ⟨_,hz,rfl⟩
  change ∃ x ∈ footprint ψ (Q w), ∃ y ∈ footprint ψ (Q w),
    (d:ℝ) ≤ ((d:ℝ)-1)*(d:ℝ)^w.length*dist x y
  induction w with
  | nil => exact False.elim (hw rfl)
  | cons b w ih =>
    by_cases he : w = []
    · subst w
      cases b
      · exact ⟨α,hLα,β,hLβ,by simpa using hbase⟩
      · refine ⟨α+halfTurn,hright α hLα,β+halfTurn,hright β hLβ,?_⟩
        have hdist : dist (α+halfTurn) (β+halfTurn) = dist α β := by
          simp [dist_eq_norm]
        rw [hdist]
        simpa using hbase
    · obtain ⟨u,hu,v,hv,hgap⟩ := ih he
      have him := physical_footprint_image c ψ hψ hcover hconj q (Q (b::w)) (Q w) (hshift b w)
      rw [← him] at hu hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,rfl⟩ := hv
      have hmul : 0 ≤ ((d:ℝ)-1)*(d:ℝ)^w.length :=
        mul_nonneg (sub_nonneg.mpr hdR.le) (by positivity)
      have hb := hgap.trans (mul_le_mul_of_nonneg_left (circle_nsmul_dist_le d x y) hmul)
      exact ⟨x,hx,y,hy,by simpa only [List.length_cons,pow_succ,mul_assoc] using hb⟩

/-- No common affine inverse on an interval of at most one turn
can contain the actual footprint, for any choice of angular cut. -/
theorem native_word_no_single_affine_lift (c : ℂ) (q : ℕ) (hq : 0 < q)
    (ψ : UnitAddCircle × ℝ → ℂ)
    (hψ : InjOn ψ {p | 0 < p.2})
    (hcover : ψ '' {p | 0 < p.2} = (filledLocus c)ᶜ)
    (hconj : ∀ θ h, 0 < h → orbit c 1 (ψ (θ,h)) = ψ ((2:ℕ) • θ, 2*h))
    (Q : List Bool → Set ℂ)
    (hshift : ∀ b w, orbit c q '' Q (b::w) = Q w)
    (U : Set ℂ) (a : ℂ) (ha : a ∈ orbit c q ⁻¹' U)
    (hL : Q [false] = closure (connectedComponentIn (orbit c q ⁻¹' U) a))
    (hR : Q [true] = closure (connectedComponentIn (orbit c q ⁻¹' U) (-a)))
    (α β : UnitAddCircle) (hne : α ≠ β)
    (hα : (2:ℕ)^q • α = α) (hβ : (2:ℕ)^q • β = β)
    (hLα : α ∈ footprint ψ (Q [false])) (hLβ : β ∈ footprint ψ (Q [false]))
    (w : List Bool) (hw : w ≠ []) (l : ℝ) :
    ¬ footprint ψ (Q w) ⊆
      (fun t : ℝ => (t : UnitAddCircle)) '' Icc l (l+1/((2:ℕ)^q : ℝ)^w.length) := by
  intro hs
  obtain ⟨x,hx,y,hy,hgap⟩ :=
    native_word_phase_dispersion c q hq ψ hψ hcover hconj Q hshift U a ha hL hR
      α β hne hα hβ hLα hLβ w hw
  obtain ⟨u,hu,rfl⟩ := hs hx
  obtain ⟨v,hv,rfl⟩ := hs hy
  let d : ℝ := ((2:ℕ)^q : ℝ)
  have hd : 1 < d := by
    have hn : 1 < (2:ℕ)^q := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^k := by positivity
      omega
    exact_mod_cast hn
  have hp : 0 < d^w.length := by positivity
  have hdist := circle_real_interval_dist l (l+1/d^w.length) u v hu hv
  have hdist' : dist (u : UnitAddCircle) (v : UnitAddCircle) ≤ 1/d^w.length := by
    linarith only [hdist]
  have hprod := (le_div_iff₀ hp).mp hdist'
  have hprod' : d^w.length * dist (u : UnitAddCircle) (v : UnitAddCircle) ≤ 1 := by
    simpa only [mul_comm] using hprod
  have hh := mul_le_mul_of_nonneg_left hprod' (sub_nonneg.mpr hd.le)
  rw [mul_one, ← mul_assoc] at hh
  change d ≤ (d-1)*d^w.length*dist (u : UnitAddCircle) (v : UnitAddCircle) at hgap
  linarith only [hh,hgap]

end
end NativeDecorationPhaseDispersion
