import MultiplierTransversality
import ComponentEdges

/-!
# Satellite copies shrink, if the multiplier keeps a uniform margin outside the unit circle

`Margin δ ρ` says: for all periods at once, the multiplier of a cycle has nonzero derivative with
respect to the parameter while it is outside the unit circle by less than `ρ` and stays at distance
`δ` from one.  On and inside the circle this is `multiplier_transverse_closed`.  Outside it is
**assumed** here.

1. `NoStall.covering`, `NoStall.exists_chart`: where the multiplier does not stall, the curve of
   cycles is a covering of the multiplier plane.  So over a disc away from one, the parameters of a
   connected set of cycles are values of one holomorphic function on the disc.
2. `nearly_constant`: a bounded holomorphic function on a disc around a point of the unit circle is
   nearly constant near that point, if it maps the part inside the unit disc to a small area.
3. `finite_large_attrExact`: the parameters with an attracting cycle of exact period `P` have an area
   that tends to zero.
4. `Margin.shrink`: so connected sets of cycles with large period and multiplier close to one point of
   the unit circle have parameters close to each other.
5. `attachedCurve.exists_connected`: the cycles attached to one root of unity of large order contain
   connected families over a neighborhood in the Mandelbrot set.
6. `shrinking_connected_nhds_of_margin`: the conclusion, for infinitely many satellite steps whose
   ratio is at least a constant times the period.
-/

open Set Filter Topology QuadraticEscape MeasureTheory Metric
namespace Transversality
open RayLanding JuliaExterior MandelbrotConnected PortraitRigidity FastSatellites AttractingParameters
open ComponentEdges

/-- The multiplier of `f_c^P` at `y`, as a function of the pair. -/
noncomputable def mult (P : ℕ) (x : ℂ × ℂ) : ℂ := deriv (orbit x.1 P) x.2

theorem continuous_mult (P : ℕ) : Continuous (mult P) := continuous_deriv_orbit P

theorem continuous_orbit₂ (n : ℕ) : Continuous fun x : ℂ × ℂ => orbit x.1 n x.2 :=
  (contDiff_orbit n).continuous

/-- Near a fixed point of `f_c^P` with multiplier different from one there is exactly one fixed point
for each parameter, and it moves holomorphically. -/
theorem exists_motion {P : ℕ} {c y : ℂ} (hfix : orbit c P y = y) (h1 : mult P (c, y) ≠ 1) :
    ∃ ζ : ℂ → ℂ, ζ c = y ∧ AnalyticAt ℂ ζ c ∧ (∀ᶠ w in 𝓝 c, orbit w P (ζ w) = ζ w) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (c, y), orbit v.1 P v.2 = v.2 ↔ ζ v.1 = v.2 := by
  obtain ⟨ζ, k1, k2, k3, k4, -⟩ := LoopsQuadraticTransversality.periodic_point_motion c y P
    (by rw [returnOrbit_eq]; exact hfix) (by rw [returnMultiplier_eq]; exact h1)
  simp only [returnOrbit_eq] at k3 k4
  exact ⟨ζ, k1, k2, k3, k4⟩

theorem analyticAt_mult {P : ℕ} {ζ : ℂ → ℂ} {c : ℂ} (hζ : AnalyticAt ℂ ζ c) :
    AnalyticAt ℂ (fun w => mult P (w, ζ w)) c := by
  have h1 : ∀ j, AnalyticAt ℂ (fun w => orbit w j (ζ w)) c := by
    intro j
    induction j with
    | zero => exact hζ
    | succ j ih => exact (ih.pow 2).add analyticAt_id
  have h2 : (fun w => mult P (w, ζ w)) = fun w => ∏ j ∈ Finset.range P, 2 * orbit w j (ζ w) :=
    funext fun w => deriv_orbit_eq_prod w (ζ w) P
  rw [h2]
  exact Finset.analyticAt_fun_prod _ fun j _ => analyticAt_const.mul (h1 j)

/-- The cycles of exact period `P` with multiplier in a closed disc. -/
def curve (P : ℕ) (ξ : ℂ) (r : ℝ) : Set (ℂ × ℂ) :=
  {x | Exact P x.1 x.2 ∧ ‖mult P x - ξ‖ ≤ r}

section

variable {P : ℕ} {ξ : ℂ} {r : ℝ}

theorem ne_one_of_near (hr : r < ‖ξ - 1‖) {μ : ℂ} (h : ‖μ - ξ‖ ≤ r) : μ ≠ 1 := by
  rintro rfl; rw [norm_sub_rev] at h; linarith

/-- On compact parts of the multiplier plane away from one, limits keep their exact period. -/
theorem isClosed_curve (hr : r < ‖ξ - 1‖) : IsClosed (curve P ξ r) := by
  refine isClosed_iff_clusterPt.2 fun x₀ hx₀ => ?_
  have hne : (𝓝[curve P ξ r] x₀).NeBot := hx₀
  obtain ⟨c₀, y₀⟩ := x₀
  have hle : ‖mult P (c₀, y₀) - ξ‖ ≤ r := by
    have : IsClosed {x : ℂ × ℂ | ‖mult P x - ξ‖ ≤ r} :=
      isClosed_le ((continuous_mult P).sub continuous_const).norm continuous_const
    exact this.closure_subset_iff.2 (fun x hx => hx.2) (mem_closure_iff_clusterPt.2 hx₀)
  have hfix : orbit c₀ P y₀ = y₀ := by
    have : IsClosed {x : ℂ × ℂ | orbit x.1 P x.2 = x.2} :=
      isClosed_eq (continuous_orbit₂ P) continuous_snd
    exact this.closure_subset_iff.2 (fun x hx => hx.1.1) (mem_closure_iff_clusterPt.2 hx₀)
  obtain ⟨ζ, -, -, -, h4⟩ := exists_motion hfix (ne_one_of_near hr hle)
  refine ⟨⟨hfix, fun i hi hiP hiy => ?_⟩, hle⟩
  have ht : Tendsto (fun x : ℂ × ℂ => (x.1, orbit x.1 i x.2)) (𝓝 (c₀, y₀)) (𝓝 (c₀, y₀)) := by
    have : Continuous fun x : ℂ × ℂ => (x.1, orbit x.1 i x.2) :=
      continuous_fst.prodMk (continuous_orbit₂ i)
    have := this.tendsto (c₀, y₀)
    simp only [hiy] at this
    exact this
  have hev : ∀ᶠ x : ℂ × ℂ in 𝓝[curve P ξ r] (c₀, y₀), False := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h4, nhdsWithin_le_nhds (ht.eventually h4)]
      with x hx h5 h6
    have h7 := h5.1 hx.1.1
    have h8 := h6.1 (by
      show orbit x.1 P (orbit x.1 i x.2) = orbit x.1 i x.2
      rw [← orbit_add', add_comm, orbit_add', hx.1.1])
    exact hx.1.2 i hi hiP (h8.symm.trans h7)
  exact hev.exists.elim fun _ h => h

theorem isCompact_curve (hP : 0 < P) (hr : r < ‖ξ - 1‖) (h2 : ‖ξ‖ + r ≤ 2) :
    IsCompact (curve P ξ r) := by
  refine ((isCompact_closedBall (0 : ℂ) 4).prod (isCompact_closedBall (0 : ℂ) 3)).of_isClosed_subset
    (isClosed_curve hr) fun x hx => ?_
  have h3 : ‖deriv (orbit x.1 P) x.2‖ ≤ 2 := by
    have h4 : ‖deriv (orbit x.1 P) x.2 - ξ‖ ≤ r := hx.2
    have := norm_sub_norm_le (deriv (orbit x.1 P) x.2) ξ
    linarith
  have hc : ‖x.1‖ ≤ 4 := by
    by_contra hcon
    push Not at hcon
    have hb : ∀ n, ‖orbit x.1 n x.2‖ ≤ 1 + Real.sqrt ‖x.1‖ := fun n => by
      refine norm_periodic_le hP ?_ (Real.sqrt_nonneg _) (Real.sq_sqrt (norm_nonneg _)).ge
      rw [← orbit_add', add_comm, orbit_add', hx.1.1]
    set s := Real.sqrt ‖x.1‖
    have hs2 : s ^ 2 = ‖x.1‖ := Real.sq_sqrt (norm_nonneg _)
    have hs4 : 2 < s := by nlinarith [Real.sqrt_nonneg ‖x.1‖]
    have hlow : ∀ n, 1 < ‖orbit x.1 n x.2‖ := by
      intro n
      have h1 := hb (n + 1)
      have h3 := norm_sub_le (orbit x.1 n x.2 ^ 2 + x.1) (orbit x.1 n x.2 ^ 2)
      rw [add_sub_cancel_left, norm_pow] at h3
      have h4 : ‖orbit x.1 n x.2 ^ 2 + x.1‖ ≤ 1 + s := h1
      nlinarith [norm_nonneg (orbit x.1 n x.2)]
    have hd : ∀ n, 0 < n → 2 < ‖deriv (orbit x.1 n) x.2‖ := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rw [deriv_orbit_succ, norm_mul, norm_mul, Complex.norm_ofNat]
        have := hlow n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [show orbit x.1 0 = id from rfl, deriv_id, norm_one] at *
          simp only [id] at this ⊢; linarith
        · nlinarith [ih hn]
    linarith [hd P hP]
  refine ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 ?_⟩
  have := norm_periodic_le hP hx.1.1 (s := 2) (by norm_num) (hc.trans (by norm_num))
  linarith

/-- The multiplier of the cycles of exact period `P` does not stall while it stays in an open disc. -/
def NoStall (P : ℕ) (ξ : ℂ) (r : ℝ) : Prop :=
  ∀ (c : ℂ) (ζ : ℂ → ℂ) (d : ℂ), AnalyticAt ℂ ζ c → (∀ᶠ w in 𝓝 c, orbit w P (ζ w) = ζ w) →
    Exact P c (ζ c) → ‖mult P (c, ζ c) - ξ‖ < r →
      HasDerivAt (fun w => mult P (w, ζ w)) d c → d ≠ 0


/-- The local shape of the curve of cycles over the multiplier plane. -/
theorem NoStall.local (h : NoStall P ξ r) (hr : r < ‖ξ - 1‖) {x₀ : ℂ × ℂ} (hx : x₀ ∈ curve P ξ r)
    (hlt : ‖mult P x₀ - ξ‖ < r) :
    ∃ ζ : ℂ → ℂ, ζ x₀.1 = x₀.2 ∧ AnalyticAt ℂ ζ x₀.1 ∧
      deriv (fun w => mult P (w, ζ w)) x₀.1 ≠ 0 ∧
      (∀ᶠ w in 𝓝 x₀.1, (w, ζ w) ∈ curve P ξ r) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 x₀, orbit v.1 P v.2 = v.2 ↔ ζ v.1 = v.2 := by
  obtain ⟨c₀, y₀⟩ := x₀
  have h1 : mult P (c₀, y₀) ≠ 1 := ne_one_of_near hr hlt.le
  obtain ⟨ζ, k1, k2, k3, k4⟩ := exists_motion hx.1.1 h1
  simp only at k1
  have hm := analyticAt_mult (P := P) k2
  refine ⟨ζ, k1, k2, ?_, ?_, k4⟩
  · exact h c₀ ζ _ k2 k3 (by rw [k1]; exact hx.1) (by rw [k1]; exact hlt)
      hm.differentiableAt.hasDerivAt
  · have h2 : ∀ᶠ w in 𝓝 c₀, ‖mult P (w, ζ w) - ξ‖ < r := by
      have : ContinuousAt (fun w => ‖mult P (w, ζ w) - ξ‖) c₀ :=
        (hm.continuousAt.sub continuousAt_const).norm
      exact this.eventually (gt_mem_nhds (by simpa only [k1] using hlt))
    have h3 : ∀ᶠ w in 𝓝 c₀, ∀ i ∈ Finset.Ioo 0 P, orbit w i (ζ w) ≠ ζ w := by
      rw [Finset.eventually_all]
      intro i hi
      have h5 : ContinuousAt (fun w => orbit w i (ζ w)) c₀ :=
        (continuous_orbit₂ i).continuousAt.comp (f := fun w => (w, ζ w))
          (continuousAt_id.prodMk k2.continuousAt)
      refine (h5.ne_iff_eventually_ne k2.continuousAt).1 ?_
      rw [k1]
      exact hx.1.2 i (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2
    filter_upwards [h2, h3, k3] with w a1 a2 a3
    exact ⟨⟨a3, fun i i1 i2 => a2 i (Finset.mem_Ioo.2 ⟨i1, i2⟩)⟩, a1.le⟩

theorem NoStall.exists_injOn (h : NoStall P ξ r) (hr : r < ‖ξ - 1‖) {x₀ : ℂ × ℂ}
    (hx : x₀ ∈ curve P ξ r) (hlt : ‖mult P x₀ - ξ‖ < r) :
    ∃ U ∈ 𝓝 x₀, InjOn (mult P) (U ∩ curve P ξ r) := by
  obtain ⟨ζ, k1, k2, k3, -, k5⟩ := h.local hr hx hlt
  have hs := (analyticAt_mult (P := P) k2).hasStrictDerivAt
  obtain ⟨V, hV, hinj⟩ : ∃ V ∈ 𝓝 x₀.1, InjOn (fun w => mult P (w, ζ w)) V :=
    have hs' := hs.hasStrictFDerivAt_equiv k3
    ⟨_, (hs'.toOpenPartialHomeomorph _).open_source.mem_nhds
      hs'.mem_toOpenPartialHomeomorph_source, (hs'.toOpenPartialHomeomorph _).injOn⟩
  refine ⟨{v | v.1 ∈ V ∧ (orbit v.1 P v.2 = v.2 ↔ ζ v.1 = v.2)},
    (continuous_fst.continuousAt.eventually hV).and k5, ?_⟩
  rintro ⟨a, a'⟩ ⟨⟨a1, a2⟩, a3⟩ ⟨b, b'⟩ ⟨⟨b1, b2⟩, b3⟩ hab
  have e1 := a2.1 a3.1.1
  have e2 := b2.1 b3.1.1
  simp only at e1 e2 a1 b1
  subst e1; subst e2
  have := hinj a1 b1 hab
  rw [this]

theorem NoStall.image_mem (h : NoStall P ξ r) (hr : r < ‖ξ - 1‖) {x₀ : ℂ × ℂ}
    (hx : x₀ ∈ curve P ξ r) (hlt : ‖mult P x₀ - ξ‖ < r) {N : Set (ℂ × ℂ)} (hN : N ∈ 𝓝 x₀) :
    mult P '' (N ∩ curve P ξ r) ∈ 𝓝 (mult P x₀) := by
  obtain ⟨ζ, k1, k2, k3, k4, -⟩ := h.local hr hx hlt
  have hs := (analyticAt_mult (P := P) k2).hasStrictDerivAt
  have h1 : ContinuousAt (fun w => (w, ζ w)) x₀.1 := continuousAt_id.prodMk k2.continuousAt
  have h2 : ∀ᶠ w in 𝓝 x₀.1, (w, ζ w) ∈ N := h1.eventually (by
    show N ∈ 𝓝 (x₀.1, ζ x₀.1)
    rw [k1]; exact hN)
  have h3 := hs.map_nhds_eq k3
  have h4 : mult P (x₀.1, ζ x₀.1) = mult P x₀ := by rw [k1]
  rw [h4] at h3
  rw [← h3]
  refine mem_map.2 (mem_of_superset (h2.and k4) fun w hw => ⟨(w, ζ w), hw, rfl⟩)

/-- Over the open disc the curve of cycles is a covering of the multiplier plane. -/
theorem NoStall.covering (h : NoStall P ξ r) (hP : 0 < P) (hr : r < ‖ξ - 1‖) (h2 : ‖ξ‖ + r ≤ 2) :
    IsCoveringMapOn (fun x : curve P ξ r => mult P x) (Metric.ball ξ r) := by
  haveI : CompactSpace (curve P ξ r) := isCompact_iff_compactSpace.1 (isCompact_curve hP hr h2)
  have hcont : Continuous fun x : curve P ξ r => mult P x :=
    (continuous_mult P).comp continuous_subtype_val
  refine IsCoveringMapOn.of_isLocalHomeomorphOn hcont fun x₀ hx₀ => ?_
  have hlt : ∀ x : curve P ξ r, mult P x ∈ Metric.ball ξ r → ‖mult P x - ξ‖ < r := fun x hx => by
    rwa [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨U, hU, hinj⟩ := h.exists_injOn hr x₀.2 (hlt x₀ hx₀)
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hU
  set W : Set (curve P ξ r) := (Subtype.val ⁻¹' V) ∩ (fun x : curve P ξ r => mult P x) ⁻¹' Metric.ball ξ r
  have hW : IsOpen W := (hVo.preimage continuous_subtype_val).inter
    (Metric.isOpen_ball.preimage hcont)
  have hWi : InjOn (fun x : curve P ξ r => mult P x) W := fun a ha b hb hab =>
    Subtype.ext (hinj ⟨hVU ha.1, a.2⟩ ⟨hVU hb.1, b.2⟩ hab)
  have hopen : ∀ A ⊆ W, IsOpen A → IsOpen ((fun x : curve P ξ r => mult P x) '' A) := by
    intro A hAW hA
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨N, hN, hNA⟩ := mem_nhds_subtype _ _ _ |>.1 (hA.mem_nhds hx)
    refine mem_of_superset (h.image_mem hr x.2 (hlt x (hAW hx).2) hN) ?_
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨⟨v, hv'⟩, hNA hv, rfl⟩
  haveI : Nonempty (curve P ξ r) := ⟨x₀⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hWi.toPartialEquiv _ _)
    hcont.continuousOn (fun A hA => ?_) hW, ⟨hxV, hx₀⟩, rfl⟩
  have e : ((hWi.toPartialEquiv _ _).source.restrict (hWi.toPartialEquiv _ _)) '' A =
      (fun x : curve P ξ r => mult P x) '' (Subtype.val '' A) := by
    rw [← image_comp]; rfl
  rw [e]
  exact hopen _ (by rintro _ ⟨x, -, rfl⟩; exact x.2) (hW.isOpenMap_subtype_val A hA)

/-- **One holomorphic chart for a connected set of cycles.**  If the multiplier does not stall over a
disc away from one, then the parameters of a connected set of cycles with multipliers in the disc lie
in the image of one holomorphic function on the disc. -/
theorem NoStall.exists_chart (h : NoStall P ξ r) (hP : 0 < P) (hr : r < ‖ξ - 1‖)
    (h2 : ‖ξ‖ + r ≤ 2) {S : Set (ℂ × ℂ)} (hS : IsConnected S)
    (hex : ∀ v ∈ S, Exact P v.1 v.2 ∧ mult P v ∈ Metric.ball ξ r) :
    ∃ ψ η : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball ξ r) ∧
      (∀ w ∈ Metric.ball ξ r, Exact P (ψ w) (η w) ∧ mult P (ψ w, η w) = w) ∧
      ∀ v ∈ S, ψ (mult P v) = v.1 := by
  obtain ⟨c₁, hc₁⟩ := hS.nonempty
  have hmem : ∀ c ∈ S, c ∈ curve P ξ r := fun c hc => ⟨(hex c hc).1, by
    have := (hex c hc).2; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le⟩
  have hcov := h.covering hP hr h2
  have hr0 : 0 < r := Metric.pos_of_mem_ball (hex c₁ hc₁).2
  haveI : SimplyConnectedSpace (Metric.ball ξ r) := by
    haveI : ContractibleSpace (Metric.ball ξ r) :=
      (convex_ball ξ r).contractibleSpace ⟨ξ, Metric.mem_ball_self hr0⟩
    infer_instance
  haveI : LocallyPathConnectedSpace (Metric.ball ξ r) :=
    Metric.isOpen_ball.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.ball ξ r, ℂ))
    (a₀ := ⟨_, (hex c₁ hc₁).2⟩) (e₀ := ⟨_, hmem c₁ hc₁⟩) rfl fun a => a.2
  have hF3 : ∀ a, mult P (F a) = a := fun a => congr_fun hF2 a
  classical
  set G : ℂ → ℂ × ℂ := fun w => if hw : w ∈ Metric.ball ξ r then (F ⟨w, hw⟩ : ℂ × ℂ) else 0
  have hG : ∀ w (hw : w ∈ Metric.ball ξ r), G w = F ⟨w, hw⟩ := fun w hw => dif_pos hw
  have hGc : ContinuousOn G (Metric.ball ξ r) := by
    rw [continuousOn_iff_continuous_restrict]
    have : (Metric.ball ξ r).restrict G = fun a => (F a : ℂ × ℂ) := funext fun a => hG a a.2
    rw [this]
    exact continuous_subtype_val.comp F.continuous
  have hGm : ∀ w ∈ Metric.ball ξ r, G w ∈ curve P ξ r ∧ mult P (G w) = w := fun w hw => by
    rw [hG w hw]; exact ⟨(F ⟨w, hw⟩).2, hF3 _⟩
  refine ⟨fun w => (G w).1, fun w => (G w).2, fun w hw => ?_, fun w hw => ⟨(hGm w hw).1.1, (hGm w hw).2⟩, ?_⟩
  · have hlt : ‖mult P (G w) - ξ‖ < r := by
      rw [(hGm w hw).2]; rwa [Metric.mem_ball, dist_eq_norm] at hw
    obtain ⟨ζ, k1, k2, k3, -, k5⟩ := h.local hr (hGm w hw).1 hlt
    have hs := (analyticAt_mult (P := P) k2).hasStrictDerivAt
    have hGw : ContinuousAt G w := hGc.continuousAt (Metric.isOpen_ball.mem_nhds hw)
    have hfst : ContinuousAt (fun w => (G w).1) w := continuous_fst.continuousAt.comp hGw
    have hval : ∀ᶠ v in 𝓝 w, mult P ((G v).1, ζ (G v).1) = v := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw, hGw.eventually k5] with v hv hv'
      rw [hv'.1 (hGm v hv).1.1.1]; exact (hGm v hv).2
    exact (HasDerivAt.of_local_left_inverse hfst hs.hasDerivAt k3 hval).differentiableAt.differentiableWithinAt
  · -- both lifts of the multiplier along `S` start at the same point
    haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
    set p := (Metric.ball ξ r).restrictPreimage fun x : curve P ξ r => mult P x with hp
    have hcov' : IsCoveringMap p := hcov.isCoveringMap_restrictPreimage
    let g₁ : S → (fun x : curve P ξ r => mult P x) ⁻¹' Metric.ball ξ r :=
      fun a => ⟨⟨a, hmem a a.2⟩, (hex a a.2).2⟩
    have hg₁ : Continuous g₁ := (continuous_subtype_val.subtype_mk _).subtype_mk _
    let m : S → Metric.ball ξ r := fun a => ⟨mult P a, (hex a a.2).2⟩
    have hm : Continuous m := ((continuous_mult P).comp continuous_subtype_val).subtype_mk _
    let g₂ : S → (fun x : curve P ξ r => mult P x) ⁻¹' Metric.ball ξ r :=
      fun a => ⟨F (m a), by rw [mem_preimage, hF3]; exact (m a).2⟩
    have hg₂ : Continuous g₂ := (F.continuous.comp hm).subtype_mk _
    have he : g₁ = g₂ := hcov'.eq_of_comp_eq hg₁ hg₂ (by
      funext a; apply Subtype.ext
      show mult P (a : ℂ × ℂ) = mult P (F (m a))
      rw [hF3]) ⟨c₁, hc₁⟩ (by
      apply Subtype.ext
      show (⟨c₁, _⟩ : curve P ξ r) = F ⟨mult P c₁, _⟩
      exact hF1.symm)
    intro c hc
    have := congr_arg (fun z => (z.1.1 : ℂ × ℂ).1) (congr_fun he ⟨c, hc⟩)
    show (G (mult P c)).1 = c.1
    rw [hG _ (hex c hc).2]
    exact this.symm

end

/-- A bounded holomorphic function covers an area that controls its derivative. -/
theorem deriv_le_of_area {ψ : ℂ → ℂ} {a : ℂ} {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hd : DifferentiableOn ℂ ψ (ball a s)) (hb : ∀ z ∈ ball a s, ‖ψ z‖ ≤ 4)
    (hv : volume (ψ '' ball a s) < ENNReal.ofReal (Real.pi * η ^ 4 * s ^ 4 / 65536)) :
    ‖deriv ψ a‖ ≤ η := by
  by_contra hcon
  push Not at hcon
  set A := ‖deriv ψ a‖ with hA
  have hA0 : 0 < A := hη.trans hcon
  have hd1 : ∀ z ∈ ball a (s / 2), ‖deriv ψ z‖ ≤ 8 / s := by
    intro z hz
    have hsub : closedBall z (s / 2) ⊆ closure (ball z (s / 2)) := by
      rw [closure_ball _ (half_pos hs).ne']
    have hsub' : ball z (s / 2) ⊆ ball a s := fun w hw => by
      rw [mem_ball] at *; linarith [dist_triangle w z a]
    have key : ∀ x ∈ Ioo 0 (s / 2), ‖deriv ψ z‖ ≤ 4 / x := by
      intro x hx
      have hsub2 : closedBall z x ⊆ ball a s := (closedBall_subset_ball hx.2).trans hsub'
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hx.1
        (DifferentiableOn.diffContOnCl (by
          rw [closure_ball _ hx.1.ne']; exact hd.mono hsub2)) fun w hw => hb w (hsub2 (sphere_subset_closedBall hw))
    have hlim : Tendsto (fun x : ℝ => 4 / x) (𝓝[<] (s / 2)) (𝓝 (4 / (s / 2))) :=
      (tendsto_const_nhds.div tendsto_id (half_pos hs).ne').mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT (half_pos hs)] with x hx using key x hx)
    calc _ ≤ 4 / (s / 2) := this
      _ = 8 / s := by field_simp; norm_num
  have hAle : A ≤ 8 / s := hd1 a (mem_ball_self (half_pos hs))
  set t := A * s ^ 2 / 128 with ht
  have ht0 : 0 < t := by positivity
  have hts : t < s / 2 := by
    have : A * s ≤ 8 := by rwa [le_div_iff₀ hs] at hAle
    rw [ht]; nlinarith
  have hdd : DifferentiableOn ℂ (deriv ψ) (ball a (s / 2)) :=
    (hd.deriv isOpen_ball).mono (ball_subset_ball (by linarith))
  have hd2 : ∀ z ∈ ball a t, ‖deriv ψ z - deriv ψ a‖ ≤ A / 2 := by
    intro z hz
    have hz' : z ∈ ball a (s / 2) := ball_subset_ball hts.le hz
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 17 / s) hdd (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le (deriv ψ w) (deriv ψ a)
      have e1 := hd1 w hw
      have : 8 / s + 8 / s < 17 / s := by rw [← add_div]; gcongr; norm_num
      linarith) hz'
    rw [dist_eq_norm, dist_eq_norm] at h1
    rw [mem_ball, dist_eq_norm] at hz
    refine h1.trans ?_
    calc 17 / s / (s / 2) * ‖z - a‖ ≤ 17 / s / (s / 2) * t := by gcongr
      _ = A * (17 / 64) := by rw [ht]; field_simp; norm_num
      _ ≤ A / 2 := by linarith
  have hsub : ball a t ⊆ ball a s := ball_subset_ball (by linarith)
  have hinj : InjOn ψ (ball a t) := by
    intro x hx y hy hxy
    by_contra hne
    have hder : ∀ z ∈ ball a t, HasDerivWithinAt (fun z => ψ z - deriv ψ a * z)
        (deriv ψ z - deriv ψ a) (ball a t) z := fun z hz => by
      have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
      have h2 := h1.sub ((hasDerivAt_id z).const_mul (deriv ψ a))
      rw [mul_one] at h2
      exact h2.hasDerivWithinAt
    have h1 := (convex_ball a t).norm_image_sub_le_of_norm_hasDerivWithin_le hder hd2 hx hy
    have e : (ψ y - deriv ψ a * y) - (ψ x - deriv ψ a * x) = -(deriv ψ a * (y - x)) := by
      rw [hxy]; ring
    rw [e, norm_neg, norm_mul] at h1
    have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    nlinarith
  have harea := integral_image (f := ψ) (f' := deriv ψ) (s := ball a t) measurableSet_ball
    (fun z hz => (hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt) hinj fun _ => 1
  have hvol : volume.real (ball a t) = Real.pi * t ^ 2 := by
    rw [Measure.real, Complex.volume_ball]
    simp [ht0.le]; ring
  have hcont : ContinuousOn (fun z => ‖deriv ψ z‖ ^ 2 * (1 : ℝ)) (closedBall a t) := by
    refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.norm ?_) 2) continuousOn_const
    exact hdd.continuousOn.mono (closedBall_subset_ball hts)
  have hlow : (A / 2) ^ 2 * (Real.pi * t ^ 2) ≤ ∫ z in ball a t, ‖deriv ψ z‖ ^ 2 * (1 : ℝ) := by
    have h1 : ∫ _ in ball a t, (A / 2) ^ 2 = (A / 2) ^ 2 * (Real.pi * t ^ 2) := by
      rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
    rw [← h1]
    refine setIntegral_mono_on (integrableOn_const (by finiteness))
      ((hcont.integrableOn_compact (isCompact_closedBall a t)).mono_set ball_subset_closedBall)
      measurableSet_ball fun z hz => ?_
    have h2 : A / 2 ≤ ‖deriv ψ z‖ := by
      have h3 := norm_sub_le (deriv ψ z) (deriv ψ z - deriv ψ a)
      rw [sub_sub_cancel] at h3
      linarith [hd2 z hz]
    rw [mul_one]
    gcongr
  rw [← harea] at hlow
  have hfin : volume (ψ '' ball a s) ≠ ⊤ := (hv.trans ENNReal.ofReal_lt_top).ne
  have h4 : ∫ _ in ψ '' ball a t, (1 : ℝ) ≤ volume.real (ψ '' ball a s) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_mono (image_mono hsub) hfin
  have h5 : volume.real (ψ '' ball a s) < Real.pi * η ^ 4 * s ^ 4 / 65536 := by
    rw [Measure.real]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hv
  have h6 : (A / 2) ^ 2 * (Real.pi * t ^ 2) = Real.pi * A ^ 4 * s ^ 4 / 65536 := by rw [ht]; ring
  have h7 : Real.pi * η ^ 4 * s ^ 4 / 65536 ≤ Real.pi * A ^ 4 * s ^ 4 / 65536 := by
    have := Real.pi_pos
    gcongr
  linarith

/-- **A bounded holomorphic function on a disc around a point of the unit circle is nearly constant
near that point, if it maps the part inside the unit disc to a small area.**  No injectivity is
needed. -/
theorem nearly_constant {ρ ε : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∃ κ > 0, ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball ξ ρ) →
      (∀ z ∈ ball ξ ρ, ‖ψ z‖ ≤ 4) → volume (ψ '' (ball ξ ρ ∩ ball 0 1)) < ENNReal.ofReal κ →
      ∀ w ∈ ball ξ (ρ / 16), ∀ w' ∈ ball ξ (ρ / 16), ‖ψ w - ψ w'‖ ≤ ε := by
  set l := Real.log (ρ / 16)
  set u := Real.log (5 * ρ / 8)
  have hlu : l < u := Real.log_lt_log (by linarith) (by linarith)
  set m := Real.log (5 * ρ / 16)
  have hmu : m < u := Real.log_lt_log (by linarith) (by linarith)
  set θ := (u - m) / (u - l)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  obtain ⟨η, hη, hη1, hηε, hηθ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 2 ∧ η ^ θ * 8 ≤ ε / 2 := by
    have h1 : Tendsto (fun η : ℝ => η ^ θ * 8) (𝓝[>] 0) (𝓝 (0 ^ θ * 8)) :=
      ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto.mul_const 8).mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hθ.ne', zero_mul] at h1
    have h2 := h1.eventually (ge_mem_nhds (half_pos hε))
    have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
    have h4 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ ε / 2 := nhdsWithin_le_nhds (ge_mem_nhds (half_pos hε))
    obtain ⟨η, k1, k2, k3, k4⟩ := (h2.and (h3.and (h4.and self_mem_nhdsWithin))).exists
    exact ⟨η, k4, k2, k3, k1⟩
  refine ⟨Real.pi * η ^ 4 * (ρ / 16) ^ 4 / 65536, by have := Real.pi_pos; positivity,
    fun ξ hξ ψ hd hb hv => ?_⟩
  set a := ((1 - ρ / 4 : ℝ) : ℂ) * ξ
  have hanorm : ‖a‖ = 1 - ρ / 4 := by
    rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have haξ : ‖a - ξ‖ = ρ / 4 := by
    have : a - ξ = ((-(ρ / 4) : ℝ) : ℂ) * ξ := by simp only [a]; push_cast; ring
    rw [this, norm_mul, hξ, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]
  have hin : ∀ x, x ≤ 3 * ρ / 4 → ball a x ⊆ ball ξ ρ := fun x hx z hz => by
    rw [mem_ball, dist_eq_norm] at *
    have := norm_sub_le_norm_sub_add_norm_sub z a ξ
    linarith
  -- the function is small near `a`
  have hsmall : ∀ z ∈ closedBall a (ρ / 16), ‖ψ z - ψ a‖ ≤ η := by
    have hder : ∀ z ∈ closedBall a (ρ / 16), ‖deriv ψ z‖ ≤ η := by
      intro z hz
      have h1 : ball z (ρ / 16) ⊆ ball ξ ρ ∩ ball 0 1 := fun w hw => by
        rw [mem_ball, dist_eq_norm] at hw
        rw [mem_closedBall, dist_eq_norm] at hz
        have h2 := norm_sub_le_norm_sub_add_norm_sub w z a
        refine ⟨hin (3 * ρ / 4) le_rfl (by rw [mem_ball, dist_eq_norm]; linarith), ?_⟩
        rw [mem_ball_zero_iff]
        have := norm_sub_norm_le w a
        linarith
      exact deriv_le_of_area (by linarith) hη (hd.mono fun w hw => (h1 hw).1)
        (fun w hw => hb w (h1 hw).1) ((measure_mono (image_mono h1)).trans_lt hv)
    intro z hz
    have h1 := (convex_closedBall a (ρ / 16)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hd.differentiableAt (isOpen_ball.mem_nhds
        (hin (3 * ρ / 4) le_rfl (closedBall_subset_ball (by linarith) hw)))) hder
      (mem_closedBall_self (by linarith)) hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine h1.trans ?_
    nlinarith [norm_nonneg (z - a)]
  have hbig : ∀ z ∈ ball a (3 * ρ / 4), ‖ψ z - ψ a‖ ≤ 8 := fun z hz => by
    have h1 := hb z (hin _ le_rfl hz)
    have h2 := hb a (hin _ le_rfl (mem_ball_self (by linarith)))
    linarith [norm_sub_le (ψ z) (ψ a)]
  have key : ∀ w ∈ ball ξ (ρ / 16), ‖ψ w - ψ a‖ ≤ ε / 2 := by
    intro w hw
    have hwa : ‖w - a‖ < 5 * ρ / 16 := by
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_sub_le_norm_sub_add_norm_sub w ξ a
      rw [norm_sub_rev ξ a, haξ] at this
      linarith
    rcases le_or_gt ‖w - a‖ (ρ / 16) with h | h
    · exact (hsmall w (by rwa [mem_closedBall, dist_eq_norm])).trans hηε
    have hw0 : w - a ≠ 0 := norm_pos_iff.1 ((by linarith : 0 < ρ / 16).trans h)
    set f : ℂ → ℂ := fun s => ψ (a + Complex.exp s) - ψ a
    have hexp : ∀ s : ℂ, s.re ≤ u → a + Complex.exp s ∈ ball a (3 * ρ / 4) := fun s hs => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      calc Real.exp s.re ≤ Real.exp u := Real.exp_le_exp.2 hs
        _ = 5 * ρ / 8 := Real.exp_log (by linarith)
        _ < _ := by linarith
    have hfd : ∀ s : ℂ, s.re ≤ u → DifferentiableAt ℂ f s := fun s hs => by
      have h1 := hd.differentiableAt (isOpen_ball.mem_nhds (hin _ le_rfl (hexp s hs)))
      exact (h1.comp s (by fun_prop)).sub_const _
    have hs0 : a + Complex.exp (Complex.log (w - a)) = w := by
      rw [Complex.exp_log hw0]; ring
    have hre : (Complex.log (w - a)).re = Real.log ‖w - a‖ := Complex.log_re _
    have hl1 : l ≤ Real.log ‖w - a‖ := Real.log_le_log (by linarith) h.le
    have hl2 : Real.log ‖w - a‖ ≤ m := Real.log_le_log (by linarith) hwa.le
    have h1 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := f)
      (z := Complex.log (w - a)) (a := η) (b := 8) hlu
      (by
        show (Complex.log (w - a)).re ∈ Icc l u
        rw [hre]; exact ⟨hl1, by linarith⟩)
      (by
        refine DifferentiableOn.diffContOnCl fun s hs => (hfd s ?_).differentiableWithinAt
        have : closure (Complex.re ⁻¹' Ioo l u) ⊆ Complex.re ⁻¹' Icc l u :=
          closure_minimal (preimage_mono Ioo_subset_Icc_self)
            (isClosed_Icc.preimage Complex.continuous_re)
        exact (this hs).2)
      (by
        refine ⟨8, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact hbig _ (hexp s hs.2))
      (fun s hs => by
        refine hsmall _ ?_
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp,
          show s.re = l from hs, Real.exp_log (by linarith)])
      (fun s hs => hbig _ (hexp s (le_of_eq hs)))
    rw [hre] at h1
    have h2 : f (Complex.log (w - a)) = ψ w - ψ a := by simp only [f, hs0]
    rw [h2] at h1
    set T := (Real.log ‖w - a‖ - l) / (u - l)
    have hul : 0 < u - l := by linarith
    have hT1 : T ≤ 1 := by rw [div_le_one hul]; linarith
    have hT : θ ≤ 1 - T := by
      have : 1 - T = (u - Real.log ‖w - a‖) / (u - l) := by simp only [T]; field_simp; ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hul.le
    calc _ ≤ η ^ (1 - T) * (8 : ℝ) ^ T := h1
      _ ≤ η ^ θ * (8 : ℝ) ^ (1 : ℝ) := by
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hη hη1 hT)
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hT1) (by positivity) (by positivity)
      _ ≤ ε / 2 := by rw [Real.rpow_one]; exact hηθ
  intro w hw w' hw'
  have h1 := key w hw
  have h2 := key w' hw'
  have h3 := norm_sub_le_norm_sub_add_norm_sub (ψ w) (ψ a) (ψ w')
  rw [norm_sub_rev (ψ a)] at h3
  linarith

/-- If a parameter is large, all its multipliers are large. -/
theorem norm_le_four {c y : ℂ} {P : ℕ} (hP : 0 < P) (hfix : orbit c P y = y)
    (hl : ‖deriv (orbit c P) y‖ < 2) : ‖c‖ ≤ 4 := by
  by_contra hcon
  push Not at hcon
  set s := Real.sqrt ‖c‖ with hs
  have hs2 : s ^ 2 = ‖c‖ := Real.sq_sqrt (norm_nonneg _)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : 2 < s := by nlinarith
  have hb : ∀ n, ‖orbit c n y‖ ≤ 1 + s := fun n => by
    refine norm_periodic_le hP ?_ hs0 hs2.ge
    rw [← orbit_add', add_comm, orbit_add', hfix]
  have hlow : ∀ n, 1 ≤ ‖orbit c n y‖ := by
    intro n
    have h1 := hb (n + 1)
    have h2 : ‖c‖ ≤ ‖orbit c n y‖ ^ 2 + (1 + s) := by
      have h3 := norm_sub_le (orbit c n y ^ 2 + c) (orbit c n y ^ 2)
      rw [add_sub_cancel_left, norm_pow] at h3
      have h4 : ‖orbit c n y ^ 2 + c‖ ≤ 1 + s := h1
      linarith
    by_contra h5
    push Not at h5
    have : ‖orbit c n y‖ ^ 2 < 1 := by nlinarith [norm_nonneg (orbit c n y)]
    nlinarith
  have hd : ∀ n, 2 ^ n ≤ ‖deriv (orbit c n) y‖ := by
    intro n
    induction n with
    | zero => rw [show orbit c 0 = id from rfl, deriv_id, norm_one, pow_zero]
    | succ n ih =>
      rw [deriv_orbit_succ, norm_mul, norm_mul, Complex.norm_ofNat, pow_succ, mul_comm]
      have := hlow n
      have h0 : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith
  have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hP
  linarith [hd P]

/-- An attracting cycle forces the parameter to be small. -/
theorem norm_le_three_of_attracting {c y : ℂ} {P : ℕ} (hP : 0 < P) (hfix : orbit c P y = y)
    (hl : ‖deriv (orbit c P) y‖ < 1) : ‖c‖ ≤ 3 := by
  by_contra hcon
  push Not at hcon
  set s := Real.sqrt ‖c‖ with hs
  have hs2 : s ^ 2 = ‖c‖ := Real.sq_sqrt (norm_nonneg _)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : 1.7 < s := by nlinarith
  have hb : ∀ n, ‖orbit c n y‖ ≤ 1 + s := fun n => by
    refine norm_periodic_le hP ?_ hs0 hs2.ge
    rw [← orbit_add', add_comm, orbit_add', hfix]
  have hlow : ∀ n, 1 / 2 ≤ ‖orbit c n y‖ := by
    intro n
    have h1 := hb (n + 1)
    have h2 : ‖c‖ ≤ ‖orbit c n y‖ ^ 2 + (1 + s) := by
      have h3 := norm_sub_le (orbit c n y ^ 2 + c) (orbit c n y ^ 2)
      rw [add_sub_cancel_left, norm_pow] at h3
      have h4 : ‖orbit c n y ^ 2 + c‖ ≤ 1 + s := h1
      linarith
    by_contra h5
    push Not at h5
    have : ‖orbit c n y‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (orbit c n y)]
    nlinarith
  have hd : ∀ n, 1 ≤ ‖deriv (orbit c n) y‖ := by
    intro n
    induction n with
    | zero => rw [show orbit c 0 = id from rfl, deriv_id, norm_one]
    | succ n ih =>
      rw [deriv_orbit_succ, norm_mul, norm_mul, Complex.norm_ofNat]
      have := hlow n
      nlinarith
  linarith [hd P]

/-- The parameters whose attracting cycle has smallest return time `P`. -/
def AttrExact (P : ℕ) : Set ℂ := Attr P \ ⋃ d ∈ Ioo 0 P, Attr d

theorem mem_attrExact {P : ℕ} (hP : 0 < P) {c y : ℂ} (hy : Exact P c y)
    (hl : ‖deriv (orbit c P) y‖ < 1) : c ∈ AttrExact P := by
  have hc := norm_le_three_of_attracting hP hy.1 hl
  have hcb := mem_bounded_of_attracting hc hP hy.1 hl
  refine ⟨⟨by linarith [norm_le_two_of_bounded hcb], y, hy.1, hl⟩, fun hU => ?_⟩
  obtain ⟨d, ⟨hd, hdP⟩, -, z, hz, hzl⟩ := mem_iUnion₂.1 hU
  have hN : 0 < P * d := Nat.mul_pos hP hd
  have f1 : orbit c (P * d) y = y := orbit_mul_of_fixed hy.1 d
  have f2 : orbit c (P * d) z = z := by rw [mul_comm]; exact orbit_mul_of_fixed hz P
  have l1 : ‖deriv (orbit c (P * d)) y‖ < 1 := by
    rw [deriv_orbit_mul_of_fixed hy.1, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hl hd.ne'
  have l2 : ‖deriv (orbit c (P * d)) z‖ < 1 := by
    rw [mul_comm, deriv_orbit_mul_of_fixed hz, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hzl hP.ne'
  have key : ∀ y y' : ℂ, ∀ i i' : ℕ, i ≤ i' →
      Tendsto (fun j => orbit c (P * d * j) (orbit c i 0)) atTop (𝓝 y) →
      Tendsto (fun j => orbit c (P * d * j) (orbit c i' 0)) atTop (𝓝 y') → y' = orbit c (i' - i) y := by
    intro y y' i i' hii h1 h2
    refine tendsto_nhds_unique h2 ?_
    refine (((differentiable_orbit c (i' - i)).continuous.tendsto y).comp h1).congr fun j => ?_
    change orbit c (i' - i) (orbit c (P * d * j) (orbit c i 0)) = _
    rw [← orbit_add', ← orbit_add', ← orbit_add']; congr 1; omega
  obtain ⟨i, hi⟩ := critical_tendsto hc hN f1 l1
  obtain ⟨i', hi'⟩ := critical_tendsto hc hN f2 l2
  refine hy.2 d hd hdP ?_
  rcases le_total i i' with h | h
  · set k := i' - i with hk
    have h1 : z = orbit c k y := key y z i i' h hi hi'
    have h2 : k ≤ P * k := Nat.le_mul_of_pos_left _ hP
    have h3 : orbit c (P * k - k) z = y := by
      rw [h1, ← orbit_add', Nat.sub_add_cancel h2, orbit_mul_of_fixed hy.1]
    rw [← h3, ← orbit_add', add_comm, orbit_add', hz]
  · have h1 : y = orbit c (i - i') z := key z y i' i h hi' hi
    rw [h1, ← orbit_add', add_comm, orbit_add', hz]

theorem finite_large_attrExact {κ : ℝ} (hκ : 0 < κ) :
    {P | ENNReal.ofReal κ ≤ volume (AttrExact P)}.Finite := by
  refine Measure.finite_const_le_meas_of_disjoint_iUnion volume (ENNReal.ofReal_pos.2 hκ)
    (fun P => (isOpen_attr P).measurableSet.diff
      ((isOpen_biUnion fun d _ => isOpen_attr d).measurableSet)) ?_ ?_
  · intro P P' hne
    refine disjoint_left.2 fun c hc hc' => ?_
    have h0 : ∀ {Q}, c ∈ Attr Q → 0 < Q := by
      intro Q hQ
      rcases Nat.eq_zero_or_pos Q with rfl | h
      · obtain ⟨-, z, -, hz⟩ := hQ
        rw [show orbit c 0 = id from rfl, deriv_id, norm_one] at hz
        exact absurd hz (lt_irrefl _)
      · exact h
    rcases lt_or_gt_of_ne hne with h | h
    · exact hc'.2 (mem_iUnion₂.2 ⟨P, ⟨h0 hc.1, h⟩, hc.1⟩)
    · exact hc.2 (mem_iUnion₂.2 ⟨P', ⟨h0 hc'.1, h⟩, hc'.1⟩)
  · refine ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : ℂ)) (r := 3)).ne (measure_mono ?_)
    refine iUnion_subset fun P c hc => ?_
    rw [mem_ball_zero_iff]; exact hc.1.1

/-- **The estimate that is assumed.**  For all periods at once, the multiplier of a cycle does not
stall while it is outside the unit circle by less than `ρ` and stays at distance `δ` from one.  The
margin `ρ` does not depend on the period.  On and inside the unit circle this is proved
(`multiplier_transverse_closed`). -/
def Margin (δ ρ : ℝ) : Prop :=
  ∀ P, 0 < P → ∀ (c : ℂ) (ζ : ℂ → ℂ) (d : ℂ), AnalyticAt ℂ ζ c →
    (∀ᶠ w in 𝓝 c, orbit w P (ζ w) = ζ w) → Exact P c (ζ c) →
      1 < ‖mult P (c, ζ c)‖ → ‖mult P (c, ζ c)‖ < 1 + ρ → δ ≤ ‖mult P (c, ζ c) - 1‖ →
        HasDerivAt (fun w => mult P (w, ζ w)) d c → d ≠ 0

theorem Margin.noStall {δ ρ : ℝ} (hδ : 0 < δ) (h : Margin δ ρ) {P : ℕ} (hP : 0 < P) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) (hfar : δ + ρ ≤ ‖ξ - 1‖) : NoStall P ξ ρ := by
  intro c ζ d h1 h2 h3 h4 h5
  have k1 : ‖mult P (c, ζ c)‖ < 1 + ρ := by
    have := norm_sub_norm_le (mult P (c, ζ c)) ξ; linarith
  have k2 : δ ≤ ‖mult P (c, ζ c) - 1‖ := by
    have h7 := norm_sub_le_norm_sub_add_norm_sub ξ (mult P (c, ζ c)) 1
    rw [norm_sub_rev ξ (mult P (c, ζ c))] at h7; linarith
  rcases le_or_gt ‖mult P (c, ζ c)‖ 1 with h6 | h6
  · refine multiplier_transverse_closed hP h1 h2 h3.2 h6 (fun e => ?_) h5
    have : mult P (c, ζ c) = 1 := e
    rw [this, sub_self, norm_zero] at k2; linarith
  · exact h P hP c ζ d h1 h2 h3 h6 k1 k2 h5

/-- **Shrinking, under the assumed estimate.**  For large periods `P`, a connected set of cycles of
exact period `P` with multipliers close to one point of the unit circle has parameters that are close
to each other. -/
theorem Margin.shrink {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (h : Margin δ ρ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ P ≥ N, 0 < P → ∀ ξ : ℂ, ‖ξ‖ = 1 → δ + ρ ≤ ‖ξ - 1‖ →
      ∀ S : Set (ℂ × ℂ), IsConnected S →
      (∀ v ∈ S, Exact P v.1 v.2 ∧ mult P v ∈ Metric.ball ξ (ρ / 16)) →
      ∀ v ∈ S, ∀ v' ∈ S, ‖v.1 - v'.1‖ ≤ ε := by
  obtain ⟨κ, hκ, hsmall⟩ := nearly_constant hρ hρ1 hε
  obtain ⟨N, hN⟩ := (finite_large_attrExact hκ).bddAbove
  refine ⟨N + 1, fun P hPN hP ξ hξ hfar S hS hex c hc c' hc' => ?_⟩
  have hsub : Metric.ball ξ (ρ / 16) ⊆ Metric.ball ξ ρ := Metric.ball_subset_ball (by linarith)
  obtain ⟨ψ, η, d1, d2, d3⟩ := (h.noStall hδ hP hξ hfar).exists_chart hP (by linarith)
    (by linarith) hS fun c hc => ⟨(hex c hc).1, hsub (hex c hc).2⟩
  have := hsmall ξ hξ ψ d1 (fun v hv => ?_) ?_ _ (hex c hc).2 _ (hex c' hc').2
  · rwa [d3 c hc, d3 c' hc'] at this
  · refine norm_le_four hP (d2 v hv).1.1 ?_
    rw [show deriv (orbit (ψ v) P) (η v) = v from (d2 v hv).2]
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have := norm_sub_norm_le v ξ
    linarith
  · refine (measure_mono ?_).trans_lt (not_le.1 fun hle => ?_ : volume (AttrExact P) < _)
    · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
      exact mem_attrExact hP (d2 v hv).1 (by
        rw [show deriv (orbit (ψ v) P) (η v) = v from (d2 v hv).2]
        exact mem_ball_zero_iff.1 hv1)
    · have := hN hle
      omega

/-- In a compact space, components are open if finitely many points meet every open and closed set. -/
theorem isOpen_component {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {B : Set X}
    (hB : B.Finite) (h : ∀ V : Set X, IsClopen V → V.Nonempty → (V ∩ B).Nonempty) (x : X) :
    IsOpen (connectedComponent x) := by
  classical
  have hmeet : ∀ z : X, ∃ b ∈ B, b ∈ connectedComponent z := by
    intro z
    by_contra hcon
    push Not at hcon
    have h1 : ∀ b ∈ B, ∃ V : Set X, IsClopen V ∧ z ∈ V ∧ b ∉ V := by
      intro b hb
      have h2 := hcon b hb
      rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at h2
      push Not at h2
      obtain ⟨⟨V, hV, hzV⟩, hbV⟩ := h2
      exact ⟨V, hV, hzV, hbV⟩
    choose! V hV hzV hbV using h1
    have h3 : IsClopen (⋂ b ∈ B, V b) := hB.isClopen_biInter hV
    obtain ⟨b, hb1, hb2⟩ := h _ h3 ⟨z, mem_iInter₂.2 hzV⟩
    exact hbV b hb2 (mem_iInter₂.1 hb1 b hb2)
  have h1 : connectedComponent x = (⋃ b ∈ B \ connectedComponent x, connectedComponent b)ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro hz b hb hbz
      refine hb.2 ?_
      rw [connectedComponent_eq hz, ← connectedComponent_eq hbz]; exact mem_connectedComponent
    · intro hz
      obtain ⟨b, hb, hbz⟩ := hmeet z
      have h2 := connectedComponent_eq hbz
      by_cases h3 : b ∈ connectedComponent x
      · rw [connectedComponent_eq h3, ← h2]; exact mem_connectedComponent
      · exact absurd (by rw [← h2]; exact mem_connectedComponent) (hz b ⟨hb, h3⟩)
  rw [h1]
  exact ((hB.subset sdiff_subset).isClosed_biUnion
    fun b _ => isClosed_connectedComponent).isOpen_compl

/-- The repelling cycles of exact period `P` over the Mandelbrot set that are attached to `ω`. -/
def attachedCurve (P : ℕ) (ω : ℂ) : Set (ℂ × ℂ) :=
  {v | v.1 ∈ bounded ∧ Exact P v.1 v.2 ∧ 1 < ‖mult P v‖ ∧ ∃ q, Rooted P q v.1 v.2 ω}

section

variable {P : ℕ} {ω : ℂ} (hP : 0 < P)

include hP

theorem attachedCurve.near (h6 : 6 * P ≤ orderOf ω) {v : ℂ × ℂ} (hv : v ∈ attachedCurve P ω) :
    ‖mult P v - ω‖ ≤ 12 * P / orderOf ω := by
  obtain ⟨hb, hex, -, q, hq⟩ := hv
  obtain ⟨h1, h2, h3⟩ := hq.near hb hP hex.1
  have h4 : orderOf ω ≤ q := Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one h2)
  refine (h3 (h6.trans h4)).trans ?_
  have : (0 : ℝ) < orderOf ω := by
    have : 0 < orderOf ω := by omega
    exact_mod_cast this
  gcongr

/-- Such cycles persist when the parameter moves in the Mandelbrot set. -/
theorem attachedCurve.persists {v : ℂ × ℂ} (hv : v ∈ attachedCurve P ω) {N : Set (ℂ × ℂ)}
    (hN : N ∈ 𝓝 v) : ∀ᶠ x in 𝓝[bounded] v.1, ∃ z, (x, z) ∈ N ∩ attachedCurve P ω := by
  obtain ⟨c, y⟩ := v
  obtain ⟨hb, hex, hl, q, hq⟩ := hv
  simp only at hb hex hq
  obtain ⟨ζ, k1, k2, k3, -⟩ := exists_motion hex.1 (fun h => by rw [h, norm_one] at hl; exact lt_irrefl _ hl)
  have hpair : ContinuousAt (fun w => (w, ζ w)) c := continuousAt_id.prodMk k2.continuousAt
  have h1 : ∀ᶠ w in 𝓝 c, (w, ζ w) ∈ N := hpair.eventually (by
    show N ∈ 𝓝 (c, ζ c)
    rw [k1]; exact hN)
  have h2 : ∀ᶠ w in 𝓝 c, 1 < ‖mult P (w, ζ w)‖ :=
    ((analyticAt_mult (P := P) k2).continuousAt.norm).eventually (lt_mem_nhds (by
      show 1 < ‖mult P (c, ζ c)‖
      rw [k1]; exact hl))
  have h3 : ∀ᶠ w in 𝓝 c, ∀ i ∈ Finset.Ioo 0 P, orbit w i (ζ w) ≠ ζ w := by
    rw [Finset.eventually_all]
    intro i hi
    have h5 : ContinuousAt (fun w => orbit w i (ζ w)) c :=
      (continuous_orbit₂ i).continuousAt.comp (f := fun w => (w, ζ w)) hpair
    refine (h5.ne_iff_eventually_ne k2.continuousAt).1 ?_
    rw [k1]
    exact hex.2 i (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2
  have h4 := Rooted.eventually (P := P) (q := q) (ω := ω) (ζ := ζ) hb hP k3.self_of_nhds
    (by rw [k1]; exact hl) k2.continuousAt (nhdsWithin_le_nhds k3) (by rw [k1]; exact hq)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    nhdsWithin_le_nhds k3, h4, self_mem_nhdsWithin] with w a1 a2 a3 a4 a5 a6
  exact ⟨ζ w, a1, a6, ⟨a4, fun i i1 i2 => a3 i (Finset.mem_Ioo.2 ⟨i1, i2⟩)⟩, a2, q, a5⟩

/-- A limit of such cycles that is still repelling is again of this kind. -/
theorem attachedCurve.of_closure {v : ℂ × ℂ} (hv : v ∈ closure (attachedCurve P ω))
    (hex : Exact P v.1 v.2) (hl : 1 < ‖mult P v‖) : v ∈ attachedCurve P ω := by
  obtain ⟨c, y⟩ := v
  simp only at hex
  have hb : c ∈ bounded := by
    have h1 : IsClosed {x : ℂ × ℂ | x.1 ∈ bounded} := bounded_isClosed.preimage continuous_fst
    have h2 : closure (attachedCurve P ω) ⊆ {x : ℂ × ℂ | x.1 ∈ bounded} :=
      closure_minimal (fun x hx => hx.1) h1
    have h3 : ((c, y) : ℂ × ℂ) ∈ {x : ℂ × ℂ | x.1 ∈ bounded} := h2 hv
    rwa [mem_setOf_eq] at h3
  have hne : mult P (c, y) ≠ 1 := fun h => by rw [h, norm_one] at hl; exact lt_irrefl _ hl
  obtain ⟨ζ, k1, k2, k3, k4⟩ := exists_motion hex.1 hne
  obtain ⟨q, ω', hq⟩ := exists_rooted hb hP hex.1 hl
  have h4 := Rooted.eventually (P := P) (q := q) (ω := ω') (ζ := ζ) hb hP k3.self_of_nhds
    (by rw [k1]; exact hl) k2.continuousAt (nhdsWithin_le_nhds k3) (by rw [k1]; exact hq)
  rw [eventually_nhdsWithin_iff] at h4
  have h5 : ∀ᶠ x : ℂ × ℂ in 𝓝 (c, y), x.1 ∈ bounded → Rooted P q x.1 (ζ x.1) ω' :=
    (continuous_fst.continuousAt (x := (c, y))).eventually h4
  obtain ⟨x, ⟨a1, a2, a3, q', a4⟩, a5, a6⟩ :=
    ((mem_closure_iff_frequently.1 hv).and_eventually (h5.and k4)).exists
  have e := a6.1 a2.1
  have h6 := a5 a1
  rw [e] at h6
  have := h6.unique a1 hP a2.1 a3 a4
  subst this
  exact ⟨hb, hex, hl, q, hq⟩

/-- At the limits that are not repelling the multiplier is equal to `ω`. -/
theorem attachedCurve.mult_eq {v : ℂ × ℂ} (hv : v ∈ closure (attachedCurve P ω))
    (hl : ‖mult P v‖ ≤ 1) : mult P v = ω := by
  set C : ℝ := 2 * Real.pi * P * Real.log 2
  have key : ∀ x ∈ attachedCurve P ω, ∃ r : ℂ, mult P x = ω * Complex.exp r ∧
      ‖r‖ ^ 2 ≤ C * Real.log ‖mult P x‖ := by
    rintro x ⟨hb, hex, hl, q, hq⟩
    exact hq.near_circle hb hP hex.1 hl
  choose! r h1 h2 using key
  haveI : (𝓝[attachedCurve P ω] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have hm : Tendsto (mult P) (𝓝[attachedCurve P ω] v) (𝓝 (mult P v)) :=
    ((continuous_mult P).tendsto v).mono_left nhdsWithin_le_nhds
  have hge : 1 ≤ ‖mult P v‖ := ge_of_tendsto hm.norm (by
    filter_upwards [self_mem_nhdsWithin] with x hx using hx.2.2.1.le)
  have h1' : ‖mult P v‖ = 1 := le_antisymm hl hge
  have hr2 : Tendsto (fun x => ‖r x‖ ^ 2) (𝓝[attachedCurve P ω] v) (𝓝 0) := by
    have h3 : Tendsto (fun x => C * Real.log ‖mult P x‖) (𝓝[attachedCurve P ω] v)
        (𝓝 (C * Real.log ‖mult P v‖)) :=
      (hm.norm.log (by rw [h1']; exact one_ne_zero)).const_mul C
    rw [h1', Real.log_one, mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ h3
    filter_upwards [self_mem_nhdsWithin] with x hx using h2 x hx
  have hr : Tendsto r (𝓝[attachedCurve P ω] v) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := hr2.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h3
  have h4 : Tendsto (fun x => ω * Complex.exp (r x)) (𝓝[attachedCurve P ω] v) (𝓝 (ω * Complex.exp 0)) :=
    ((Complex.continuous_exp.tendsto 0).comp hr).const_mul ω
  rw [Complex.exp_zero, mul_one] at h4
  refine tendsto_nhds_unique hm (h4.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx using (h1 x hx).symm

/-- At the parameter zero no cycle has a multiplier with modulus in `(1, 3 / 2]`. -/
theorem no_cycle_at_zero {z : ℂ} (hz : orbit 0 P z = z) (h1 : 1 < ‖mult P (0, z)‖)
    (h2 : ‖mult P (0, z)‖ ≤ 3 / 2) : False := by
  have hn : ∀ i, ‖orbit 0 i z‖ = ‖z‖ ^ 2 ^ i := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_one]; rfl
    | succ i ih =>
      show ‖orbit 0 i z ^ 2 + 0‖ = _
      rw [add_zero, norm_pow, ih, ← pow_mul, pow_succ]
  have hm : ‖mult P (0, z)‖ = ∏ i ∈ Finset.range P, 2 * ‖z‖ ^ 2 ^ i := by
    rw [mult, deriv_orbit_eq_prod, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_two, hn]
  have hP2 : 1 < 2 ^ P := Nat.one_lt_two_pow hP.ne'
  have h3 : ‖z‖ ^ 2 ^ P = ‖z‖ := by rw [← hn, hz]
  have h4 : ‖z‖ = 1 := by
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · exfalso
      rcases (norm_nonneg z).eq_or_lt with h0 | h0
      · rw [hm, ← h0, Finset.prod_eq_zero (Finset.mem_range.2 hP) (by simp)] at h1
        linarith
      · have := pow_lt_pow_right_of_lt_one₀ h0 h hP2
        rw [pow_one, h3] at this; exact lt_irrefl _ this
    · exact h
    · exfalso
      have := pow_lt_pow_right₀ h hP2
      rw [pow_one, h3] at this; exact lt_irrefl _ this
  rw [hm, h4] at h2
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_range] at h2
  have : (2 : ℝ) ^ 1 ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hP
  linarith

theorem finite_exceptional (hω : ‖ω‖ = 1) :
    {v : ℂ × ℂ | orbit v.1 P v.2 = v.2 ∧ mult P v = ω}.Finite := by
  have h0 : multiplierPoly P ω ≠ 0 := by
    intro h
    have := one_le_eval_multiplierPoly_zero hP hω
    rw [h, Polynomial.eval_zero, norm_zero] at this; linarith
  have h1 : ∀ c, {z : ℂ | orbit c P z = z}.Finite := by
    intro c
    obtain ⟨s, -, h2, -⟩ := eval_multiplierPoly hP ω c
    refine s.toFinset.finite_toSet.subset fun z hz => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, h2]; exact hz
  refine ((multiplierPoly P ω).roots.toFinset.finite_toSet.biUnion
    fun c _ => (h1 c).image fun z => (c, z)).subset ?_
  rintro ⟨c, z⟩ ⟨h2, h3⟩
  refine mem_iUnion₂.2 ⟨c, ?_, z, h2, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def]
  obtain ⟨s, -, h4, h5⟩ := eval_multiplierPoly hP ω c
  rw [h5]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, (h4 z).2 h2, ?_⟩)
  exact sub_eq_zero.2 h3

/-- **The cycles attached to a root of unity form connected families over neighborhoods.**  Around
each of them there is a connected set of limits of such cycles whose parameters fill a neighborhood in
the Mandelbrot set. -/
theorem attachedCurve.exists_connected (hω : ‖ω‖ = 1) (h6 : 24 * P ≤ orderOf ω)
    (hfar : (12 * P / orderOf ω : ℝ) < ‖ω - 1‖) {v : ℂ × ℂ} (hv : v ∈ attachedCurve P ω) :
    ∃ S : Set (ℂ × ℂ), v ∈ S ∧ IsConnected S ∧
      (∀ x ∈ S, x.1 ∈ bounded ∧ Exact P x.1 x.2 ∧ ‖mult P x - ω‖ ≤ 12 * P / orderOf ω) ∧
      ∀ᶠ x in 𝓝[bounded] v.1, x ∈ Prod.fst '' S := by
  set D := attachedCurve P ω with hD
  set r : ℝ := 12 * P / orderOf ω with hr
  have hr2 : r ≤ 1 / 2 := by
    have h1 : (24 * P : ℝ) ≤ orderOf ω := by exact_mod_cast h6
    have h2 : (0 : ℝ) < P := by exact_mod_cast hP
    rw [hr, div_le_iff₀ (by linarith)]; linarith
  have hsub : closure D ⊆ curve P ω r := closure_minimal
    (fun x hx => ⟨hx.2.1, attachedCurve.near hP (by omega) hx⟩) (isClosed_curve hfar)
  have hsubb : closure D ⊆ {x : ℂ × ℂ | x.1 ∈ bounded} :=
    closure_minimal (fun x hx => hx.1) (bounded_isClosed.preimage continuous_fst)
  have hcomp : IsCompact (closure D) := (isCompact_curve hP hfar (by rw [hω]; linarith)).of_isClosed_subset
    isClosed_closure hsub
  haveI : CompactSpace (closure D) := isCompact_iff_compactSpace.1 hcomp
  set B : Set (closure D) := {x | (x : ℂ × ℂ) ∉ D} with hBdef
  have hB : B.Finite := by
    refine ((finite_exceptional hP hω).preimage Subtype.val_injective.injOn).subset fun x hx => ?_
    have h1 := hsub x.2
    refine ⟨h1.1.1, attachedCurve.mult_eq hP x.2 (not_lt.1 fun h => hx ?_)⟩
    exact attachedCurve.of_closure hP x.2 h1.1 h
  have hopen : ∀ V : Set (closure D), IsOpen V → ∀ x ∈ V, (x : ℂ × ℂ) ∈ D →
      ∀ᶠ c in 𝓝[bounded] (x : ℂ × ℂ).1, ∃ y ∈ V, (y : ℂ × ℂ).1 = c := by
    intro V hV x hx hxD
    obtain ⟨N, hN, hNV⟩ := (mem_nhds_subtype _ _ _).1 (hV.mem_nhds hx)
    filter_upwards [attachedCurve.persists hP hxD hN] with c hc
    obtain ⟨z, h1, h2⟩ := hc
    exact ⟨⟨(c, z), subset_closure h2⟩, hNV h1, rfl⟩
  have hclopen : ∀ V : Set (closure D), IsClopen V → V.Nonempty → (V ∩ B).Nonempty := by
    intro V hV hne
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hVD : ∀ x ∈ V, (x : ℂ × ℂ) ∈ D := fun x hx => by
      by_contra h
      have : x ∈ V ∩ B := ⟨hx, h⟩
      rw [hcon] at this; exact this
    set A : Set ℂ := (fun x : closure D => (x : ℂ × ℂ).1) '' V with hA
    have hAc : IsClosed A := (hV.isClosed.isCompact.image
      (continuous_fst.comp continuous_subtype_val)).isClosed
    haveI : PreconnectedSpace bounded := by
      have h1 := MandelbrotConnected.mandelbrot_isConnected.isPreconnected
      rw [QuadraticTwinMLC.mandelbrot_eq_zero_escape] at h1
      exact isPreconnected_iff_preconnectedSpace.1 h1
    have hA' : IsClopen (Subtype.val ⁻¹' A : Set bounded) := by
      refine ⟨hAc.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 ?_⟩
      rintro c ⟨x, hx, hxc⟩
      have h1 := hopen V hV.isOpen x hx (hVD x hx)
      simp only at hxc
      rw [hxc, nhdsWithin_eq_map_subtype_coe c.2, eventually_map] at h1
      filter_upwards [h1] with c' hc'
      obtain ⟨y, hy, hy'⟩ := hc'
      exact ⟨y, hy, hy'⟩
    have hAne : (Subtype.val ⁻¹' A : Set bounded).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨⟨(x : ℂ × ℂ).1, hsubb x.2⟩, x, hx, rfl⟩
    have h0 : (0 : ℂ) ∈ bounded := by
      have h1 := mem_bounded ⟨0, zero_mem_mandelbrot⟩
      exact h1
    have h1 : (⟨0, h0⟩ : bounded) ∈ (Subtype.val ⁻¹' A : Set bounded) := by
      rw [hA'.eq_univ hAne]; trivial
    obtain ⟨x, hx, hx0⟩ := h1
    have h2 := hVD x hx
    have h3 := attachedCurve.near hP (by omega) h2
    obtain ⟨⟨c, z⟩, hxm⟩ := x
    simp only at hx0 h2 h3
    subst hx0
    refine no_cycle_at_zero hP h2.2.1.1 h2.2.2.1 ?_
    have := norm_sub_norm_le (mult P (0, z)) ω
    rw [hω] at this
    linarith
  set v' : closure D := ⟨v, subset_closure hv⟩
  have hK := isOpen_component hB hclopen v'
  refine ⟨Subtype.val '' connectedComponent v', ⟨v', mem_connectedComponent, rfl⟩,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact ⟨hsubb x.2, hsub x.2⟩
  · filter_upwards [hopen _ hK v' mem_connectedComponent hv] with c hc
    obtain ⟨y, hy, hy'⟩ := hc
    exact ⟨y, ⟨y, hy, rfl⟩, hy'⟩

end

/-- `c` has satellite steps of ratio at least `C` times the period, for arbitrarily large periods,
with multipliers that stay away from one: a repelling cycle of exact period `P` that is attached to a
root of unity of order at least `C * P`. -/
def LinearSatellite (δ C : ℝ) (c : ℂ) : Prop :=
  ∀ N : ℕ, ∃ (P q : ℕ) (ω y : ℂ), N ≤ P ∧ 0 < P ∧ Exact P c y ∧ 1 < ‖deriv (orbit c P) y‖ ∧
    Rooted P q c y ω ∧ δ ≤ ‖ω - 1‖ ∧ C * P ≤ orderOf ω

/-- **Conditional.**  Under the estimate `Margin δ ρ`, the Mandelbrot set has small connected
neighborhoods at every parameter with infinitely many satellite steps whose ratio is at least a
constant times the period. -/
theorem shrinking_connected_nhds_of_margin {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : Margin δ ρ) (c : QuadraticTwinMLC.mandelbrot) (hc : LinearSatellite (δ + ρ) (200 / ρ) c) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot, (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧ Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  refine CutpointSeparation.exists_shrinking_connected_nhds fun W hW => ?_
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨N, hN⟩ := hU.shrink hδ hρ hρ1 (half_pos hε)
  obtain ⟨P, q, ω, y, hNP, hP, hex, hl, hq, hfar, hbig⟩ := hc N
  have hcb := mem_bounded c
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hq0 : (0 : ℝ) < orderOf ω := lt_of_lt_of_le (by positivity) hbig
  have hrb : (12 * P / orderOf ω : ℝ) < ρ / 16 := by
    rw [div_lt_iff₀ hq0]
    have h1 := mul_le_mul_of_nonneg_right hbig hρ.le
    have h2 : 200 / ρ * P * ρ = 200 * P := by field_simp
    rw [h2] at h1; linarith
  have h24 : 24 * P ≤ orderOf ω := by
    have h1 : (24 : ℝ) ≤ 200 / ρ := by rw [le_div_iff₀ hρ]; linarith
    have : (24 * P : ℝ) ≤ orderOf ω := (mul_le_mul_of_nonneg_right h1 hP0.le).trans hbig
    exact_mod_cast this
  have hω : ‖ω‖ = 1 := by
    obtain ⟨h1, h2, -⟩ := hq.near hcb hP hex.1
    exact Complex.norm_eq_one_of_pow_eq_one h2 h1.ne'
  obtain ⟨S, hvS, hS, hSex, hSn⟩ := attachedCurve.exists_connected hP hω h24
    (by linarith) (v := ((c : ℂ), y)) ⟨hcb, hex, hl, q, hq⟩
  have hdiam := hN P hNP hP ω hω hfar S hS fun x hx => ⟨(hSex x hx).2.1, by
    rw [Metric.mem_ball, dist_eq_norm]; exact (hSex x hx).2.2.trans_lt hrb⟩
  have himg : Subtype.val '' (Subtype.val ⁻¹' (Prod.fst '' S) : Set QuadraticTwinMLC.mandelbrot) =
      Prod.fst '' S := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    rw [hEq]; exact (hSex x hx).1
  have hconn : IsConnected (Subtype.val ⁻¹' (Prod.fst '' S) : Set QuadraticTwinMLC.mandelbrot) := by
    refine ⟨⟨c, (c, y), hvS, rfl⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact hS.isPreconnected.image _ continuous_fst.continuousOn
  refine ⟨Subtype.val ⁻¹' (Prod.fst '' S), ?_, hconn, ?_⟩
  · rw [← hEq, nhdsWithin_eq_map_subtype_coe c.2, eventually_map] at hSn
    exact hSn
  · rintro x ⟨v, hv, hvx⟩
    refine hεW ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, ← hvx]
    have := hdiam v hv _ hvS
    linarith

end Transversality
