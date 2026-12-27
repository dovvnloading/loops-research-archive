import AttractingParameters

/-!
# Fast satellite parameters exist

`FastSatellites` proves small connected neighborhoods at every parameter with the property
`FastSatellite`.  Here such parameters are constructed.

1. `exists_fast_near`: let a point fixed by `f_c^n` have as multiplier a root of unity of high order
   `r`.  Next to `c` there is a parameter of the Mandelbrot set with an attracting cycle, for which
   a ray of high exact period under `f^n` lands at the continuation of that point.
2. `Stage.next`: a stage is an open part of the Mandelbrot set, bounded by parameters with a
   multiplier one, around a parameter with an attracting cycle.  Every stage contains the closure of
   another one on which the satellite step is as fast as prescribed.
3. `exists_fastSatellite`: a point in a nested sequence of stages.  It has no attracting cycle, and
   the Mandelbrot set has small connected neighborhoods there.
-/

open Set Filter Topology QuadraticEscape
namespace AttractingParameters
open RayLanding JuliaExterior MandelbrotConnected PortraitRigidity FastSatellites

/-- The multiplier inequality at a point fixed by `f_c^P`, for a ray of exact period `q` under
`f_c^P`. -/
theorem satellite_inequality {c e y : ℂ} (hc : c ∈ bounded) {P q : ℕ} (hP : 0 < P)
    (hq : 0 < q) (hfix : orbit c P y = y) (he : ‖e‖ = 1) (hper : e ^ 2 ^ (P * q) = e)
    (hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ (P * i) ≠ e) (hy : Lands c e y) :
    ∃ β : ℂ, Complex.exp β = deriv (orbit c P) y ^ q ∧
      ‖β‖ ^ 2 ≤ 2 * Real.pi * P * Real.log 2 * β.re := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨i, β, -, h1, h2⟩ := multiplier_inequality hc (Nat.mul_pos hP hq)
    (e := fun i : Fin q => e ^ 2 ^ (P * (i : ℕ)))
    (fun i => by rw [norm_pow, he, one_pow]) (directions_injective_mul hper hmin)
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, hper])
    (fun i => by
      have := hy.iterate hc he (P * (i : ℕ))
      rwa [orbit_mul_of_fixed hfix] at this)
  rw [Fintype.card_fin] at h2
  rw [deriv_orbit_mul_of_fixed hfix] at h1
  refine ⟨β, h1, ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) hq0
  push_cast; ring

/-- **Next to a parameter where a multiplier is a root of unity of high order there are parameters
of the Mandelbrot set with an attracting cycle and a ray of high period.** -/
theorem exists_fast_near {n r : ℕ} (hn : 0 < n) (hr : 0 < r) {c' z' ζ : ℂ} (hc' : ‖c'‖ ≤ 2)
    (hfix : orbit c' n z' = z') (hd : deriv (orbit c' n) z' = ζ) (hprim : IsPrimitiveRoot ζ r)
    {Q : ℕ} (hQ : Q ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, ‖c - c'‖ < ε ∧ c ∈ Attr (n * r) ∧ ∃ (q : ℕ) (e y : ℂ), Q ≤ q ∧ 0 < q ∧ ‖e‖ = 1 ∧
      e ^ 2 ^ (n * q) = e ∧ (∀ i, 0 < i → i < q → e ^ 2 ^ (n * i) ≠ e) ∧ Lands c e y ∧
      orbit c n y = y ∧ 1 < ‖deriv (orbit c n) y‖ := by
  have hnr : 0 < n * r := Nat.mul_pos hn hr
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one hr.ne'
  set lam : ℝ → ℂ := fun u => ζ * Complex.exp u with hlam
  have hlamc : Continuous lam := by simp only [hlam]; fun_prop
  have hlam0 : Tendsto lam (𝓝[>] 0) (𝓝 ζ) := by
    have := hlamc.tendsto 0
    simp only [hlam, Complex.ofReal_zero, Complex.exp_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlamn : ∀ u, ‖lam u‖ = Real.exp u := fun u => by
    simp only [hlam]; rw [norm_mul, hζ1, one_mul, Complex.norm_exp, Complex.ofReal_re]
  -- a radius in which `c'` is the only tangent parameter
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ c, ‖c - c'‖ < δ → c ∈ tangent (n * r) → c = c' := by
    have hf : (tangent (n * r) \ {c'}).Finite := (tangent_finite hnr).subset sdiff_subset
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 hf.isClosed.isOpen_compl c' (fun h => h.2 rfl)
    refine ⟨δ, hδ0, fun c hc hcT => ?_⟩
    by_contra hne
    exact hδ (mem_ball_iff_norm.2 hc) ⟨hcT, hne⟩
  have h1 := hlam0.eventually (exists_near_multiplier hn hfix hd (x₁ := 0) (fun h => by
    have := one_le_eval_multiplierPoly_zero hn hζ1
    rw [h, norm_zero] at this; linarith) (show 0 < min (min δ ε) (1 / 2) by positivity))
  -- the multiplier is new
  have h2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ z, orbit c' n z = z → deriv (orbit c' n) z ≠ lam u := by
    have hf : ((fun z => deriv (orbit c' n) z) '' {z | orbit c' n z = z} \ {ζ}).Finite := by
      refine Set.Finite.subset (Set.Finite.image _ ?_) sdiff_subset
      refine (((fixedPoly n).map (Polynomial.evalRingHom c')).roots.toFinset.finite_toSet).subset
        fun z hz => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (mem_roots_fixedPoly hn _ _).2 hz
    have h3 := hlam0.eventually (hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    filter_upwards [h3, self_mem_nhdsWithin] with u hu hu0 z hz h
    refine hu ⟨⟨z, hz, h⟩, fun h' => ?_⟩
    have h4 := hlamn u
    rw [show lam u = ζ from h', hζ1] at h4
    have hu0' : (0 : ℝ) < u := hu0
    linarith [Real.one_lt_exp_iff.2 hu0']
  have h3 : ∀ᶠ u in 𝓝[>] (0 : ℝ), Real.exp (r * u) - 1 < 2 / 2 ^ (n * r) := by
    have : Tendsto (fun u : ℝ => Real.exp (r * u) - 1) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Continuous fun u : ℝ => Real.exp (r * u) - 1 := by fun_prop
      have h5 := h4.tendsto 0
      simp only [mul_zero, Real.exp_zero, sub_self] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const (by positivity)
  set K : ℝ := 2 * Real.pi * n * Real.log 2 * Q with hK
  have hK0 : 0 ≤ K := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    have := Real.pi_pos
    positivity
  have hKu : Tendsto (fun u : ℝ => K * u) (𝓝[>] 0) (𝓝 0) := by
    have h5 : Continuous fun u : ℝ => K * u := by fun_prop
    have := h5.tendsto 0
    simp only [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ q ∈ Finset.Ioo 0 Q, 4 * (K * u) < ‖lam u ^ q - 1‖ ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro q hq
    rw [Finset.mem_Ioo] at hq
    have k1 : Tendsto (fun u => ‖lam u ^ q - 1‖ ^ 2) (𝓝[>] 0) (𝓝 (‖ζ ^ q - 1‖ ^ 2)) :=
      (((hlam0.pow q).sub_const 1).norm).pow 2
    have k2 : 0 < ‖ζ ^ q - 1‖ ^ 2 := by
      have : ζ ^ q - 1 ≠ 0 :=
        sub_ne_zero.2 (hprim.pow_ne_one_of_pos_of_lt hq.1.ne' (hq.2.trans_le hQ))
      positivity
    have k3 := hKu.const_mul 4
    rw [mul_zero] at k3
    exact k3.eventually_lt k1 k2
  obtain ⟨u, ⟨c, z, k1, k2, k3⟩, k4, k5, k6, k7, k8⟩ := (h1.and (h2.and (h3.and (h4.and
    ((hKu.eventually_lt_const one_pos).and self_mem_nhdsWithin))))).exists
  have hu : (0 : ℝ) < u := k8
  have hcδ : ‖c - c'‖ < δ := k1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcε : ‖c - c'‖ < ε := k1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : ‖c‖ < 3 := by
    have h5 : ‖c - c'‖ < 1 / 2 := k1.trans_le (min_le_right _ _)
    have h6 := norm_sub_norm_le c c'
    linarith
  have hcT : c ∉ tangent (n * r) := fun h => by
    have := hδ c hcδ h
    subst this
    exact k4 z k2 k3
  have hlr : deriv (orbit c (n * r)) z = 1 + ((Real.exp (r * u) - 1 : ℝ) : ℂ) := by
    rw [deriv_orbit_mul_of_fixed k2, k3]
    simp only [hlam]
    rw [mul_pow, hprim.pow_eq_one, one_mul, ← Complex.exp_nat_mul]
    push_cast; ring
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨w, hw, hwl⟩ := exists_attracting_of_near_one hnr hcT (orbit_mul_of_fixed k2 r)
    (by linarith [Real.one_lt_exp_iff.2 (mul_pos hr0 hu)]) k5 hlr
  have hcA : c ∈ Attr (n * r) := ⟨hc3, w, hw, hwl⟩
  have hcb := attr_subset_bounded hnr hcA
  have hrep : 1 < ‖deriv (orbit c n) z‖ := by rw [k3, hlamn]; exact Real.one_lt_exp_iff.2 hu
  obtain ⟨e, k, hk, he, hper, hland⟩ := RepellingLanding.lands_of_repelling hcb hn k2 hrep
  classical
  have hex : ∃ q, 0 < q ∧ e ^ 2 ^ (n * q) = e := ⟨k, hk, hper⟩
  set q := Nat.find hex with hq
  obtain ⟨hq0, hqper⟩ := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < q → e ^ 2 ^ (n * i) ≠ e := fun i hi hiq h =>
    Nat.find_min hex hiq ⟨hi, h⟩
  refine ⟨c, hcε, hcA, q, e, z, ?_, hq0, he, hqper, hmin, hland, k2, hrep⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨β, m1, m2⟩ := satellite_inequality hcb hn hq0 k2 he hqper hmin hland
  rw [k3] at m1
  have hre : β.re = q * u := by
    have m3 := congrArg norm m1
    rw [Complex.norm_exp, norm_pow, hlamn, ← Real.exp_nat_mul] at m3
    exact Real.exp_injective m3
  have m4 : ‖β‖ ^ 2 ≤ K * u := by
    refine m2.trans ?_
    rw [hre, hK]
    have h5 : (q : ℝ) ≤ Q := by exact_mod_cast hlt.le
    have h6 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    have h7 := Real.pi_pos
    calc 2 * Real.pi * n * Real.log 2 * (q * u) = (2 * Real.pi * n * Real.log 2 * u) * q := by ring
      _ ≤ (2 * Real.pi * n * Real.log 2 * u) * Q := by gcongr
      _ = _ := by ring
  have m5 : ‖β‖ ≤ 1 := by nlinarith [norm_nonneg β]
  have m6 := Complex.norm_exp_sub_one_le m5
  rw [m1] at m6
  have m7 := k6 q (Finset.mem_Ioo.2 ⟨hq0, hlt⟩)
  nlinarith [norm_nonneg (lam u ^ q - 1), norm_nonneg β]

/-- Roots of unity of high order are dense. -/
theorem exists_primitive_seq {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ (ζ : ℕ → ℂ) (r : ℕ → ℕ), (∀ j, IsPrimitiveRoot (ζ j) (r j) ∧ 0 < r j ∧ j ≤ r j) ∧
      Tendsto ζ atTop (𝓝 (Complex.exp (2 * Real.pi * Complex.I * θ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / θ)
  choose p hp1 hp2 using fun j => Nat.exists_infinite_primes (j + N)
  have hp0 : ∀ j, (0 : ℝ) < p j := fun j => by exact_mod_cast (hp2 j).pos
  set k : ℕ → ℕ := fun j => ⌊θ * p j⌋₊ with hk
  have hk1 : ∀ j, 0 < k j := fun j => by
    refine Nat.floor_pos.2 ?_
    have h1 : (N : ℝ) ≤ p j := by exact_mod_cast (Nat.le_add_left N j).trans (hp1 j)
    rw [div_lt_iff₀ hθ.1] at hN
    nlinarith [hθ.1]
  have hk2 : ∀ j, k j < p j := fun j => by
    rw [hk]
    refine (Nat.floor_lt (mul_nonneg hθ.1.le (hp0 j).le)).2 ?_
    nlinarith [hθ.2, hp0 j]
  refine ⟨fun j => Complex.exp (2 * Real.pi * Complex.I * (k j / p j)), p, fun j => ⟨?_, (hp2 j).pos, ?_⟩, ?_⟩
  · refine Complex.isPrimitiveRoot_exp_of_coprime _ _ (hp2 j).ne_zero ?_
    exact (Nat.coprime_of_lt_prime (hk1 j).ne' (hk2 j) (hp2 j)).symm
  · exact (Nat.le_add_right j N).trans (hp1 j)
  · have h1 : Tendsto (fun j => (p j : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => ?_) tendsto_id)
      exact (Nat.le_add_right j N).trans (hp1 j)
    have h2 : Tendsto (fun j => ((k j : ℝ) / p j)) atTop (𝓝 θ) :=
      (tendsto_nat_floor_mul_div_atTop hθ.1.le).comp h1
    have h3 : Continuous fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x) := by fun_prop
    refine ((h3.tendsto θ).comp h2).congr fun j => ?_
    simp only [Function.comp_apply]
    push_cast; rfl


/-- One fast satellite step of order `ε`. -/
def FastAt (ε : ℝ) (c : ℂ) : Prop :=
  ∃ (P q : ℕ) (e y : ℂ), 0 < P ∧ 0 < q ∧ ‖e‖ = 1 ∧
    e ^ 2 ^ (P * q) = e ∧ (∀ i, 0 < i → i < q → e ^ 2 ^ (P * i) ≠ e) ∧ Lands c e y ∧
    orbit c P y = y ∧ 1 < ‖deriv (orbit c P) y‖ ∧
    12 * P * (360 * (P * 2 ^ (P - 1)) / ε) ^ (P * 2 ^ (P - 1)) < (q : ℝ)

theorem fast_bound_mono {ε ε' : ℝ} (hε : 0 < ε) (h : ε ≤ ε') (P : ℕ) :
    12 * P * (360 * (P * 2 ^ (P - 1)) / ε') ^ (P * 2 ^ (P - 1)) ≤
      12 * P * (360 * ((P : ℝ) * 2 ^ (P - 1)) / ε) ^ (P * 2 ^ (P - 1)) := by
  have hε' : 0 < ε' := hε.trans_le h
  gcongr

theorem FastAt.mono {ε ε' : ℝ} (hε : 0 < ε) (h : ε ≤ ε') {c : ℂ} (hc : FastAt ε c) :
    FastAt ε' c := by
  obtain ⟨P, q, e, y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  exact ⟨P, q, e, y, h1, h2, h3, h4, h5, h6, h7, h8, (fast_bound_mono hε h P).trans_lt h9⟩

/-- An open part of the Mandelbrot set whose boundary consists of parameters with a multiplier one,
around a parameter with an attracting cycle. -/
def Stage (W : Set QuadraticTwinMLC.mandelbrot) (c : QuadraticTwinMLC.mandelbrot) (n : ℕ) : Prop :=
  IsOpen W ∧ c ∈ W ∧ 0 < n ∧ (c : ℂ) ∈ Attr n ∧
    ∃ m > 0, closure W \ W ⊆ Subtype.val ⁻¹' tangent m

/-- The closure of the component of attracting parameters stays in the closure of the stage. -/
theorem Stage.closure_component {W : Set QuadraticTwinMLC.mandelbrot}
    {c : QuadraticTwinMLC.mandelbrot} {n : ℕ} (h : Stage W c n)
    {x : QuadraticTwinMLC.mandelbrot}
    (hx : (x : ℂ) ∈ closure (connectedComponentIn (Attr n) (c : ℂ))) : x ∈ closure W := by
  obtain ⟨hWo, hcW, hn, hcA, m, hm, hb⟩ := h
  set H := connectedComponentIn (Attr n) (c : ℂ) with hH
  have hHA : H ⊆ Attr n := connectedComponentIn_subset _ _
  have hHM : H ⊆ QuadraticTwinMLC.mandelbrot := fun z hz =>
    (Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape z).2 (attr_subset_bounded hn (hHA hz))
  set A : Set QuadraticTwinMLC.mandelbrot := Subtype.val ⁻¹' H with hA
  have hAi : Subtype.val '' A = H := by
    rw [hA, Subtype.image_preimage_coe, inter_eq_right.2 hHM]
  have hAp : IsPreconnected A := by
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [hAi]; exact isPreconnected_connectedComponentIn
  have hAW : A ⊆ W := by
    refine hAp.subset_of_closure_inter_subset hWo ⟨c, mem_connectedComponentIn hcA, hcW⟩ ?_
    rintro z ⟨hz, hzA⟩
    by_contra hzW
    exact disjoint_left.1 (attr_disjoint_tangent hn hm) (hHA hzA) (hb ⟨hz, hzW⟩)
  refine closure_mono hAW ?_
  rw [closure_subtype, hAi]
  exact hx

theorem angle_infinite :
    ((fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * θ)) '' Ioo 0 1).Infinite := by
  refine (Ioo_infinite one_pos).image ?_
  intro a ha b hb hab
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
  have h1 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h2 : (a : ℂ) = b + k := by
    apply mul_left_cancel₀ h1
    rw [hk]; ring
  have h3 : a = b + k := by exact_mod_cast h2
  have h4 : k = 0 := by
    have k1 : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
    have k2 : (-1 : ℝ) < k := by linarith [ha.1, hb.2]
    have k3 : k < 1 := by exact_mod_cast k1
    have k4 : -1 < k := by exact_mod_cast k2
    omega
  rw [h3, h4]; simp

/-- **The step.**  Inside every stage there is a stage with small closure on which a satellite step
is fast. -/
theorem Stage.next {W : Set QuadraticTwinMLC.mandelbrot} {c : QuadraticTwinMLC.mandelbrot} {n : ℕ}
    (h : Stage W c n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ U c' n', Stage U c' n' ∧ closure U ⊆ W ∧ ∀ x ∈ U, FastAt ε (x : ℂ) := by
  obtain ⟨hWo, hcW, hn, hcA, m, hm, hb⟩ := id h
  have hM : ∀ {z : ℂ}, z ∈ bounded → z ∈ QuadraticTwinMLC.mandelbrot := fun {z} hz =>
    (Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape z).2 hz
  -- a multiplier that does not occur on the boundary
  have hZ : (⋃ x ∈ tangent m, (fun z => deriv (orbit x n) z) '' {z | orbit x n z = z}).Finite := by
    refine (tangent_finite hm).biUnion fun x _ => Set.Finite.image _ ?_
    refine (((fixedPoly n).map (Polynomial.evalRingHom x)).roots.toFinset.finite_toSet).subset
      fun z hz => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots_fixedPoly hn _ _).2 hz
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hθZ⟩ := (angle_infinite.sdiff hZ).nonempty
  obtain ⟨ζ, r, hζ, hlim⟩ := exists_primitive_seq hθ
  choose a ha z hz hd using fun j => exists_multiplier_in_closure hn hcA (X := ζ j)
    (Complex.norm_eq_one_of_pow_eq_one (hζ j).1.pow_eq_one (hζ j).2.1.ne')
  have hab : ∀ j, a j ∈ bounded := fun j => closure_component_subset hn _ (ha j)
  obtain ⟨a₀, z₀, φ, hφ, k1, k2, k3⟩ := limit_param hn
    (fun j => (norm_le_two_of_bounded (hab j)).trans (by norm_num)) hz hd hlim
  have ha₀cl : a₀ ∈ closure (connectedComponentIn (Attr n) (c : ℂ)) :=
    isClosed_closure.mem_of_tendsto k1 (Eventually.of_forall fun j => ha _)
  set x₀ : QuadraticTwinMLC.mandelbrot := ⟨a₀, hM (closure_component_subset hn _ ha₀cl)⟩ with hx₀
  have hx₀W : x₀ ∈ W := by
    by_contra hx
    refine hθZ (mem_iUnion₂.2 ⟨a₀, hb ⟨h.closure_component (x := x₀) ha₀cl, hx⟩, z₀, k2, k3⟩)
  obtain ⟨d, hd0, hdW⟩ := Metric.isOpen_iff.1 hWo x₀ hx₀W
  set ε' := min ε (d / 4) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨Q, hQ⟩ := exists_nat_gt (12 * n * (360 * ((n : ℝ) * 2 ^ (n - 1)) / ε') ^ (n * 2 ^ (n - 1)))
  obtain ⟨j, hj1, hj2⟩ := ((k1.eventually (Metric.ball_mem_nhds a₀ (show 0 < d / 4 by positivity))).and
    (eventually_ge_atTop Q)).exists
  have hjr : Q ≤ r (φ j) := hj2.trans ((hφ.id_le j).trans (hζ (φ j)).2.2)
  obtain ⟨c', m1, m2, q, e, y, m3, m4, m5, m6, m7, m8, m9, m10⟩ :=
    exists_fast_near hn (hζ (φ j)).2.1 (norm_le_two_of_bounded (hab (φ j))) (hz (φ j)) (hd (φ j))
      (hζ (φ j)).1 hjr (show 0 < d / 4 by positivity)
  have hnr : 0 < n * r (φ j) := Nat.mul_pos hn (hζ (φ j)).2.1
  set x' : QuadraticTwinMLC.mandelbrot := ⟨c', hM (attr_subset_bounded hnr m2)⟩ with hx'
  have hfast : 12 * n * (360 * ((n : ℝ) * 2 ^ (n - 1)) / ε') ^ (n * 2 ^ (n - 1)) < q :=
    hQ.trans_le (by exact_mod_cast m3)
  obtain ⟨U, ω, hU, -, hUa, hUb, hUs⟩ := exists_small_piece hn m4 m5 m6 m7 (c := x') m8 m9 m10 hε'0
    ((min_le_left _ _).trans hε1) hfast
  refine ⟨U, x', n * r (φ j), ⟨hU.1, hU.2.1, hnr, m2, n * q, Nat.mul_pos hn m4, hUb⟩, ?_, ?_⟩
  · intro x hx
    refine hdW ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have p1 := (hUs x hx).trans (min_le_right _ _)
    have p2 : ‖a (φ j) - a₀‖ < d / 4 := mem_ball_iff_norm.1 hj1
    have p3 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) c' a₀
    have p4 := norm_sub_le_norm_sub_add_norm_sub c' (a (φ j)) a₀
    change ‖(x : ℂ) - a₀‖ < d
    change ‖(x : ℂ) - c'‖ ≤ d / 4 at p1
    linarith
  · intro x hx
    obtain ⟨y', β, q1, q2, q3, -, -⟩ := hUa x hx
    exact ⟨n, q, e, y', hn, m4, m5, m6, m7, q1, q2, q3,
      (fast_bound_mono hε'0 (min_le_left _ _) n).trans_lt hfast⟩

/-- **Fast satellite parameters exist**, inside every stage. -/
theorem Stage.exists_fastSatellite {W : Set QuadraticTwinMLC.mandelbrot}
    {c : QuadraticTwinMLC.mandelbrot} {n : ℕ} (h : Stage W c n) :
    ∃ x ∈ W, FastSatellite (x : ℂ) := by
  classical
  haveI : CompactSpace QuadraticTwinMLC.mandelbrot := inferInstance
  let S := {s : Set QuadraticTwinMLC.mandelbrot × QuadraticTwinMLC.mandelbrot × ℕ //
    Stage s.1 s.2.1 s.2.2}
  have hstep : ∀ (j : ℕ) (s : S), ∃ t : S, closure t.1.1 ⊆ s.1.1 ∧
      ∀ x ∈ t.1.1, FastAt (1 / (j + 1 : ℝ)) (x : ℂ) := by
    intro j s
    have hj : (0 : ℝ) < j + 1 := by positivity
    obtain ⟨U, c', n', h1, h2, h3⟩ := s.2.next (ε := 1 / (j + 1 : ℝ)) (by positivity)
      (by rw [div_le_one hj]; linarith [Nat.cast_nonneg (α := ℝ) j])
    exact ⟨⟨(U, c', n'), h1⟩, h2, h3⟩
  choose f hf1 hf2 using hstep
  let s : ℕ → S := fun j => Nat.rec ⟨(W, c, n), h⟩ f j
  have hs : ∀ j, s (j + 1) = f j (s j) := fun j => rfl
  have hmono : ∀ j, closure (s (j + 1)).1.1 ⊆ (s j).1.1 := fun j => by rw [hs]; exact hf1 j _
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j => closure (s j).1.1) (fun j => (hmono j).trans subset_closure)
    (fun j => ⟨_, subset_closure (s j).2.2.1⟩) isClosed_closure.isCompact fun j => isClosed_closure
  rw [mem_iInter] at hx
  have hxs : ∀ j, x ∈ (s j).1.1 := fun j => hmono j (hx (j + 1))
  refine ⟨x, hxs 0, fun ε hε _ => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have h1 : FastAt (1 / (j + 1 : ℝ)) (x : ℂ) := by
    refine hf2 j (s j) x ?_
    rw [← hs]; exact hxs (j + 1)
  exact h1.mono (by positivity) hj.le

theorem zero_mem_mandelbrot : (0 : ℂ) ∈ QuadraticTwinMLC.mandelbrot := by
  refine (Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape 0).2 ?_
  refine mem_bounded_of_attracting (y := 0) (by simp) one_pos (by simp [orbit]) ?_
  rw [show deriv (orbit 0 1) 0 = 0 from (deriv_orbit_succ 0 0 0).trans (by simp [orbit])]
  simp

theorem stage_univ : Stage univ ⟨0, zero_mem_mandelbrot⟩ 1 := by
  refine ⟨isOpen_univ, mem_univ _, one_pos, ⟨by simp, 0, by simp [orbit], ?_⟩, 1, one_pos, by simp⟩
  rw [show deriv (orbit 0 1) 0 = 0 from (deriv_orbit_succ 0 0 0).trans (by simp [orbit])]
  simp

/-- A fast satellite parameter has no attracting cycle.  So the result about it is not one about
interior points. -/
theorem not_attr_of_fastSatellite {c : QuadraticTwinMLC.mandelbrot} (hc : FastSatellite (c : ℂ))
    {n : ℕ} (hn : 0 < n) : (c : ℂ) ∉ Attr n := by
  intro hA
  have hHo : IsOpen (connectedComponentIn (Attr n) (c : ℂ)) := (isOpen_attr n).connectedComponentIn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hHo _ (mem_connectedComponentIn hA)
  have hε : 0 < min 1 (r / 4) := by positivity
  obtain ⟨P, q, e, y, hP, hq, he, hper, hmin, hy, hfix, hl, hfast⟩ :=
    hc (min 1 (r / 4)) hε (min_le_left _ _)
  obtain ⟨U, ω, hU, -, -, hUb, hUs⟩ :=
    exists_small_piece hP hq he hper hmin hy hfix hl hε (min_le_left _ _) hfast
  have hS : Stage U c n := ⟨hU.1, hU.2.1, hn, hA, P * q, Nat.mul_pos hP hq, hUb⟩
  have hw : (c : ℂ) + (r / 2 : ℝ) ∈ connectedComponentIn (Attr n) (c : ℂ) := hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith)
  have hwM : (c : ℂ) + (r / 2 : ℝ) ∈ QuadraticTwinMLC.mandelbrot :=
    (Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape _).2
      (attr_subset_bounded hn (connectedComponentIn_subset _ _ hw))
  have h1 := hUs _ (hS.closure_component (x := ⟨_, hwM⟩) (subset_closure hw))
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith [min_le_right 1 (r / 4)]

/-- **There are parameters of the Mandelbrot set with fast satellite steps of every order**, and
the Mandelbrot set has small connected neighborhoods at each of them. -/
theorem exists_fastSatellite : ∃ c : QuadraticTwinMLC.mandelbrot, FastSatellite (c : ℂ) ∧
    (∀ n > 0, (c : ℂ) ∉ Attr n) ∧
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  obtain ⟨c, -, hc⟩ := stage_univ.exists_fastSatellite
  exact ⟨c, hc, fun n hn => not_attr_of_fastSatellite hc hn, shrinking_connected_nhds_of_fastSatellite c hc⟩

end AttractingParameters
