import DecorationNeutralReturns
import QuadraticLocalRamification
import TelescopeUnbranchedCover

/-!
# Native puzzle realization: closure, Fatou saturation, and satellite obstruction

The genuine closed piece is the closure of a component of the open cut
region. Fatou saturation survives actual polynomial pullbacks. A Jordan
target gives closed inverse branches from interior injectivity. At a
parabolic satellite root an invariant immediate basin forces the critical
orbit to stay in the critical piece. A degree-two central critical fiber
cannot support two disjoint full-target inverse sections.
-/

namespace DecorationNativePuzzleGate

open Set Metric Function QuadraticEscape LoopsStationaryFiberDynamics
open DecorationBoundaryAnchor
open LoopsQuadraticCylinderCensus LoopsQuadraticLocalRamification
open LoopsQuadraticComponentFiberDegree LoopsStationarySeparatorTransport
open LoopsQuadraticCylinderRamification
open scoped BigOperators

set_option maxHeartbeats 2000000

/-- A boundary of a closed component cannot lie in the open cut region
itself. Thus the frontier comes from the cut graph or the outer boundary. -/
theorem closed_cut_component_frontier (S : Set ℂ) (hS : IsOpen S) (a : ℂ) :
    Disjoint (frontier (closure (connectedComponentIn S a))) S := by
  apply Set.disjoint_left.mpr
  intro z hz hzS
  change z ∈ closure (closure (connectedComponentIn S a)) ∧
    z ∉ interior (closure (connectedComponentIn S a)) at hz
  rw [closure_closure] at hz
  have hzC := open_component_relative_closed S hS a ⟨hz.1, hzS⟩
  exact hz.2 (interior_maximal subset_closure hS.connectedComponentIn hzC)

/-- For a landed exterior-ray cut graph, the filled interior lies
in the open cut region. This gives the actual closed-piece frontier
saturation without assuming global Julia local connectivity. -/
theorem closed_cut_piece_fatou_frontier (c : ℂ) (S : Set ℂ)
    (hS : IsOpen S) (hfatou : interior (quadraticFilled c) ⊆ S) (a : ℂ) :
    Disjoint (interior (quadraticFilled c))
      (frontier (closure (connectedComponentIn S a))) := by
  apply Set.disjoint_left.mpr
  intro z hzF hzfront
  exact Set.disjoint_left.mp (closed_cut_component_frontier S hS a)
    hzfront (hfatou hzF)

/-- The actual quadratic iterate maps the filled interior into itself.
Complete invariance of K and openness are both used. -/
theorem iterate_maps_filled_interior (c : ℂ) (n : ℕ) :
    MapsTo (orbit c n) (interior (quadraticFilled c)) (interior (quadraticFilled c)) := by
  intro z hz
  have ho : IsOpen (orbit c n '' interior (quadraticFilled c)) :=
    orbit_open c n _ isOpen_interior
  have hsub : orbit c n '' interior (quadraticFilled c) ⊆ quadraticFilled c := by
    rintro _ ⟨x, hx, rfl⟩
    exact (orbit_filled_iff c x n).mpr (interior_subset hx)
  exact interior_maximal hsub ho ⟨z, hz, rfl⟩

/-- The frontier of a genuine closed pullback component maps into
the target frontier. No boundary extension of a Riemann map is used. -/
theorem closed_pullback_frontier_maps_frontier (c : ℂ) (n : ℕ)
    (V : Set ℂ) (hV : IsOpen V) (a : ℂ) :
    MapsTo (orbit c n)
      (frontier (closure (connectedComponentIn (orbit c n ⁻¹' V) a)))
      (frontier V) := by
  let F := orbit c n
  let S := F ⁻¹' V
  let C := connectedComponentIn S a
  have hf : Continuous F := LoopsSaturatedTelescope.quadratic_orbit_continuous c n
  have hS : IsOpen S := hV.preimage hf
  intro z hz
  change z ∈ frontier (closure C) at hz
  change F z ∈ closure V ∧ F z ∉ interior V
  have hzcl : z ∈ closure C := by
    have hz' : z ∈ closure (closure C) := hz.1
    simpa only [closure_closure] using hz'
  have hCV : C ⊆ F ⁻¹' closure V := fun _ hu =>
    subset_closure (connectedComponentIn_subset S a hu)
  have hcl : closure C ⊆ F ⁻¹' closure V :=
    closure_minimal hCV (isClosed_closure.preimage hf)
  refine ⟨hcl hzcl, ?_⟩
  intro h
  have hzS : z ∈ S := by
    change F z ∈ V
    exact interior_subset h
  exact Set.disjoint_left.mp (closed_cut_component_frontier S hS a) hz hzS

/-- Fatou-frontier avoidance is inherited by every actual closed
pullback component, including branched satellite pullbacks. -/
theorem closed_pullback_fatou_frontier (c : ℂ) (n : ℕ)
    (V : Set ℂ) (hV : IsOpen V)
    (hfront : Disjoint (interior (quadraticFilled c)) (frontier V)) (a : ℂ) :
    Disjoint (interior (quadraticFilled c))
      (frontier (closure (connectedComponentIn (orbit c n ⁻¹' V) a))) := by
  apply Set.disjoint_left.mpr
  intro z hzF hzB
  exact Set.disjoint_left.mp hfront (iterate_maps_filled_interior c n hzF)
    (closed_pullback_frontier_maps_frontier c n V hV a hzB)

/-- Every actual connected filled-interior component meeting a
closed cut piece is wholly inside its interior. -/
theorem closed_cut_piece_saturates_fatou (c : ℂ) (S B : Set ℂ)
    (hS : IsOpen S) (hfatou : interior (quadraticFilled c) ⊆ S)
    (hp : IsPreconnected B) (hB : B ⊆ interior (quadraticFilled c))
    (a : ℂ) (hmeet : (closure (connectedComponentIn S a) ∩ B).Nonempty) :
    B ⊆ interior (closure (connectedComponentIn S a)) := by
  apply LoopsDecorationCriticalCycle.preconnected_avoids_frontier
    _ B isClosed_closure hp _ hmeet
  exact Set.disjoint_left.mpr (fun _ hz hb =>
    Set.disjoint_left.mp (closed_cut_piece_fatou_frontier c S hS hfatou a) (hB hz) hb)

/-- A selected interior inverse over a Jordan target extends to a
bijective map of the actual closed pieces. The ambient Jordan chart is
an explicit input, as supplied by the Jordan-Schoenflies theorem.
Connected approach regions in disk coordinates rule out a multi-point
boundary cluster in the finite fiber of an actual quadratic iterate. -/
theorem orbit_closed_jordan_branch_bijOn (c : ℂ) (n : ℕ)
    (U V : Set ℂ) (e : ℂ ≃ₜ ℂ)
    (hV : V = e '' ball (0 : ℂ) 1)
    (hU : IsOpen U) (hc : IsCompact (closure U))
    (hinj : InjOn (orbit c n) U) (himage : orbit c n '' U = V) :
    BijOn (orbit c n) (closure U) (closure V) := by
  let F := orbit c n
  have hf : Continuous F := LoopsSaturatedTelescope.quadratic_orbit_continuous c n
  obtain ⟨g, hmap, hleft, hright, hg, _⟩ :=
    LoopsTelescopeConformalInverse.orbit_conformal_inverse c n U V hU hinj himage
  have him : F '' closure U = closure V := by
    rw [PrimeEndSectorFilters.image_closure_eq_compact F hf U hc]
    exact congrArg closure himage
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [← him]
    exact ⟨x, hx, rfl⟩
  · intro x hx z hz he
    let k : ℂ → ℂ := e.symm ∘ F
    let b : ℂ → ℂ := g ∘ e
    let y := k x
    let D := ball (0 : ℂ) 1
    have hk : Continuous k := e.symm.continuous.comp hf
    have hbV : MapsTo e D V := by
      intro t ht
      rw [hV]
      exact ⟨t, ht, rfl⟩
    have hbc : ContinuousOn b D :=
      hg.continuousOn.comp e.continuous.continuousOn hbV
    have hbU : MapsTo b D U := fun t ht => hmap (hbV ht)
    have hkD : MapsTo k U D := by
      intro t ht
      have hFt : F t ∈ V := by rw [← himage]; exact ⟨t, ht, rfl⟩
      rw [hV] at hFt
      obtain ⟨v, hv, heq⟩ := hFt
      change e.symm (F t) ∈ D
      rw [← heq, e.symm_apply_apply]
      exact hv
    have hkb (t : ℂ) (ht : t ∈ D) : k (b t) = t := by
      change e.symm (orbit c n (g (e t))) = t
      rw [hright (hbV ht), e.symm_apply_apply]
    have hbk (t : ℂ) (ht : t ∈ U) : b (k t) = t := by
      change g (e (e.symm (F t))) = t
      rw [e.apply_symm_apply]
      exact hleft ht
    let I := {r : ℝ // 0 < r}
    letI : Nonempty I := ⟨⟨1, by norm_num⟩⟩
    let C : I → Set ℂ := fun r => closure (b '' (D ∩ ball y r.val))
    have hCsub (r : I) : C r ⊆ closure U :=
      closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hbU ht.1)
    have hCcompact (r : I) : IsCompact (C r) :=
      hc.of_isClosed_subset isClosed_closure (hCsub r)
    have hCpre (r : I) : IsPreconnected (C r) := by
      have hv : IsPreconnected (D ∩ ball y r.val) :=
        ((convex_ball (0 : ℂ) (1 : ℝ)).inter (convex_ball y r.val)).isPreconnected
      exact (hv.image b (hbc.mono inter_subset_left)).closure
    have hd : Directed (· ⊇ ·) C := by
      intro r s
      let t : I := ⟨min r.val s.val, lt_min r.property s.property⟩
      refine ⟨t, ?_, ?_⟩
      · exact closure_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))))
      · exact closure_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))))
    have hpre : IsPreconnected (⋂ r, C r) :=
      LoopsLeastCarrier.directed_carrier_preconnected _ hc C hCcompact hCpre hCsub hd
    have hmem (w : ℂ) (hw : w ∈ closure U) (hkw : k w = y) : w ∈ ⋂ r, C r := by
      apply mem_iInter.mpr
      intro r
      apply _root_.mem_closure_iff.mpr
      intro O hO hwO
      have hN : IsOpen (O ∩ k ⁻¹' ball y r.val) :=
        hO.inter (isOpen_ball.preimage hk)
      have hwN : w ∈ O ∩ k ⁻¹' ball y r.val :=
        ⟨hwO, by change k w ∈ ball y r.val; rw [hkw]; exact mem_ball_self r.property⟩
      obtain ⟨t, htN, htU⟩ := _root_.mem_closure_iff.mp hw _ hN hwN
      exact ⟨t, htN.1, ⟨k t, ⟨hkD htU, htN.2⟩, hbk t htU⟩⟩
    have hconst (w : ℂ) (hw : w ∈ ⋂ r, C r) : F w = F x := by
      apply e.symm.injective
      change k w = y
      by_contra hn
      let r : I := ⟨dist (k w) y / 2, half_pos (dist_pos.mpr hn)⟩
      have hsub : C r ⊆ k ⁻¹' closedBall y r.val := by
        apply closure_minimal _ (isClosed_closedBall.preimage hk)
        rintro _ ⟨t, ht, rfl⟩
        change k (b t) ∈ closedBall y r.val
        rw [hkb t ht.1]
        exact ball_subset_closedBall ht.2
      have hle : dist (k w) y ≤ dist (k w) y / 2 :=
        mem_closedBall.mp (hsub (mem_iInter.mp hw r))
      linarith [dist_pos.mpr hn]
    exact PrimeEndSectorFilters.quadratic_iterate_connected_fiber c n
      (⋂ r, C r) hpre (F x) hconst (hmem x hx rfl)
      (hmem z hz (congrArg (fun u : ℂ => e.symm u) he.symm))
  · intro y hy
    rw [← him] at hy
    exact hy

/-- A critical point of the actual q-return in a forward invariant
immediate Fatou basin yields a forward invariant connected open set
containing the unique quadratic critical point. The intermediate
phase is obtained by an actual finite orbit, not by choosing a
different modeled critical mark. -/
theorem invariant_basin_phase_contains_critical (c : ℂ) (q : ℕ)
    (B : Set ℂ) (hopen : IsOpen B) (hp : IsPreconnected B)
    (hBK : B ⊆ interior (quadraticFilled c))
    (hmap : MapsTo (orbit c q) B B)
    (v : ℂ) (hv : v ∈ B) (hcrit : deriv (orbit c q) v = 0) :
    ∃ j < q, ∃ D : Set ℂ, D = orbit c j '' B ∧ IsOpen D ∧
      IsPreconnected D ∧ D ⊆ interior (quadraticFilled c) ∧
      (0 : ℂ) ∈ D ∧ MapsTo (orbit c q) D D := by
  classical
  have hn : ¬ ∀ j < q, orbit c j v ≠ 0 := by
    intro h
    exact ((LoopsTelescopeConformalInverse.orbit_deriv_ne_zero_iff c v q).2 h) hcrit
  push Not at hn
  obtain ⟨j, hj, hzero⟩ := hn
  let D := orbit c j '' B
  refine ⟨j, hj, D, rfl, orbit_open c j B hopen,
    hp.image _ (LoopsSaturatedTelescope.quadratic_orbit_continuous c j).continuousOn,
    ?_, ⟨v, hv, hzero⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact iterate_maps_filled_interior c j (hBK hz)
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨orbit c q z, hmap hz, ?_⟩
    calc
      orbit c j (orbit c q z) = orbit c (q+j) z :=
        (LoopsSaturatedTelescope.quadratic_orbit_add c q j z).symm
      _ = orbit c (j+q) z := by rw [Nat.add_comm q j]
      _ = orbit c q (orbit c j z) := LoopsSaturatedTelescope.quadratic_orbit_add c j q z

/-- Parabolic-root obstruction: in a genuine critical puzzle piece
whose frontier avoids Fatou interiors, an invariant immediate basin
with a critical q-return traps the entire actual q-clock critical orbit.
The finite-escape prerequisite of the direct-decoration construction
is therefore false in this class. -/
theorem invariant_critical_basin_no_decoration_escape (c : ℂ) (q : ℕ)
    (P B : Set ℂ) (hP : IsClosed P) (h0 : (0 : ℂ) ∈ P)
    (hfront : Disjoint (interior (quadraticFilled c)) (frontier P))
    (hopen : IsOpen B) (hp : IsPreconnected B)
    (hBK : B ⊆ interior (quadraticFilled c))
    (hmap : MapsTo (orbit c q) B B)
    (v : ℂ) (hv : v ∈ B) (hcrit : deriv (orbit c q) v = 0) :
    ∀ m : ℕ, orbit c (q*m) 0 ∈ interior P := by
  obtain ⟨j, hj, D, hD, hDo, hDp, hDK, hD0, hDmap⟩ :=
    invariant_basin_phase_contains_critical c q B hopen hp hBK hmap v hv hcrit
  have hDF : Disjoint D (frontier P) := Set.disjoint_left.mpr
    (fun _ hz hb => Set.disjoint_left.mp hfront (hDK hz) hb)
  have hDP : D ⊆ interior P :=
    LoopsDecorationCriticalCycle.preconnected_avoids_frontier P D hP hDp hDF
      ⟨0, h0, hD0⟩
  intro m
  apply hDP
  induction m with
  | zero => simpa [orbit] using hD0
  | succ m ih =>
    rw [Nat.mul_succ, LoopsSaturatedTelescope.quadratic_orbit_add]
    exact hDmap ih

/-- The total actual local multiplicity budget of a degree-two
central restriction is exhausted by the critical point over its
critical value. This is a statement about the specified component,
not the entire global inverse fiber of f^q. -/
theorem degree_two_central_critical_fiber_singleton (c : ℂ) (q : ℕ)
    (hq : 0 < q) (V : Set ℂ) (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hy : (quad c)^[q] (0 : ℂ) ∈ V)
    (hrank : componentReflectionRank c V q (0 : ℂ) = 1) :
    localFiber c q (connectedComponentIn ((quad c)^[q] ⁻¹' V) (0 : ℂ))
      ((quad c)^[q] (0 : ℂ)) = {0} := by
  classical
  let C := connectedComponentIn ((quad c)^[q] ⁻¹' V) (0 : ℂ)
  let y := (quad c)^[q] (0 : ℂ)
  let A := localFiber c q C y
  have hsum := quadratic_component_weighted_fiber_degree c V hVo hVc y hy q 0 hy
  rw [hrank] at hsum
  change (∑ z ∈ A, localMultiplicity c z q) = 2 at hsum
  have h0 : (0 : ℂ) ∈ A :=
    (mem_localFiber c q C y 0).2 ⟨mem_connectedComponentIn hy, rfl⟩
  have hmult : 2 ≤ localMultiplicity c 0 q := by
    have hp := localMultiplicity_pos c 0 q
    by_contra hnot
    have he : localMultiplicity c 0 q = 1 := by omega
    exact ((localMultiplicity_eq_one_iff c 0 q).1 he 0 hq) rfl
  change A = {0}
  ext z
  constructor
  · intro hz
    apply Finset.mem_singleton.mpr
    by_contra hne
    have hs : ({(0 : ℂ),z} : Finset ℂ) ⊆ A := by
      intro t ht
      rcases Finset.mem_insert.mp ht with ht | ht
      · simpa [ht] using h0
      · have ht' := Finset.mem_singleton.mp ht
        simpa [ht'] using hz
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun t _ _ => Nat.zero_le (localMultiplicity c t q))
    rw [Finset.sum_insert (by simp [Ne.symm hne]), Finset.sum_singleton, hsum] at hb
    have hp := localMultiplicity_pos c z q
    omega
  · intro hz
    rw [Finset.mem_singleton.mp hz]
    exact h0

/-- A pair of disjoint full-target sheets in the central satellite
restriction would require two distinct critical-value preimages,
contradicting the exact degree-two fiber budget. -/
theorem central_satellite_no_two_full_sheets (c : ℂ) (q : ℕ)
    (hq : 0 < q) (V L R : Set ℂ)
    (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hy : (quad c)^[q] (0 : ℂ) ∈ V)
    (hrank : componentReflectionRank c V q (0 : ℂ) = 1)
    (hL : L ⊆ connectedComponentIn ((quad c)^[q] ⁻¹' V) (0 : ℂ))
    (hR : R ⊆ connectedComponentIn ((quad c)^[q] ⁻¹' V) (0 : ℂ))
    (hdis : Disjoint L R) :
    ¬ (SurjOn ((quad c)^[q]) L V ∧ SurjOn ((quad c)^[q]) R V) := by
  rintro ⟨hLs, hRs⟩
  let y := (quad c)^[q] (0 : ℂ)
  let C := connectedComponentIn ((quad c)^[q] ⁻¹' V) (0 : ℂ)
  obtain ⟨u, hu, heu⟩ := hLs hy
  obtain ⟨v, hv, hev⟩ := hRs hy
  have huF : u ∈ localFiber c q C y := (mem_localFiber c q C y u).2 ⟨hL hu, heu⟩
  have hvF : v ∈ localFiber c q C y := (mem_localFiber c q C y v).2 ⟨hR hv, hev⟩
  have h := degree_two_central_critical_fiber_singleton c q hq V hVo hVc hy hrank
  change localFiber c q C y = {0} at h
  rw [h] at huF hvF
  have he : u = v := (Finset.mem_singleton.mp huF).trans (Finset.mem_singleton.mp hvF).symm
  exact Set.disjoint_left.mp hdis hu (he.symm ▸ hv)


/-- The central degree-two budget has already been spent at the
first quadratic step through zero. Consequently the entire actual
remaining component has rank zero and its tail iterate is univalent. -/
theorem central_rank_one_tail_univalent (c : ℂ) (n : ℕ)
    (V : Set ℂ) (hVo : IsOpen V)
    (hy : (quad c)^[n+1] (0 : ℂ) ∈ V)
    (hrank : componentReflectionRank c V (n+1) (0 : ℂ) = 1) :
    InjOn ((quad c)^[n]) (connectedComponentIn ((quad c)^[n] ⁻¹' V) c) := by
  classical
  have h0 : (0 : ℂ) ∈ connectedComponentIn ((quad c)^[n+1] ⁻¹' V) (0 : ℂ) :=
    mem_connectedComponentIn hy
  have hs := even_component_reflection_of_pair ((quad c)^[n+1]) V
    (quadratic_positive_iterate_even c (n+1) (by omega)) 0 0 h0 (by simpa using h0)
  have hc : quad c 0 = c := by simp [quad]
  have hr := hrank
  simp only [componentReflectionRank, if_pos hs, hc] at hr
  have hy' : (quad c)^[n] c ∈ V := by
    simpa only [Function.iterate_succ_apply, hc] using hy
  exact quadratic_component_rank_zero_inj c V hVo n c hy' (by omega)

/-- An actual localized central rank-one component is a genuine
two-sheet covering off its own critical value, even if other global
components contain additional critical values. No tail-univalence
hypothesis is imposed: it follows from the exact component rank. -/
theorem central_rank_one_punctured_cover (c : ℂ) (n : ℕ)
    (V : Set ℂ) (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hy : (quad c)^[n+1] (0 : ℂ) ∈ V)
    (hrank : componentReflectionRank c V (n+1) (0 : ℂ) = 1) :
    let C := connectedComponentIn (orbit c (n+1) ⁻¹' V) (0 : ℂ)
    ∃ hm : MapsTo (orbit c (n+1)) C V,
      IsProperMap (MapsTo.restrict (orbit c (n+1)) C V hm) ∧
      IsCoveringMapOn (MapsTo.restrict (orbit c (n+1)) C V hm)
        {v : V | (v : ℂ) ≠ orbit c n c} ∧
      (∀ v : V, (v : ℂ) ≠ orbit c n c →
        IsEvenlyCovered (MapsTo.restrict (orbit c (n+1)) C V hm) v (Fin 2)) := by
  let C := connectedComponentIn (orbit c (n+1) ⁻¹' V) (0 : ℂ)
  let D := connectedComponentIn (orbit c n ⁻¹' V) c
  have hc : quad c 0 = c := by simp [quad]
  have hy' : orbit c n c ∈ V := by
    rw [LoopsTelescopeRamification.orbit_map_eq_iterate]
    simpa only [Function.iterate_succ_apply, hc] using hy
  have h0 : (0 : ℂ) ∈ C := by
    apply mem_connectedComponentIn
    rw [mem_preimage, LoopsTelescopeRamification.orbit_map_eq_iterate]
    exact hy
  have htail : InjOn (orbit c n) D := by
    dsimp only [D]
    rw [LoopsTelescopeRamification.orbit_map_eq_iterate]
    exact central_rank_one_tail_univalent c n V hVo hy hrank
  have hB : C = connectedComponentIn ((fun w : ℂ => w^2+c) ⁻¹' D) 0 := by
    simpa only [C, D, LoopsTelescopeRamification.orbit_map_eq_iterate,
      Function.iterate_one, hc] using quadratic_split_component c n 1 V hVo 0 hy
  have hA : C = connectedComponentIn (orbit c 0 ⁻¹' C) 0 := by
    change C = connectedComponentIn C 0
    exact Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn h0 subset_rfl)
      (connectedComponentIn_subset C 0)
  have hpinj : InjOn (orbit c 0) C := by
    intro x hx y hy hxy
    exact hxy
  have h := LoopsTelescopeUnbranchedCover.quadratic_return_two_sheet_cover c 0 n
    C C D V 0 rfl hVo hVc hy' rfl hB hA hpinj htail
  have hclock : 0+1+n = n+1 := by omega
  rw [hclock] at h
  obtain ⟨hm, hp, hcover, heven, _⟩ := h
  exact ⟨hm, hp, hcover, heven⟩

/-- Critical-value avoidance and retention of the same connected
Fatou mark are incompatible under exterior-cut frontier saturation.
In particular, a critical value inside an immediate basin cannot
be removed by a saturated refinement that still meets that basin. -/
theorem offcritical_fatou_mark_obstruction (c : ℂ) (P B : Set ℂ)
    (y : ℂ) (hyB : y ∈ B)
    (hP : IsClosed P)
    (hfront : Disjoint (interior (quadraticFilled c)) (frontier P))
    (hp : IsPreconnected B) (hB : B ⊆ interior (quadraticFilled c))
    (hoff : y ∉ P) :
    Disjoint P B := by
  apply Set.disjoint_left.mpr
  intro x hxP hxB
  have hdis : Disjoint B (frontier P) :=
    Set.disjoint_left.mpr (fun _ hz hb => Set.disjoint_left.mp hfront (hB hz) hb)
  have hsub := LoopsDecorationCriticalCycle.preconnected_avoids_frontier
    P B hP hp hdis ⟨x, hxP, hxB⟩
  exact hoff (interior_subset (hsub hyB))

/-- A target that retains a connected Fatou component containing the
actual critical value necessarily retains that critical value. The
statement does not require the mark itself to be the critical value. -/
theorem retained_critical_basin_mark_forces_value (c : ℂ) (q : ℕ)
    (P B : Set ℂ) (a : ℂ) (haP : a ∈ P) (haB : a ∈ B)
    (hyB : orbit c q 0 ∈ B) (hP : IsClosed P)
    (hfront : Disjoint (interior (quadraticFilled c)) (frontier P))
    (hp : IsPreconnected B) (hB : B ⊆ interior (quadraticFilled c)) :
    orbit c q 0 ∈ P := by
  by_contra hoff
  exact Set.disjoint_left.mp
    (offcritical_fatou_mark_obstruction c P B (orbit c q 0) hyB hP hfront hp hB hoff)
    haP haB


end DecorationNativePuzzleGate
