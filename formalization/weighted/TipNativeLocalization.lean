import TipNinePhaseCross
import TelescopeConformalInverse
import TelescopeCollarRecognition

/-!
# Physical escape from the ninth preimage

The noncentral physical phases return to themselves under the ninth
iterate. Retention of any of their points is incompatible with the
single ninth-preimage localization. A regular precritical anchor inside
the central terminal atom gives a different way to attach new branches.
This is not an identification of the native virtual-block records.
-/

namespace LoopsTipNativeLocalization

open Set Function Topology
open LoopsTipNinePhaseSaturation LoopsTipNinePhaseCross QuadraticEscape
open LoopsQuadraticEscapeFullness LoopsTelescopeConformalInverse
open LoopsTelescopeRamification LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsStationaryFiberDynamics

noncomputable section

theorem phase_return_nine (c : ℝ) (hc : TipParameter c) (n : ℕ) :
    R c 9 '' D c n = D c n := by
  calc
    _ = D c (n+9) := (iterate_image_comp c n 9 (K c)).symm
    _ = D c (9+n) := by rw [Nat.add_comm n 9]
    _ = _ := phase_iterate_cycle c hc n

/-- The whole noncentral phase, not just its real trace, is outside
the physical ninth preimage of the chosen spine. -/
theorem phase_disjoint_ninth_preimage (c a : ℝ) (hc : TipParameter c)
    (ha : a < 1/10) (n : ℕ) (hn : 0 < n) (hn9 : n < 9) :
    Disjoint (planar (D c n)) (preimage c a 9) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ hz
  change orbit (c:ℂ) 9 (x:ℂ) ∈ planar (I a) at hz
  rw [complex_R] at hz
  have hx' : R c 9 x ∈ D c n := by
    rw [← phase_return_nine c hc n]
    exact ⟨x,hx,rfl⟩
  exact (Set.disjoint_left.mp (phase_outside_spine c a hc ha n hn hn9))
    hx' ((planar_real_mem _ _).mp hz)

theorem actual_retained_phase_forces_escape (A : Set ℂ) (n : ℕ)
    (hn : 0 < n) (hn9 : n < 9) (hx : (P tip n:ℂ) ∈ A) :
    ¬ A ⊆ preimage tip aTip 9 := by
  intro h
  exact (Set.disjoint_left.mp (phase_disjoint_ninth_preimage tip aTip
    tip_parameter aTip_spec.2.1 n hn hn9))
    ⟨P tip n,phase_anchor tip tip_parameter n,rfl⟩ (h hx)

theorem actual_positive_orbit_horizon_escapes (A : Set ℂ) (h : ℕ)
    (hh : 0 < h) (hretain : ∀ n ≤ h, orbit (tip:ℂ) n 0 ∈ A) :
    ¬ A ⊆ preimage tip aTip 9 := by
  apply actual_retained_phase_forces_escape A 1 (by decide) (by decide)
  have h1 : orbit (tip:ℂ) 1 ((0:ℝ):ℂ) ∈ A := by
    simpa only [Complex.ofReal_zero] using hretain 1 (by omega)
  rw [complex_R] at h1
  exact h1

/-- A point strictly inside the positive half of the terminal atom
maps to the critical point in nine regular steps. -/
theorem actual_regular_precritical_anchor :
    ∃ u : ℝ, 0 < u ∧ u < P tip 18 ∧
      orbit (tip:ℂ) 9 (u:ℂ) = 0 ∧
      ∀ j < 9, orbit (tip:ℂ) j (u:ℂ) ≠ 0 := by
  obtain ⟨_,_,_,_,hneg,hpos,hcap⟩ := source_critical_bounds tip tip_parameter
  have h0 : (0:ℝ) ∈ Icc 0 (P tip 18) := ⟨le_rfl,hpos.le⟩
  have hb : P tip 18 ∈ Icc 0 (P tip 18) := ⟨hpos.le,le_rfl⟩
  have hconn : IsPreconnected (R tip 9 '' Icc 0 (P tip 18)) :=
    isPreconnected_Icc.image _ (R_continuous tip 9).continuousOn
  have hstart : P tip 9 ∈ R tip 9 '' Icc 0 (P tip 18) := ⟨0,h0,rfl⟩
  have hend : P tip 18 ∈ R tip 9 '' Icc 0 (P tip 18) :=
    ⟨P tip 18,hb,endpoint_terminal_return tip_parameter⟩
  obtain ⟨u,hu,hu0⟩ := hconn.Icc_subset hstart hend
    (show (0:ℝ) ∈ Icc (P tip 9) (P tip 18) from ⟨hneg.le,hpos.le⟩)
  have hu_pos : 0 < u := by
    by_contra hn
    have he : u=0 := le_antisymm (le_of_not_gt hn) hu.1
    rw [he] at hu0
    exact (ne_of_lt hneg) hu0
  have hu_lt : u < P tip 18 := by
    by_contra hn
    have he : u=P tip 18 := le_antisymm hu.2 (le_of_not_gt hn)
    rw [he,endpoint_terminal_return tip_parameter] at hu0
    exact (ne_of_gt hpos) hu0
  refine ⟨u,hu_pos,hu_lt,?_,?_⟩
  · rw [complex_R,hu0,Complex.ofReal_zero]
  · intro j hj
    rw [complex_R]
    have hp : u ∈ Icc (-(1:ℝ)/32) (1/32) :=
      ⟨by linarith,hu_lt.le.trans hcap.le⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := packet_signs tip tip_parameter u hp
    have hj' : R tip j u ≠ 0 := by
      interval_cases j
      · exact ne_of_gt hu_pos
      · exact ne_of_lt h1
      · exact ne_of_gt h2
      · exact ne_of_gt h3
      · exact ne_of_lt h4
      · exact ne_of_gt h5
      · exact ne_of_lt h6
      · exact ne_of_lt h7
      · exact ne_of_gt h8
    exact_mod_cast hj'


/-- All regular real inverse itineraries ending at zero extend over
the entire imaginary axis. At the anchor the square-root argument is
strictly positive; elsewhere it is nonreal. Thus the lift never
crosses the cut of the principal square root. -/
theorem regular_real_axis_lift (c u : ℝ) (n : ℕ) (hz : R c n u=0)
    (hreg : ∀ j < n, R c j u ≠ 0) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0=(u:ℂ) ∧
      (∀ t, orbit (c:ℂ) n (γ t)=axis t) ∧
      (∀ t ≠ 0, (γ t).im ≠ 0) := by
  induction n generalizing u with
  | zero =>
    change u=0 at hz
    subst u
    refine ⟨axis,axis_continuous,by simp [axis],fun _ => rfl,?_⟩
    intro t ht
    simpa only [axis_im] using ht
  | succ n ih =>
    have hv : R c n (f c u)=0 := by rwa [← R_shift c n u]
    have hr : ∀ j < n, R c j (f c u) ≠ 0 := by
      intro j hj
      rw [← R_shift c j u]
      exact hreg (j+1) (by omega)
    have hu : u≠0 := hreg 0 (by omega)
    obtain ⟨δ,hδ,hδ0,hδiter,hδim⟩ := ih (f c u) hv hr
    have harg0 : δ 0-(c:ℂ)=((u^2:ℝ):ℂ) := by
      rw [hδ0]
      push_cast
      unfold f
      push_cast
      ring
    have hslit (t : ℝ) : δ t-(c:ℂ) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      by_cases ht : t=0
      · subst t
        rw [harg0,Complex.ofReal_re]
        exact Or.inl (sq_pos_of_ne_zero hu)
      · right
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hδim t ht
    let g : ℝ → ℂ := fun t => Complex.sqrt (δ t-(c:ℂ))
    have hg : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hs : 0≤(δ t-(c:ℂ)).re ∨ (δ t-(c:ℂ)).im≠0 :=
        (Complex.mem_slitPlane_iff.mp (hslit t)).imp le_of_lt id
      have hsδ : ContinuousAt (fun s => δ s - (c:ℂ)) t :=
        (hδ.sub continuous_const).continuousAt
      exact (Complex.continuousAt_sqrt hs).comp (f := fun s => δ s - (c:ℂ)) hsδ
    have hg0 : g 0=((|u|:ℝ):ℂ) := by
      dsimp [g]
      rw [harg0]
      have he : Complex.sqrt ((u^2:ℝ):ℂ)=(Real.sqrt (u^2):ℂ) := by
        simpa only [Complex.ofReal_re] using
          Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (sq_nonneg u))
      rw [he,Real.sqrt_sq_eq_abs]
    let γ : ℝ → ℂ := if 0≤u then g else fun t => -g t
    have hγ : Continuous γ := by
      unfold γ
      split_ifs
      · exact hg
      · exact hg.neg
    have hγ0 : γ 0=(u:ℂ) := by
      unfold γ
      split_ifs with hs
      · rw [hg0,abs_of_nonneg hs]
      · change -g 0=(u:ℂ)
        rw [hg0,abs_of_neg (lt_of_not_ge hs),Complex.ofReal_neg,neg_neg]
    have hsq (t : ℝ) : (g t)^2=δ t-(c:ℂ) :=
      Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ)≠0)
    have hstep (t : ℝ) : step c (γ t)=δ t := by
      unfold step γ
      split_ifs
      · rw [hsq]; ring
      · rw [neg_sq,hsq]; ring
    have hiter (t : ℝ) : orbit (c:ℂ) (n+1) (γ t)=axis t := by
      rw [← orbit_shift]
      change orbit (c:ℂ) n (step c (γ t))=axis t
      rw [hstep,hδiter]
    refine ⟨γ,hγ,hγ0,hiter,?_⟩
    intro t ht him
    have he : γ t=((γ t).re:ℂ) := by
      apply Complex.ext <;> simp [him]
    have hh := hiter t
    rw [he,complex_R] at hh
    have hi := congrArg Complex.im hh
    simp only [Complex.ofReal_im,axis_im] at hi
    exact ht hi.symm

theorem actual_axis_lift :
    ∃ (u : ℝ) (γ : ℝ → ℂ), 0 < u ∧ u < P tip 18 ∧
      Continuous γ ∧ Injective γ ∧ γ 0=(u:ℂ) ∧
      (∀ t, orbit (tip:ℂ) 9 (γ t)=axis t) ∧
      (∀ t≠0, (γ t).im≠0 ∧ γ t∉preimage tip aTip 9) := by
  obtain ⟨u,hu,hb,hzero,hreg⟩ := actual_regular_precritical_anchor
  have hz : R tip 9 u=0 := by
    rw [complex_R] at hzero
    exact_mod_cast hzero
  have hr : ∀ j < 9, R tip j u≠0 := by
    intro j hj he
    apply hreg j hj
    rw [complex_R,he,Complex.ofReal_zero]
  obtain ⟨γ,hγ,hγ0,hiter,him⟩ := regular_real_axis_lift tip u 9 hz hr
  refine ⟨u,γ,hu,hb,hγ,?_,hγ0,hiter,?_⟩
  · intro t v he
    have h := congrArg (orbit (tip:ℂ) 9) he
    rw [hiter t,hiter v] at h
    simpa only [axis_im] using congrArg Complex.im h
  · intro t ht
    refine ⟨him t ht,?_⟩
    intro hp
    change orbit (tip:ℂ) 9 (γ t)∈planar (I aTip) at hp
    rw [hiter] at hp
    obtain ⟨x,_,he⟩ := hp
    have hh := congrArg Complex.im he
    simp only [Complex.ofReal_im,axis_im] at hh
    exact ht hh.symm

/-! Exact atomic isolation survives higher whole-polynomial pullback. -/

private abbrev terminal : Set ℂ := planar (K tip)
private abbrev packet : Set ℂ := planar (S tip aTip)
private abbrev ninth : ℂ → ℂ := orbit (tip:ℂ) 9

private theorem terminal_connected : IsPreconnected terminal :=
  isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn

private theorem terminal_zero : (0:ℂ)∈terminal :=
  ⟨0,K_contains_zero tip tip_parameter,Complex.ofReal_zero⟩

private theorem terminal_in_packet : terminal⊆packet := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,U_subset_S tip aTip (K_subset_U tip aTip
    (K_in_spine tip aTip tip_parameter aTip_spec.1) hx),rfl⟩

private theorem terminal_maps_ninth : MapsTo ninth terminal terminal := by
  rintro _ ⟨x,hx,rfl⟩
  change orbit (tip:ℂ) 9 (x:ℂ)∈planar (K tip)
  rw [complex_R,planar_real_mem]
  have h : R tip 9 x∈R tip 9 '' K tip := ⟨x,hx,rfl⟩
  rwa [terminal_return tip tip_parameter] at h

theorem actual_global_ninth_atom :
    connectedComponentIn (ninth ⁻¹' terminal) (0:ℂ)=terminal := by
  have hsub : terminal⊆planar (I aTip) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,K_in_spine tip aTip tip_parameter aTip_spec.1 hx,rfl⟩
  have hcc := connectedComponentIn_mono (0:ℂ)
    (preimage_mono (f := ninth) hsub)
  change connectedComponentIn (ninth ⁻¹' terminal) (0:ℂ)⊆
    connectedComponentIn (preimage tip aTip 9) 0 at hcc
  rw [actual_ninth_cross] at hcc
  apply Subset.antisymm _ (terminal_connected.subset_connectedComponentIn
    terminal_zero terminal_maps_ninth)
  intro z hz
  have hmem : z∈cross actualLengths ∩ orbit (tip:ℂ) 9 ⁻¹' planar (K tip) :=
    ⟨hcc hz,connectedComponentIn_subset _ _ hz⟩
  rwa [cross_preimage_terminal actualLengths tip_parameter] at hmem

private theorem terminal_component_ninth_at (x : ℂ) (hx : x∈terminal) :
    connectedComponentIn (ninth ⁻¹' terminal) x=terminal := by
  have hm : x∈connectedComponentIn (ninth ⁻¹' terminal) 0 := by
    rwa [actual_global_ninth_atom]
  rw [← connectedComponentIn_eq hm,actual_global_ninth_atom]

private theorem packet_terminal_component (x : ℂ) (hx : x∈terminal) :
    connectedComponentIn packet x=terminal := by
  obtain ⟨y,hy,rfl⟩ := hx
  let C := connectedComponentIn packet (y:ℂ)
  have hsub : Complex.re '' C ⊆ S tip aTip := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he⟩ := connectedComponentIn_subset packet (y:ℂ) hz
    rwa [← he,Complex.ofReal_re]
  have hmem : (y:ℂ)∈C :=
    mem_connectedComponentIn (terminal_in_packet ⟨y,hy,rfl⟩)
  have hY : y∈Complex.re '' C := ⟨(y:ℂ),hmem,Complex.ofReal_re y⟩
  have hp : IsPreconnected (Complex.re '' C) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_re.continuousOn
  have hK := hp.subset_connectedComponentIn hY hsub
  rw [terminal_exact_component tip aTip tip_parameter aTip_spec y hy] at hK
  apply Subset.antisymm _ (terminal_connected.subset_connectedComponentIn
    (show (y:ℂ)∈terminal from ⟨y,hy,rfl⟩) terminal_in_packet)
  intro z hz
  obtain ⟨w,hw,he⟩ := connectedComponentIn_subset packet (y:ℂ) hz
  have hh : z.re∈K tip := hK ⟨z,hz,rfl⟩
  refine ⟨w,?_,he⟩
  rwa [← he,Complex.ofReal_re] at hh

theorem actual_terminal_pullback_isolation (n : ℕ) (x : ℂ) (hx : x∈terminal) :
    connectedComponentIn ((ninth^[n]) ⁻¹' packet) x=terminal := by
  have hiter (m : ℕ) (z : ℂ) (hz : z∈terminal) : (ninth^[m]) z∈terminal := by
    induction m with
    | zero => exact hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact terminal_maps_ninth ih
  induction n generalizing x with
  | zero => simpa using packet_terminal_component x hx
  | succ n ih =>
    have hfx := terminal_maps_ninth hx
    have hcomp := component_pullback_comp ninth (ninth^[n]) packet x
      (quadratic_orbit_continuous _ _) (terminal_in_packet (hiter n _ hfx))
    rw [ih _ hfx,terminal_component_ninth_at x hx] at hcomp
    rw [Function.iterate_succ]
    exact hcomp.symm

private theorem core_zero : (0:ℂ)∈planar (core tip) :=
  (show terminal⊆planar (core tip) by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,spine_in_core tip aTip tip_parameter aTip_spec.2.1
      (K_in_spine tip aTip tip_parameter aTip_spec.1 hx),rfl⟩) terminal_zero

private theorem real_core_all_iterates (n : ℕ) :
    MapsTo (orbit (tip:ℂ) n) (planar (core tip)) (planar (core tip)) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [complex_R,planar_real_mem]
  induction n with
  | zero => exact hx
  | succ n ih => exact core_invariant tip tip_parameter ih

/-- The enlarged carrier is selected by an actual compact inverse
set, not by arbitrary added Euclidean connectors. -/
def enlargedCarrier : Set ℂ :=
  connectedComponentIn (orbit (tip:ℂ) 18 ⁻¹' planar (core tip)) 0

theorem enlargedCarrier_contains_core : planar (core tip)⊆enlargedCarrier :=
  (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
    core_zero (real_core_all_iterates 18)

theorem enlargedCarrier_contains_cross : cross actualLengths⊆enlargedCarrier := by
  apply (cross_connected actualLengths).isPreconnected.subset_connectedComponentIn
    (zero_in_cross actualLengths)
  intro z hz
  change orbit (tip:ℂ) 18 z∈planar (core tip)
  have h := cross_maps_to_spine actualLengths tip_parameter aTip_spec hz
  rw [show (18:ℕ)=9+9 by decide,quadratic_orbit_add]
  apply real_core_all_iterates 9
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,spine_in_core tip aTip tip_parameter aTip_spec.2.1 hx,he⟩

theorem enlargedCarrier_compact_connected :
    IsCompact enlargedCarrier ∧ IsConnected enlargedCarrier := by
  have h0 := real_core_all_iterates 18 core_zero
  exact ⟨proper_component_compact _ (orbit_proper (tip:ℂ) 18) _
    (isCompact_Icc.image Complex.continuous_ofReal) 0 h0,
    isConnected_connectedComponentIn_iff.mpr h0⟩

private theorem step_commutes_orbit (n : ℕ) (z : ℂ) :
    orbit (tip:ℂ) n (step tip z)=step tip (orbit (tip:ℂ) n z) := by
  calc
    _ = orbit (tip:ℂ) (1+n) z := (quadratic_orbit_add _ 1 n z).symm
    _ = orbit (tip:ℂ) (n+1) z := by rw [Nat.add_comm]
    _ = _ := quadratic_orbit_add _ n 1 z

theorem enlargedCarrier_forward : MapsTo (step tip) enlargedCarrier enlargedCarrier := by
  let B := orbit (tip:ℂ) 18 ⁻¹' planar (core tip)
  have hsub : step tip '' enlargedCarrier⊆B := by
    rintro _ ⟨z,hz,rfl⟩
    change orbit (tip:ℂ) 18 (step tip z)∈planar (core tip)
    rw [step_commutes_orbit]
    exact real_core_all_iterates 1 (connectedComponentIn_subset B 0 hz)
  have hzero : (0:ℂ)∈enlargedCarrier := enlargedCarrier_contains_core core_zero
  have hanchor : step tip 0∈enlargedCarrier :=
    enlargedCarrier_contains_core (real_core_all_iterates 1 core_zero)
  have hp : IsPreconnected (step tip '' enlargedCarrier) :=
    enlargedCarrier_compact_connected.2.isPreconnected.image _ (step_continuous tip).continuousOn
  have hh := hp.subset_connectedComponentIn
    (show step tip 0∈step tip '' enlargedCarrier from ⟨0,hzero,rfl⟩) hsub
  change step tip 0∈connectedComponentIn B 0 at hanchor
  rw [← connectedComponentIn_eq hanchor] at hh
  exact fun z hz => hh ⟨z,hz,rfl⟩

theorem enlargedCarrier_in_filled : enlargedCarrier⊆quadraticFilled (tip:ℂ) := by
  have hb (n : ℕ) (z : ℂ) :
      orbit (tip:ℂ) n z∈quadraticFilled (tip:ℂ) → z∈quadraticFilled (tip:ℂ) := by
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro h
      exact ih ((quadratic_filled_complete_invariant _ _).1 h)
  intro z hz
  exact hb 18 z (core_in_actual_filled tip tip_parameter
    (connectedComponentIn_subset (orbit (tip:ℂ) 18 ⁻¹' planar (core tip)) 0 hz))

theorem enlargedCarrier_full_Julia
    (he : interior (quadraticFilled (tip:ℂ))=∅) :
    IsConnected enlargedCarrierᶜ ∧ enlargedCarrier⊆frontier (quadraticFilled (tip:ℂ)) := by
  have hf := quadratic_filled_compact_subcarrier_full (tip:ℂ) _
    enlargedCarrier_compact_connected.1 enlargedCarrier_in_filled he
  refine ⟨hf.2,?_⟩
  rw [frontier,(quadratic_filled_compact (tip:ℂ)).isClosed.closure_eq,he,Set.sdiff_empty]
  exact enlargedCarrier_in_filled

theorem actual_enlarged_axis_lift :
    ∃ (u : ℝ) (γ : ℝ → ℂ), 0 < u ∧ u < P tip 18 ∧
      Continuous γ ∧ Injective γ ∧ γ 0=(u:ℂ) ∧
      (∀ t, orbit (tip:ℂ) 9 (γ t)=axis t) ∧
      (γ '' Icc (-actualLengths.s) actualLengths.s ⊆ enlargedCarrier) ∧
      (∀ t≠0, γ t∉preimage tip aTip 9) := by
  obtain ⟨u,γ,hu,hb,hγ,hi,hγ0,hiter,hout⟩ := actual_axis_lift
  refine ⟨u,γ,hu,hb,hγ,hi,hγ0,hiter,?_,fun t ht => (hout t ht).2⟩
  have hconn : IsPreconnected (γ '' Icc (-actualLengths.s) actualLengths.s) :=
    isPreconnected_Icc.image _ hγ.continuousOn
  have hsub : γ '' Icc (-actualLengths.s) actualLengths.s ⊆
      orbit (tip:ℂ) 18 ⁻¹' planar (core tip) := by
    rintro _ ⟨t,ht,rfl⟩
    change orbit (tip:ℂ) 18 (γ t)∈planar (core tip)
    rw [show (18:ℕ)=9+9 by decide,quadratic_orbit_add,hiter]
    obtain ⟨x,hx,he⟩ := cross_maps_to_spine actualLengths tip_parameter aTip_spec
      (show axis t∈cross actualLengths from Or.inr ⟨t,ht,rfl⟩)
    exact ⟨x,spine_in_core tip aTip tip_parameter aTip_spec.2.1 hx,he⟩
  have huK : u∈K tip := by
    rw [K_symmetric tip_parameter]
    exact ⟨by linarith, hb.le⟩
  have huc : (u:ℂ)∈enlargedCarrier := enlargedCarrier_contains_cross
    (cross_contains_terminal actualLengths tip_parameter ⟨u,huK,rfl⟩)
  have h0 : (0:ℝ)∈Icc (-actualLengths.s) actualLengths.s :=
    ⟨by linarith [actualLengths.s_lo],by linarith [actualLengths.s_lo]⟩
  have h := hconn.subset_connectedComponentIn (show (u:ℂ)∈
    γ '' Icc (-actualLengths.s) actualLengths.s from ⟨0,h0,hγ0⟩) hsub
  change (u:ℂ)∈connectedComponentIn (orbit (tip:ℂ) 18 ⁻¹' planar (core tip)) 0 at huc
  rw [← connectedComponentIn_eq huc] at h
  exact h


/-- Pull back the entire compact forward-closed physical inventory. -/
def enlargedInventory : Set ℂ :=
  enlargedCarrier ∩ orbit (tip:ℂ) 18 ⁻¹' packet

theorem enlargedInventory_compact : IsCompact enlargedInventory := by
  have hclosed : IsClosed packet :=
    ((S_compact tip aTip).image Complex.continuous_ofReal).isClosed
  exact enlargedCarrier_compact_connected.1.inter_right
    (hclosed.preimage (quadratic_orbit_continuous _ _))

theorem enlargedInventory_forward : MapsTo (step tip) enlargedInventory enlargedInventory := by
  intro z hz
  refine ⟨enlargedCarrier_forward hz.1,?_⟩
  change orbit (tip:ℂ) 18 (step tip z)∈packet
  rw [step_commutes_orbit]
  obtain ⟨x,hx,he⟩ := hz.2
  rw [← he,step_real,planar_real_mem]
  exact S_forward tip aTip tip_parameter aTip_spec hx

theorem actual_enlarged_terminal_atom :
    connectedComponentIn enlargedInventory (0:ℂ)=terminal := by
  have hglob := actual_terminal_pullback_isolation 2 0 terminal_zero
  have he : (ninth^[2])=orbit (tip:ℂ) 18 := by
    funext z
    change ninth (ninth z)=orbit (tip:ℂ) 18 z
    exact (quadratic_orbit_add (tip:ℂ) 9 9 z).symm
  rw [he] at hglob
  have hT : terminal⊆enlargedInventory := by
    intro z hz
    refine ⟨enlargedCarrier_contains_cross
      (cross_contains_terminal actualLengths tip_parameter hz),?_⟩
    rw [mem_preimage,← he]
    change ninth (ninth z)∈packet
    exact terminal_in_packet (terminal_maps_ninth (terminal_maps_ninth hz))
  apply Subset.antisymm _ (terminal_connected.subset_connectedComponentIn terminal_zero hT)
  have hh := connectedComponentIn_mono (0:ℂ)
    (inter_subset_right : enlargedInventory⊆orbit (tip:ℂ) 18 ⁻¹' packet)
  rw [hglob] at hh
  exact hh

private theorem real_terminal_regular_steps (x : ℝ) (hx : x∈K tip)
    (j : ℕ) (hj : 0<j) (hj9 : j<9) : R tip j x≠0 := by
  obtain ⟨_,_,_,hlo,_,_,hhi⟩ := source_critical_bounds tip tip_parameter
  have hp : x∈Icc (-(1:ℝ)/32) (1/32) :=
    ⟨hlo.le.trans hx.1,hx.2.trans hhi.le⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := packet_signs tip tip_parameter x hp
  interval_cases j
  · exact ne_of_lt h1
  · exact ne_of_gt h2
  · exact ne_of_gt h3
  · exact ne_of_lt h4
  · exact ne_of_gt h5
  · exact ne_of_lt h6
  · exact ne_of_lt h7
  · exact ne_of_gt h8

/-- Exactly three real critical points of the eighteenth iterate occur
on the actual terminal atom. No counting model is used. -/
theorem actual_eighteen_critical_on_terminal :
    ∃ u : ℝ, 0<u ∧ u<P tip 18 ∧
      ∀ x∈K tip, deriv (orbit (tip:ℂ) 18) (x:ℂ)=0 ↔
        x=0 ∨ x=u ∨ x= -u := by
  obtain ⟨u,hu,hbu,hu0,_⟩ := actual_regular_precritical_anchor
  have hur : R tip 9 u=0 := by
    rw [complex_R] at hu0
    exact_mod_cast hu0
  have hcap := (source_critical_bounds tip tip_parameter).2.2.2.2.2.2
  have hzero (x : ℝ) (hx : x∈K tip) : R tip 9 x=0 ↔ x=u ∨ x= -u := by
    constructor
    · intro h
      have hxabs : |x|≤P tip 18 := by
        rw [K_symmetric tip_parameter] at hx
        exact abs_le.mpr hx
      have he : R tip 9 |x|=R tip 9 x := by
        rcases le_total 0 x with hp | hn
        · rw [abs_of_nonneg hp]
        · rw [abs_of_nonpos hn,R_even]
      have habs : |x|=u :=
        (real_nine_strictMono tip tip_parameter).injOn
          ⟨abs_nonneg _,by linarith⟩ ⟨hu.le,by linarith⟩ (he.trans (h.trans hur.symm))
      rcases le_total 0 x with hp | hn
      · left
        rwa [abs_of_nonneg hp] at habs
      · right
        rw [abs_of_nonpos hn] at habs
        linarith
    · rintro (rfl | rfl)
      · exact hur
      · rw [R_even]; exact hur
  refine ⟨u,hu,hbu,?_⟩
  intro x hx
  constructor
  · intro hder
    by_contra hn
    have hx0 : x≠0 := fun he => hn (Or.inl he)
    have hx9 : R tip 9 x≠0 := fun he => hn (Or.inr ((hzero x hx).mp he))
    have hK9 : R tip 9 x∈K tip := by
      rw [← terminal_return tip tip_parameter]
      exact ⟨x,hx,rfl⟩
    have hregular : ∀ j < 18, orbit (tip:ℂ) j (x:ℂ)≠0 := by
      intro j hj
      rw [complex_R]
      have hr : R tip j x≠0 := by
        by_cases h0 : j=0
        · subst j; exact hx0
        by_cases h9 : j=9
        · subst j; exact hx9
        by_cases hj9 : j<9
        · exact real_terminal_regular_steps x hx j (by omega) hj9
        · have he : j=9+(j-9) := by omega
          have hEq : R tip j x = R tip (j-9) (R tip 9 x) := by
            calc
              _ = R tip (9+(j-9)) x := congrArg (fun k => R tip k x) he
              _ = _ := R_add tip 9 (j-9) x
          rw [hEq]
          exact real_terminal_regular_steps _ hK9 _ (by omega) (by omega)
      exact_mod_cast hr
    exact ((orbit_deriv_ne_zero_iff (tip:ℂ) (x:ℂ) 18).mpr hregular) hder
  · intro hxcase
    by_contra hder
    have hregular := (orbit_deriv_ne_zero_iff (tip:ℂ) (x:ℂ) 18).mp hder
    rcases hxcase with he | he | he
    · subst x
      exact hregular 0 (by decide) rfl
    · subst x
      exact hregular 9 (by decide) hu0
    · subst x
      apply hregular 9 (by decide)
      rw [complex_R,R_even,hur,Complex.ofReal_zero]

/-- The full physical forward enlargement cannot be contained in the
central degree-two G domain of the accepted second-scale puzzle.
The actual point c=f(0), already retained in the real hull, is
outside the certified central target disk of radius 1/4. -/
theorem enlargedCarrier_escapes_internal_target :
    ¬ enlargedCarrier⊆Metric.ball (0:ℂ) (1/4) := by
  have hc := parameter_coarse tip tip_parameter
  have hreal : tip∈core tip := by
    change tip≤tip ∧ tip≤f tip tip
    exact ⟨le_rfl,by unfold f; linarith [sq_nonneg tip]⟩
  have htip : (tip:ℂ)∈enlargedCarrier :=
    enlargedCarrier_contains_core ⟨tip,hreal,rfl⟩
  intro h
  have hb := Metric.mem_ball.mp (h htip)
  rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (show tip<0 by linarith [hc.2])] at hb
  linarith [hc.2]

end
end LoopsTipNativeLocalization
