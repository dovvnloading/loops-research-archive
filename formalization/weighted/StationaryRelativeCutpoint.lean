import StationaryProperParentSelection
import StationaryMonotoneGeometry
import TerminalFiberExclusion

/-!
# Relative singleton prime-end footprints at an ambient finite-orbit point

Actual closed crosscuts and their punctured-complement components are
retained. No relative singleton-impression hypothesis is supplied.
The proof uses a compact ambient coordinate disk, shrinking connected
ambient caps, compact carrier neighborhoods, and planar point separation.
-/

namespace LoopsStationaryRelativeCutpoint

open Set Function Metric
open LoopsStationaryMonotoneGeometry
open LoopsStationaryProperParentSelection

section Neighborhood

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [LocallyConnectedSpace V]

/-- A singleton quotient fiber gives arbitrarily small compact connected
neighborhoods in the actual carrier. No local connectivity of the
whole physical filled set is needed for the cutpoint argument. -/
theorem singleton_fiber_small_carrier_neighborhood (p : X → V)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a : X) (ha : p ⁻¹' ({p a} : Set V) = {a})
    (T O : Set X) (hTc : IsClosed T) (hT : IsConnected T)
    (haT : a ∈ T) (hOo : IsOpen O) (haO : a ∈ O)
    (hu : ∀ U V : Set X, IsClosed U → IsClosed V →
      IsConnected U → IsConnected V → IsPreconnected (U ∩ V)) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ C ⊆ T ∩ O ∧
      ∃ N : Set X, IsOpen N ∧ a ∈ N ∧ T ∩ N ⊆ C := by
  let W : Set V := (p '' Oᶜ)ᶜ
  have hWo : IsOpen W := (hp.isClosedMap _ hOo.isClosed_compl).isOpen_compl
  have haW : p a ∈ W := by
    rintro ⟨z, hz, he⟩
    have hmem : z ∈ p ⁻¹' ({p a} : Set V) := he
    rw [ha] at hmem
    have hza : z = a := hmem
    exact hz (hza.symm ▸ haO)
  let W' := connectedComponentIn W (p a)
  have hW'o : IsOpen W' := hWo.connectedComponentIn
  have hW'c : IsConnected W' := isConnected_connectedComponentIn_iff.mpr haW
  have hpW' : p a ∈ W' := mem_connectedComponentIn haW
  have hW's : W' ⊆ W := connectedComponentIn_subset _ _
  obtain ⟨B, hBc, hBk, hBW, haB⟩ :=
    LoopsTerminalFiberExclusion.compact_connected_envelope W' {p a}
      hW'o hW'c isCompact_singleton (singleton_subset_iff.mpr hpW')
  have haBi : p a ∈ interior B := haB (mem_singleton _)
  have haB' : a ∈ p ⁻¹' B := by
    change p a ∈ B
    exact interior_subset haBi
  have hBk' : IsConnected (p ⁻¹' B) :=
    ⟨⟨a, haB'⟩, preconnected_preimage_closed_fibers p hp.isClosedMap hsurj
      hf hBk.isPreconnected⟩
  have hBclosed := hBc.isClosed.preimage hp
  refine ⟨T ∩ p ⁻¹' B, (hTc.inter hBclosed).isCompact,
    ⟨⟨a, haT, haB'⟩, hu T (p ⁻¹' B) hTc hBclosed hT hBk'⟩,
    ?_, p ⁻¹' interior B, isOpen_interior.preimage hp, haBi, ?_⟩
  · intro z hz
    refine ⟨hz.1, ?_⟩
    by_contra hzO
    have hzW : p z ∈ W := hW's (hBW hz.2)
    exact hzW ⟨z, hzO, rfl⟩
  · intro z hz
    refine ⟨hz.1, ?_⟩
    change p z ∈ B
    exact interior_subset (show p z ∈ interior B from hz.2)


end Neighborhood

section Physical

variable {Z A : Type*} [MetricSpace Z] [CompactSpace Z]
    [MetricSpace A] [CompactSpace A]

/-- Compact connected relative neighborhoods at a physical point.
This is a local property of the carrier, not of its prime ends. -/
def SmallCarrierNeighborhoods (T : Set Z) (a : Z) : Prop :=
  ∀ O : Set Z, IsOpen O → a ∈ O →
    ∃ B : Set Z, IsClosed B ∧ IsConnected B ∧ B ⊆ T ∩ O ∧
      ∃ N : Set Z, IsOpen N ∧ a ∈ N ∧ T ∩ N ⊆ B

/-- Transport the compact neighborhood construction from the physical
filled-set subtype into the ambient physical sphere. -/
theorem native_small_carrier_neighborhoods
    {V : Type*} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [LocallyConnectedSpace V]
    (X : Set Z) (hX : IsCompact X) (T : Set X) (hTc : IsClosed T)
    (hT : IsConnected T) (a : X) (haT : a ∈ T)
    (p : X → V) (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (ha : p ⁻¹' ({p a} : Set V) = {a})
    (hu : ∀ U W : Set X, IsClosed U → IsClosed W →
      IsConnected U → IsConnected W → IsPreconnected (U ∩ W)) :
    SmallCarrierNeighborhoods ((Subtype.val : X → Z) '' T) (a : Z) := by
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  intro O hO haO
  obtain ⟨B, hBc, hBk, hBO, N, hNo, haN, hTN⟩ :=
    singleton_fiber_small_carrier_neighborhood p hp hsurj hf a ha T
      ((Subtype.val : X → Z) ⁻¹' O) hTc hT haT
      (hO.preimage continuous_subtype_val) haO hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hNo a haN
  refine ⟨(Subtype.val : X → Z) '' B,
    (hBc.image continuous_subtype_val).isClosed,
    hBk.image _ continuous_subtype_val.continuousOn, ?_,
    ball (a : Z) ε, isOpen_ball, mem_ball_self hε, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, (hBO hz).1, rfl⟩, (hBO hz).2⟩
  · rintro z ⟨⟨w, hw, rfl⟩, hz⟩
    have hwball : w ∈ ball a ε := hz
    exact ⟨w, hTN ⟨hw, hball hwball⟩, rfl⟩

/-- A physical continuum lying over the same ambient geometric fiber
as a singleton-fiber point must be that point. -/
theorem impression_from_singleton_fiber
    {V : Type*} (X : Set Z) (p : X → V) (a : X)
    (hf : p ⁻¹' ({p a} : Set V) = {a})
    (I : Set Z) (ha : (a : Z) ∈ I) (y : V)
    (hI : I ⊆ (Subtype.val : X → Z) '' (p ⁻¹' ({y} : Set V))) :
    I = {(a : Z)} := by
  obtain ⟨w, hw, he⟩ := hI ha
  have hwa : w = a := Subtype.ext he
  have hy : y = p a := by
    change p w = y at hw
    rw [hwa] at hw
    exact hw.symm
  rw [hy, hf] at hI
  apply Subset.antisymm
  · simpa only [image_singleton] using hI
  · exact singleton_subset_iff.mpr ha

/-- Coordinate caps of the actual ambient exterior. The coordinate is
used only on the complement of X; no boundary landing map is assumed. -/
def ambientCap (X : Set Z) (u : Z → A) (r : ℕ → ℝ)
    (θ : A) (m : ℕ) : Set Z :=
  {z | z ∉ X ∧ dist θ (u z) < r m}

def chainImpression (S : ℕ → Set Z) : Set Z := ⋂ m, closure (S m)

/-- The usual null crosscut chain in the physical compactification.
Each shadow is an actual connected component after removing the
closed crosscut and the carrier, not a marked label. -/
structure ActualShadowChain (T : Set Z) (far : Z) where
  cut : ℕ → Set Z
  shadow : ℕ → Set Z
  cutClosed : ∀ m, IsClosed (cut m)
  cutConnected : ∀ m, IsConnected (cut m)
  cutContact : ∀ m, (T ∩ cut m).Nonempty
  cutSmall : ∀ ε > 0, ∃ N, ∀ m ≥ N,
    ∀ x ∈ cut m, ∀ y ∈ cut m, dist x y < ε
  shadowOpen : ∀ m, IsOpen (shadow m)
  shadowNest : Antitone shadow
  shadowComponent : ∀ m, ∃ x : Z,
    shadow m = connectedComponentIn ((T ∪ cut m)ᶜ) x
  shadowFar : ∀ m, far ∉ shadow m
  impressionCarrier : chainImpression shadow ⊆ T

/-- The general point-separation form of the classical planar
Janiszewski theorem, used on the sphere. This interface does not
refer to a prime end or any particular dynamical point. -/
def PlanarPointSeparation : Prop :=
  ∀ B C : Set Z, IsClosed B → IsClosed C →
    IsConnected B → IsConnected C → IsConnected (B ∩ C) →
    ∀ x y : Z, x ∈ connectedComponentIn Bᶜ y →
      x ∈ connectedComponentIn Cᶜ y →
      x ∈ connectedComponentIn ((B ∪ C)ᶜ) y

/-- A point in the relative impression admits a single ambient
coordinate cluster whose every cap meets every relative shadow.
The exterior of the larger filled continuum is dense. -/
theorem common_ambient_cap (X T : Set Z) (far a : Z)
    (c : ActualShadowChain T far) (u : Z → A) (r : ℕ → ℝ)
    (hDense : Dense Xᶜ) (hr : Antitone r) (hrpos : ∀ m, 0 < r m)
    (hrsmall : ∀ ε > 0, ∃ m, r m < ε)
    (ha : a ∈ chainImpression c.shadow) :
    ∃ θ : A, a ∈ chainImpression (ambientCap X u r θ) ∧
      ∀ l m, (ambientCap X u r θ l ∩ c.shadow m).Nonempty := by
  let U : ℕ → Set Z := fun m =>
    {z | z ∈ c.shadow m ∧ z ∉ X ∧ dist a z < r m}
  have hU (m : ℕ) : (U m).Nonempty := by
    obtain ⟨z, hzball, hzS⟩ := mem_closure_iff.mp
      (mem_iInter.mp ha m) (ball a (r m)) isOpen_ball (mem_ball_self (hrpos m))
    obtain ⟨w, hw, hwX⟩ := mem_closure_iff.mp (hDense z)
      (c.shadow m ∩ ball a (r m)) ((c.shadowOpen m).inter isOpen_ball)
      ⟨hzS, hzball⟩
    exact ⟨w, hw.1, hwX, by simpa [Metric.mem_ball, dist_comm] using hw.2⟩
  have hUnest : Antitone U := by
    intro i j hij z hz
    exact ⟨c.shadowNest hij hz.1, hz.2.1, hz.2.2.trans_le (hr hij)⟩
  let B : ℕ → Set A := fun m => closure (u '' U m)
  have hBn : ∀ m, (B m).Nonempty := fun m =>
    ((hU m).image u).mono subset_closure
  have hBnest : Antitone B := fun _ _ hij => closure_mono (image_mono (hUnest hij))
  have hd : Directed (· ⊇ ·) B := by
    intro i j
    exact ⟨max i j, hBnest (le_max_left i j), hBnest (le_max_right i j)⟩
  obtain ⟨θ, hθ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    B hd hBn (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  have hwitness (l m : ℕ) :
      ∃ z ∈ U m, z ∈ ambientCap X u r θ l := by
    obtain ⟨v, ⟨z, hz, rfl⟩, hv⟩ :=
      Metric.mem_closure_iff.mp (mem_iInter.mp hθ m) (r l) (hrpos l)
    exact ⟨z, hz, hz.2.1, hv⟩
  refine ⟨θ, ?_, ?_⟩
  · apply mem_iInter.mpr
    intro l
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨m, hm⟩ := hrsmall ε he
    obtain ⟨z, hz, hzcap⟩ := hwitness l m
    exact ⟨z, hzcap, hz.2.2.trans hm⟩
  · intro l m
    obtain ⟨z, hz, hzcap⟩ := hwitness l m
    exact ⟨z, hzcap, hz.1⟩

/-- The relative defining crosscuts themselves converge physically
to the ambient singleton. The proof does not assume that the point
is a principal point or that the relative impression is trivial. -/
theorem relative_cuts_shrink_at_ambient_singleton
    (X T : Set Z) (far a : Z) (c : ActualShadowChain T far)
    (u : Z → A) (r : ℕ → ℝ) (θ : A)
    (hTX : T ⊆ X) (hr : Antitone r)
    (hcap : ∀ m, IsPreconnected (ambientCap X u r θ m))
    (hI : chainImpression (ambientCap X u r θ) = {a})
    (hhit : ∀ l m, (ambientCap X u r θ l ∩ c.shadow m).Nonempty) :
    ∀ O : Set Z, IsOpen O → a ∈ O →
      ∃ N, ∀ m ≥ N, c.cut m ⊆ O := by
  intro O hO haO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO a haO
  have hcapnest : Antitone (fun m => closure (ambientCap X u r θ m)) := by
    intro i j hij
    apply closure_mono
    intro z hz
    exact ⟨hz.1, hz.2.trans_le (hr hij)⟩
  have hIball : chainImpression (ambientCap X u r θ) ⊆ ball a (ε/2) := by
    rw [hI]
    exact singleton_subset_iff.mpr (mem_ball_self (by linarith))
  obtain ⟨l, hl⟩ := PrimeEndSectorFilters.compact_footprint_eventually_inside
    (fun m => closure (ambientCap X u r θ m))
    (fun _ => isClosed_closure.isCompact) hcapnest (ball a (ε/2)) isOpen_ball hIball
  obtain ⟨w, hwcap, _⟩ := hhit l 0
  have hwT : w ∉ T := fun h => hwcap.1 (hTX h)
  have hwexit : ∃ m, w ∉ c.shadow m := by
    by_contra h
    push_neg at h
    exact hwT (c.impressionCarrier (mem_iInter.mpr (fun m => subset_closure (h m))))
  obtain ⟨N₁, hN₁⟩ := hwexit
  obtain ⟨N₂, hN₂⟩ := c.cutSmall (ε/2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro m hm y hy
  obtain ⟨z, hzcap, hzS⟩ := hhit l m
  have hmeet : (ambientCap X u r θ l ∩ c.cut m).Nonempty := by
    by_contra hno
    have hsub : ambientCap X u r θ l ⊆ (T ∪ c.cut m)ᶜ := by
      intro v hv hbad
      rcases hbad with ht | hc
      · exact hv.1 (hTX ht)
      · exact hno ⟨v, hv, hc⟩
    obtain ⟨x, hx⟩ := c.shadowComponent m
    have hzcomp : z ∈ connectedComponentIn ((T ∪ c.cut m)ᶜ) x := hx ▸ hzS
    have hsubcomp := (hcap l).subset_connectedComponentIn hzcap hsub
    have hwcomp : w ∈ connectedComponentIn ((T ∪ c.cut m)ᶜ) z := hsubcomp hwcap
    have hwSm : w ∈ c.shadow m := by
      rw [hx, connectedComponentIn_eq hzcomp]
      exact hwcomp
    exact hN₁ (c.shadowNest (le_trans (le_max_left _ _) hm) hwSm)
  obtain ⟨v, hvcap, hvcut⟩ := hmeet
  have hva : dist v a < ε/2 := Metric.mem_ball.mp (hl (subset_closure hvcap))
  have hyv := hN₂ m (le_trans (le_max_right _ _) hm) y hy v hvcut
  apply hball
  apply Metric.mem_ball.mpr
  linarith [dist_triangle y v a]

/-- A small connected carrier neighborhood and a small crosscut
trap the corresponding actual shadow. This is the point-separation
argument, with both actual continua and their intersection explicit. -/
theorem small_crosscut_confines_shadow
    (T : Set Z) (far : Z) (c : ActualShadowChain T far)
    (hTc : IsClosed T) (hT : IsConnected T)
    (hfull : IsPreconnected Tᶜ) (hfarT : far ∉ T)
    (hsep : PlanarPointSeparation (Z := Z))
    (B O N : Set Z) (hBc : IsClosed B) (hB : IsConnected B)
    (hBO : B ⊆ T ∩ O) (hTN : T ∩ N ⊆ B)
    (hOcomp : IsPreconnected Oᶜ) (hfarO : far ∉ O)
    (m : ℕ) (hcut : c.cut m ⊆ O ∩ N) :
    c.shadow m ⊆ O := by
  have hBT : B ⊆ T := fun _ hz => (hBO hz).1
  have hBC : T ∩ (B ∪ c.cut m) = B := by
    ext z
    constructor
    · rintro ⟨hzT, hzB | hzC⟩
      · exact hzB
      · exact hTN ⟨hzT, (hcut hzC).2⟩
    · intro hz
      exact ⟨hBT hz, Or.inl hz⟩
  have hhit : (B ∩ c.cut m).Nonempty := by
    obtain ⟨z, hzT, hzcut⟩ := c.cutContact m
    exact ⟨z, hTN ⟨hzT, (hcut hzcut).2⟩, hzcut⟩
  have hBcut : IsConnected (B ∪ c.cut m) :=
    hB.union hhit (c.cutConnected m)
  have hU : T ∪ (B ∪ c.cut m) = T ∪ c.cut m := by
    ext z
    constructor
    · rintro (hz | hz | hz)
      · exact Or.inl hz
      · exact Or.inl (hBT hz)
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact Or.inl hz
      · exact Or.inr (Or.inr hz)
  have hOsub : B ∪ c.cut m ⊆ O := by
    rintro z (hz | hz)
    · exact (hBO hz).2
    · exact (hcut hz).1
  intro z hz
  by_contra hzO
  obtain ⟨x, hx⟩ := c.shadowComponent m
  have hzcomp : z ∈ connectedComponentIn ((T ∪ c.cut m)ᶜ) x := hx ▸ hz
  have hzT : z ∈ Tᶜ := by
    intro h
    exact (connectedComponentIn_subset _ _ hzcomp) (Or.inl h)
  have h1 := hfull.subset_connectedComponentIn hfarT Subset.rfl hzT
  have hsub : Oᶜ ⊆ (B ∪ c.cut m)ᶜ := fun _ hz hc => hz (hOsub hc)
  have h2 := hOcomp.subset_connectedComponentIn hfarO hsub hzO
  have hInt : IsConnected (T ∩ (B ∪ c.cut m)) := by rw [hBC]; exact hB
  have hzfar := hsep T (B ∪ c.cut m) hTc (hBc.union (c.cutClosed m))
    hT hBcut hInt z far h1 h2
  rw [hU] at hzfar
  have he : c.shadow m = connectedComponentIn ((T ∪ c.cut m)ᶜ) far :=
    hx.trans ((connectedComponentIn_eq hzcomp).trans (connectedComponentIn_eq hzfar).symm)
  have hfar : far ∈ (T ∪ c.cut m)ᶜ := by
    rintro (h | h)
    · exact hfarT h
    · exact hfarO (hcut h).1
  exact c.shadowFar m (he.symm ▸ mem_connectedComponentIn hfar)

/-- All native inputs needed for the relative argument, stated
independently of the desired relative singleton conclusion. The
ambient singleton property refers to the larger filled continuum X. -/
structure RelativeEndGeometry (X T : Set Z) (a far : Z) (A : Type*)
    [MetricSpace A] [CompactSpace A] where
  chain : ActualShadowChain T far
  coord : Z → A
  radii : ℕ → ℝ
  radiiNest : Antitone radii
  radiiPos : ∀ m, 0 < radii m
  radiiSmall : ∀ ε > 0, ∃ m, radii m < ε
  denseExterior : Dense Xᶜ
  carrierSubset : T ⊆ X
  carrierClosed : IsClosed T
  carrierConnected : IsConnected T
  carrierFull : IsPreconnected Tᶜ
  farOutside : far ∉ T
  ambientCapConnected : ∀ θ m, IsPreconnected (ambientCap X coord radii θ m)
  ambientSingleton : ∀ θ, a ∈ chainImpression (ambientCap X coord radii θ) →
    chainImpression (ambientCap X coord radii θ) = {a}
  carrierNeighborhoods : a ∈ T → SmallCarrierNeighborhoods T a
  smallRegions : ∀ ε > 0, ∃ O : Set Z, IsOpen O ∧ a ∈ O ∧
    O ⊆ ball a ε ∧ far ∉ O ∧ IsPreconnected Oᶜ
  planeSeparation : PlanarPointSeparation (Z := Z)

/-- The relative singleton-impression theorem. Neither a singleton
relative impression nor the principal-point property is assumed. -/
theorem relative_impression_singleton
    (X T : Set Z) (a far : Z) (g : RelativeEndGeometry X T a far A)
    (ha : a ∈ chainImpression g.chain.shadow) :
    chainImpression g.chain.shadow = {a} := by
  obtain ⟨θ, hθ, hhit⟩ := common_ambient_cap X T far a g.chain
    g.coord g.radii g.denseExterior g.radiiNest g.radiiPos g.radiiSmall ha
  have hsing := g.ambientSingleton θ hθ
  have hshrink := relative_cuts_shrink_at_ambient_singleton X T far a g.chain
    g.coord g.radii θ g.carrierSubset g.radiiNest
    (g.ambientCapConnected θ) hsing hhit
  apply Subset.antisymm
  · intro z hz
    apply mem_singleton_iff.mpr
    by_contra hne
    have hdist : 0 < dist z a := dist_pos.mpr hne
    obtain ⟨O, hO, haO, hOb, hfarO, hOcomp⟩ :=
      g.smallRegions (dist z a / 2) (by linarith)
    obtain ⟨B, hBc, hBk, hBO, N, hNo, haN, hTN⟩ :=
      g.carrierNeighborhoods (g.chain.impressionCarrier ha) O hO haO
    obtain ⟨m, hm⟩ := hshrink (O ∩ N) (hO.inter hNo) ⟨haO, haN⟩
    have hS := small_crosscut_confines_shadow T far g.chain
      g.carrierClosed g.carrierConnected g.carrierFull g.farOutside g.planeSeparation
      B O N hBc hBk hBO hTN hOcomp hfarO m (hm m le_rfl)
    have hc : closure (g.chain.shadow m) ⊆ closedBall a (dist z a / 2) :=
      closure_minimal (hS.trans (hOb.trans ball_subset_closedBall)) isClosed_closedBall
    have hbad := Metric.mem_closedBall.mp (hc (mem_iInter.mp hz m))
    linarith
  · exact singleton_subset_iff.mpr ha

/-- The ambient cap singleton property is derived from the imported
ambient geometric fiber theorem, not a relative impression input. -/
theorem ambient_singletons_from_fiber_theorem
    {V : Type*} (X : Set Z) (p : X → V) (a : X)
    (hf : p ⁻¹' ({p a} : Set V) = {a})
    (u : Z → A) (r : ℕ → ℝ)
    (hambient : ∀ θ, (a : Z) ∈ chainImpression (ambientCap X u r θ) →
      ∃ y : V, chainImpression (ambientCap X u r θ) ⊆
        (Subtype.val : X → Z) '' (p ⁻¹' ({y} : Set V))) :
    ∀ θ, (a : Z) ∈ chainImpression (ambientCap X u r θ) →
      chainImpression (ambientCap X u r θ) = {(a : Z)} := by
  intro θ ha
  obtain ⟨y, hy⟩ := hambient θ ha
  exact impression_from_singleton_fiber X p a hf _ ha y hy

/-- Native source inputs before the two geometric consequences
(ambient singleton impressions and small relative neighborhoods)
are derived. The quotient is on the genuine filled-set subtype. -/
structure NativeCarrierEndInputs (X : Set Z) (T : Set X) (a : X)
    (far : Z) (A V : Type*) [MetricSpace A] [CompactSpace A]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [LocallyConnectedSpace V] where
  filledCompact : IsCompact X
  carrierClosed : IsClosed T
  carrierConnected : IsConnected T
  quotient : X → V
  quotientContinuous : Continuous quotient
  quotientOnto : Surjective quotient
  quotientFibers : ∀ y, IsPreconnected (quotient ⁻¹' {y})
  fixedFiber : quotient ⁻¹' ({quotient a} : Set V) = {a}
  continuumIntersection : ∀ U W : Set X, IsClosed U → IsClosed W →
    IsConnected U → IsConnected W → IsPreconnected (U ∩ W)
  chain : ActualShadowChain ((Subtype.val : X → Z) '' T) far
  coord : Z → A
  radii : ℕ → ℝ
  radiiNest : Antitone radii
  radiiPos : ∀ m, 0 < radii m
  radiiSmall : ∀ ε > 0, ∃ m, radii m < ε
  denseExterior : Dense Xᶜ
  carrierFull : IsPreconnected (((Subtype.val : X → Z) '' T)ᶜ)
  farOutside : far ∉ (Subtype.val : X → Z) '' T
  capConnected : ∀ θ m, IsPreconnected (ambientCap X coord radii θ m)
  ambientFiber : ∀ θ, (a : Z) ∈ chainImpression (ambientCap X coord radii θ) →
    ∃ y : V, chainImpression (ambientCap X coord radii θ) ⊆
      (Subtype.val : X → Z) '' (quotient ⁻¹' ({y} : Set V))
  smallRegions : ∀ ε > 0, ∃ O : Set Z, IsOpen O ∧ (a : Z) ∈ O ∧
    O ⊆ ball (a : Z) ε ∧ far ∉ O ∧ IsPreconnected Oᶜ
  planeSeparation : PlanarPointSeparation (Z := Z)

/-- Assemble the relative geometry from the imported ambient quotient
and actual primitive crosscut data. Both geometric consequence fields
are proved here, not supplied as additional endpoint hypotheses. -/
def NativeCarrierEndInputs.geometry
    {V : Type*} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [LocallyConnectedSpace V]
    {X : Set Z} {T : Set X} {a : X} {far : Z}
    (d : NativeCarrierEndInputs X T a far A V) :
    RelativeEndGeometry X ((Subtype.val : X → Z) '' T) (a : Z) far A where
  chain := d.chain
  coord := d.coord
  radii := d.radii
  radiiNest := d.radiiNest
  radiiPos := d.radiiPos
  radiiSmall := d.radiiSmall
  denseExterior := d.denseExterior
  carrierSubset := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  carrierClosed := by
    letI : CompactSpace X := isCompact_iff_compactSpace.mp d.filledCompact
    exact (d.carrierClosed.isCompact.image continuous_subtype_val).isClosed
  carrierConnected := d.carrierConnected.image _ continuous_subtype_val.continuousOn
  carrierFull := d.carrierFull
  farOutside := d.farOutside
  ambientCapConnected := d.capConnected
  ambientSingleton := ambient_singletons_from_fiber_theorem X d.quotient a d.fixedFiber
    d.coord d.radii d.ambientFiber
  carrierNeighborhoods := by
    intro haT
    obtain ⟨x, hx, he⟩ := haT
    have heq : x = a := Subtype.ext he
    exact native_small_carrier_neighborhoods X d.filledCompact T d.carrierClosed
      d.carrierConnected a (heq ▸ hx) d.quotient d.quotientContinuous
      d.quotientOnto d.quotientFibers d.fixedFiber d.continuumIntersection
  smallRegions := d.smallRegions
  planeSeparation := d.planeSeparation

/-- The actual relative singleton follows directly from the native
ambient fiber and crosscut data, with no small-neighborhood or
ambient-singleton consequence as an extra argument. -/
theorem native_relative_impression_from_kiwi
    {V : Type*} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [LocallyConnectedSpace V]
    (X : Set Z) (T : Set X) (a : X) (far : Z)
    (d : NativeCarrierEndInputs X T a far A V)
    (ha : (a : Z) ∈ chainImpression d.chain.shadow) :
    chainImpression d.chain.shadow = {(a : Z)} :=
  relative_impression_singleton X ((Subtype.val : X → Z) '' T) a far d.geometry ha


end Physical

section Restriction

variable {Z A U Y : Type*} [MetricSpace Z] [CompactSpace Z]
    [MetricSpace A] [CompactSpace A] [MetricSpace U] [MetricSpace Y]

/-- Actual terminal path tails converge to the declared inner ideal
end, so their common projected footprint lies in its impression.
Injectivity of the physical chart gives the requested hsingle. -/
theorem native_terminal_hsingle
    (X T : Set Z) (far : Z) (j : U → Z) (hj : Continuous j) (hji : Injective j)
    (a : U) (g : RelativeEndGeometry X T (j a) far A)
    (P : Y → U) (S : ℕ → Set Y)
    (hcofinal : ∀ m, ∃ l, j '' (P '' S l) ⊆ g.chain.shadow m)
    (ha : a ∈ endpointFootprint P S) :
    endpointFootprint P S = {a} := by
  have hsub : j '' endpointFootprint P S ⊆ chainImpression g.chain.shadow := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_iInter.mpr
    intro m
    obtain ⟨l, hl⟩ := hcofinal m
    exact closure_mono hl
      (image_closure_subset_closure_image hj ⟨x, mem_iInter.mp hx l, rfl⟩)
  have hI := relative_impression_singleton X T (j a) far g
    (hsub ⟨a, ha, rfl⟩)
  apply Subset.antisymm
  · intro x hx
    have hh := hsub ⟨x, hx, rfl⟩
    rw [hI] at hh
    exact mem_singleton_iff.mpr (hji hh)
  · exact singleton_subset_iff.mpr ha


/-- Source-facing hsingle from primitive native geometry, rather
than from a supplied relative singleton or a supplied principal
point. The whole deduction from the imported ambient fiber is
performed by native_relative_impression_from_kiwi. -/
theorem native_terminal_hsingle_from_kiwi
    {V : Type*} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [LocallyConnectedSpace V]
    (X : Set Z) (T : Set X) (a : X) (far : Z)
    (d : NativeCarrierEndInputs X T a far A V)
    (j : U → Z) (hj : Continuous j) (hji : Injective j)
    (a0 : U) (ha0 : j a0 = (a : Z))
    (P : Y → U) (S : ℕ → Set Y)
    (hcofinal : ∀ m, ∃ l, j '' (P '' S l) ⊆ d.chain.shadow m)
    (ha : a0 ∈ endpointFootprint P S) :
    endpointFootprint P S = {a0} := by
  have hsub : j '' endpointFootprint P S ⊆ chainImpression d.chain.shadow := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_iInter.mpr
    intro m
    obtain ⟨l, hl⟩ := hcofinal m
    exact closure_mono hl
      (image_closure_subset_closure_image hj ⟨x, mem_iInter.mp hx l, rfl⟩)
  have hac : (a : Z) ∈ chainImpression d.chain.shadow := by
    rw [← ha0]
    exact hsub ⟨a0, ha, rfl⟩
  have hs := native_relative_impression_from_kiwi X T a far d hac
  apply Subset.antisymm
  · intro x hx
    have h := hsub ⟨x, hx, rfl⟩
    rw [hs] at h
    have he : j x = (a : Z) := h
    exact mem_singleton_iff.mpr (hji (he.trans ha0.symm))
  · exact singleton_subset_iff.mpr ha

/-- Misses are tested first, so the cutpoint-only class excludes all
missed-contact records. -/
def MissedContact {W : Type*}
    (i : W → U) (M : ℕ → Y → U) (S : ℕ → Set Y)
    (D : Set W) (n : ℕ) : Prop :=
  ∃ k ≤ n, ¬ (endpointFootprint (M k) S ∩ i '' D).Nonempty

/-- The actual cutpoint-only residual is empty. The singleton
terminal footprint is derived inside the proof. -/
theorem native_cutpoint_only_empty {W : Type*}
    (i : W → U) (hi : Injective i) (D : Set W) (a : W) (haD : a ∉ D)
    (M : ℕ → Y → U) (S : ℕ → Set Y) (n : ℕ)
    (X T : Set Z) (far : Z) (j : U → Z) (hj : Continuous j) (hji : Injective j)
    (g : RelativeEndGeometry X T (j (i a)) far A)
    (hcofinal : ∀ m, ∃ l, j '' (M n '' S l) ⊆ g.chain.shadow m) :
    ¬ (¬ MissedContact i M S D n ∧ i a ∈ endpointFootprint (M n) S) := by
  rintro ⟨hno, ha⟩
  have hs := native_terminal_hsingle X T far j hj hji (i a) g (M n) S hcofinal ha
  apply hno
  refine ⟨n, le_rfl, ?_⟩
  rw [hs]
  rintro ⟨z, hz, w, hw, he⟩
  have hza : z = i a := hz
  exact haD ((hi (he.trans hza)) ▸ hw)

/-- The other disjoint part of the original complement, after the
miss and cutpoint-only classes. No connectedness is newly claimed. -/
def DisconnectedRootOnly {W : Type*} [TopologicalSpace W]
    (i : W → U) (M : ℕ → Y → U) (S : ℕ → Set Y)
    (D Q0 L0 : Set W) (a : W) (n : ℕ) : Prop :=
  ¬ MissedContact i M S D n ∧ i a ∉ endpointFootprint (M n) S ∧
    ¬ IsPreconnected L0 ∧ ¬ (endpointFootprint (M n) S ∩ i '' Q0).Nonempty

/-- Exact strict-prefix complement assembly: the kernel excludes the
cutpoint-only class and leaves precisely the two named other classes. -/
theorem strict_prefix_complement_from_remaining {W : Type*} [TopologicalSpace W]
    (F : W → W) (i : W → U) (hi : Injective i) (D Q0 : Set W)
    (L : ℕ → Set W) (a : W) (haD : a ∉ D)
    (M : ℕ → Y → U) (S : ℕ → Set Y) (b n : ℕ)
    (_hn : 0 < n) (_hH : n < b+2)
    (X T : Set Z) (far : Z) (j : U → Z) (hj : Continuous j) (hji : Injective j)
    (g : RelativeEndGeometry X T (j (i a)) far A)
    (hcofinal : ∀ m, ∃ l, j '' (M n '' S l) ⊆ g.chain.shadow m)
    (hmiss : MissedContact i M S D n → ProperParentSelection F i M S L n)
    (hroot : DisconnectedRootOnly i M S D Q0 (L 0) a n →
      ProperParentSelection F i M S L n) :
    ComplementaryParentSelection F i M S D Q0 L a n := by
  classical
  intro hneg
  by_cases hm : MissedContact i M S D n
  · exact hmiss hm
  have ha : i a ∉ endpointFootprint (M n) S := by
    intro h
    exact native_cutpoint_only_empty i hi D a haD M S n X T far j hj hji g hcofinal
      ⟨hm, h⟩
  have hall : ∀ k ≤ n, (endpointFootprint (M k) S ∩ i '' D).Nonempty := by
    intro k hk
    by_contra h
    exact hm ⟨k, hk, h⟩
  have hrootbad : ¬ IsPreconnected (L 0) ∧
      ¬ (endpointFootprint (M n) S ∩ i '' Q0).Nonempty := by
    constructor
    · intro h
      exact hneg ⟨ha, hall, Or.inl h⟩
    · intro h
      exact hneg ⟨ha, hall, Or.inr h⟩
  exact hroot ⟨hm, ha, hrootbad.1, hrootbad.2⟩

/-- The strict-prefix case assembly with only the primitive native
inputs. In particular the relative singleton and the compact
carrier neighborhoods are not hypotheses of this theorem. -/
theorem strict_prefix_complement_from_kiwi {W V : Type*} [TopologicalSpace W]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [LocallyConnectedSpace V]
    (F : W → W) (i : W → U) (hi : Injective i) (D Q0 : Set W)
    (L : ℕ → Set W) (a : W) (haD : a ∉ D)
    (M : ℕ → Y → U) (S : ℕ → Set Y) (b n : ℕ)
    (_hn : 0 < n) (_hH : n < b+2)
    (X : Set Z) (T : Set X) (aX : X) (far : Z)
    (d : NativeCarrierEndInputs X T aX far A V)
    (j : U → Z) (hj : Continuous j) (hji : Injective j)
    (haX : j (i a) = (aX : Z))
    (hcofinal : ∀ m, ∃ l, j '' (M n '' S l) ⊆ d.chain.shadow m)
    (hmiss : MissedContact i M S D n → ProperParentSelection F i M S L n)
    (hroot : DisconnectedRootOnly i M S D Q0 (L 0) a n →
      ProperParentSelection F i M S L n) :
    ComplementaryParentSelection F i M S D Q0 L a n := by
  classical
  intro hneg
  by_cases hm : MissedContact i M S D n
  · exact hmiss hm
  have ha : i a ∉ endpointFootprint (M n) S := by
    intro hac
    have hs := native_terminal_hsingle_from_kiwi X T aX far d
      j hj hji (i a) haX (M n) S hcofinal hac
    apply hm
    refine ⟨n, le_rfl, ?_⟩
    rw [hs]
    rintro ⟨z, hz, w, hw, he⟩
    have hz' : z = i a := hz
    exact haD ((hi (he.trans hz')) ▸ hw)
  have hall : ∀ k ≤ n, (endpointFootprint (M k) S ∩ i '' D).Nonempty := by
    intro k hk
    by_contra h
    exact hm ⟨k, hk, h⟩
  have hrootbad : ¬ IsPreconnected (L 0) ∧
      ¬ (endpointFootprint (M n) S ∩ i '' Q0).Nonempty := by
    constructor
    · intro h
      exact hneg ⟨ha, hall, Or.inl h⟩
    · intro h
      exact hneg ⟨ha, hall, Or.inr h⟩
  exact hroot ⟨hm, ha, hrootbad.1, hrootbad.2⟩


end Restriction
end LoopsStationaryRelativeCutpoint
