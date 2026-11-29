import QuadraticLocalRamification

/-!
# Anchored recognition of declared equal-clock cylinders

The input chart is the literal inverse of the source iterate, and the
declared targets are the interiors of supplied closed pieces, with the
actual equal-clock homeomorphisms. No component identity is a field of
the stage. The marked authorization predicate is kept separate.
-/

namespace LoopsVirtualReachedCylinderAssembly

open Set Function
open LoopsQuadraticTransversality
open LoopsQuadraticCylinderCensus LoopsQuadraticCylinderRamification
open LoopsQuadraticComponentFiberDegree LoopsQuadraticLocalRamification

structure Stage (c : ℂ) (W : Type*) where
  clock : ℕ
  time : ℕ
  root : Set ℂ
  sectionMap : ℂ → ℂ
  rootAnchor : ℂ
  rootAnchor_mem : rootAnchor ∈ root
  root_preconnected : IsPreconnected root
  section_continuous : ContinuousOn sectionMap root
  section_eq : ∀ z ∈ root, (quad c)^[clock] (sectionMap z) = z
  target : Set ℂ
  target_open : IsOpen target
  target_preconnected : IsPreconnected target
  typed : MapsTo ((quad c)^[time]) root target
  localization : Set ℂ
  declared : W → Set ℂ
  declared_preconnected : ∀ w, IsPreconnected (interior (declared w))
  projection : (w : W) → interior (declared w) ≃ₜ target
  projection_eq : ∀ (w : W) (z : interior (declared w)),
    ((projection w z : target) : ℂ) = (quad c)^[clock] z

namespace Stage

variable {c : ℂ} {W : Type*}

def reached (s : Stage c W) : Set ℂ :=
  (quad c)^[s.time] '' (s.sectionMap '' s.root)

def anchor (s : Stage c W) : ℂ :=
  (quad c)^[s.time] (s.sectionMap s.rootAnchor)

def openCylinder (s : Stage c W) (w : W) : Set ℂ :=
  interior (s.declared w)

def forcedGlobal (s : Stage c W) : Set ℂ :=
  connectedComponentIn ((quad c)^[s.clock] ⁻¹' s.target) s.anchor

def localizedPullback (s : Stage c W) : Set ℂ :=
  ((quad c)^[s.clock] ⁻¹' s.target) ∩ s.localization

def forcedLocal (s : Stage c W) : Set ℂ :=
  connectedComponentIn s.localizedPullback s.anchor

/-- A point certificate in the independently declared geometric piece.
No containment of the reached image or component is required. -/
def Anchored (s : Stage c W) (w : W) : Prop :=
  s.anchor ∈ s.openCylinder w ∧ s.openCylinder w ⊆ s.localization

def Exhausted (s : Stage c W) (w : W) : Prop :=
  s.reached ⊆ s.openCylinder w ∧
  s.forcedLocal = s.openCylinder w ∧
  s.forcedGlobal = s.openCylinder w

end Stage

variable {c : ℂ} {W : Type*}

theorem stage_anchor_mem (s : Stage c W) : s.anchor ∈ s.reached := by
  exact ⟨s.sectionMap s.rootAnchor, ⟨s.rootAnchor, s.rootAnchor_mem, rfl⟩, rfl⟩

/-- Instantiate the equal-clock identity of the merged critical-window
module on the actual source chart and propagate a single chosen point. -/
theorem stage_forced_component (s : Stage c W) :
    s.reached ⊆ s.forcedGlobal := by
  have hsec : ∀ z ∈ s.root, returnOrbit c (s.sectionMap z) s.clock = z := by
    intro z hz
    simpa only [returnOrbit_eq_iterate] using s.section_eq z hz
  have hc : IsPreconnected s.reached := by
    unfold Stage.reached
    exact (s.root_preconnected.image s.sectionMap s.section_continuous).image
      _ (quadratic_iterate_proper c s.time).continuous.continuousOn
  have hm : MapsTo ((quad c)^[s.clock]) s.reached s.target := by
    change ∀ z ∈ (quad c)^[s.time] '' (s.sectionMap '' s.root),
      (quad c)^[s.clock] z ∈ s.target
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have he := QuadraticCriticalWindow.reached_projection_identity
      c s.clock s.time s.sectionMap s.root hsec z hz
    have he' : (quad c)^[s.clock] ((quad c)^[s.time] (s.sectionMap z)) =
        (quad c)^[s.time] z := by
      simpa only [returnOrbit_eq_iterate] using he
    rw [he']
    exact s.typed hz
  exact hc.subset_connectedComponentIn (stage_anchor_mem s) hm

theorem stage_projection_maps (s : Stage c W) (w : W) :
    MapsTo ((quad c)^[s.clock]) (s.openCylinder w) s.target := by
  intro z hz
  rw [← s.projection_eq w ⟨z, hz⟩]
  exact (s.projection w ⟨z, hz⟩).property

theorem stage_projection_injective (s : Stage c W) (w : W) :
    InjOn ((quad c)^[s.clock]) (s.openCylinder w) := by
  intro z hz y hy h
  have hh : s.projection w ⟨z, hz⟩ = s.projection w ⟨y, hy⟩ := by
    apply Subtype.ext
    exact (s.projection_eq w ⟨z, hz⟩).trans
      (h.trans (s.projection_eq w ⟨y, hy⟩).symm)
  exact congrArg (fun u : s.openCylinder w => (u : ℂ))
    ((s.projection w).injective hh)

/-- The Jordan-interior component recognition uses actual properness
of the declared projection, not properness of the ambient localization. -/
theorem stage_declared_global (s : Stage c W) (w : W) (x : ℂ)
    (hx : x ∈ s.openCylinder w) :
    connectedComponentIn ((quad c)^[s.clock] ⁻¹' s.target) x =
      s.openCylinder w := by
  have hm := stage_projection_maps s w
  let F : s.openCylinder w → s.target :=
    fun z => ⟨(quad c)^[s.clock] z, hm z.property⟩
  have he : F = s.projection w := by
    funext z
    apply Subtype.ext
    exact (s.projection_eq w z).symm
  have hp : IsProperMap F := by
    rw [he]
    exact (s.projection w).isProperMap
  have hcomp := proper_localization_component_global ((quad c)^[s.clock])
    (s.openCylinder w) s.target (quadratic_iterate_proper c s.clock).continuous
    isOpen_interior s.target_open hm hp x hx
  have hself : connectedComponentIn (s.openCylinder w) x = s.openCylinder w :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      ((s.declared_preconnected w).subset_connectedComponentIn hx Subset.rfl)
  exact hcomp.symm.trans hself

/-- Exact recognition for the reached branch, including the local/global
identification. Only one propagated point, not an entire fiber or the
whole reached component, must be checked against the declared family. -/
theorem stage_anchored_iff_exhausted (s : Stage c W) (w : W) :
    s.Anchored w ↔ s.Exhausted w := by
  constructor
  · intro h
    have hg : s.forcedGlobal = s.openCylinder w :=
      stage_declared_global s w s.anchor h.1
    have hQ : s.openCylinder w ⊆ s.localizedPullback := by
      intro z hz
      exact ⟨stage_projection_maps s w hz, h.2 hz⟩
    have hl : s.forcedLocal = s.openCylinder w := by
      apply Subset.antisymm
      · rw [← hg]
        exact connectedComponentIn_mono s.anchor (fun _ hz => hz.1)
      · exact (s.declared_preconnected w).subset_connectedComponentIn h.1 hQ
    exact ⟨hg ▸ stage_forced_component s, hl, hg⟩
  · intro h
    refine ⟨h.1 (stage_anchor_mem s), ?_⟩
    intro z hz
    have hz' : z ∈ s.forcedLocal := h.2.1.symm ▸ hz
    exact (connectedComponentIn_subset s.localizedPullback s.anchor hz').2

/-- The selected equal-clock projection cannot hide a critical encounter
at any point of the reached image. Its certified local order is one. -/
theorem stage_selected_projection_order_one (s : Stage c W) (w : W)
    (h : s.Anchored w) (z : ℂ) (hz : z ∈ s.reached) :
    localMultiplicity c z s.clock = 1 := by
  have hzQ := ((stage_anchored_iff_exhausted s w).mp h).1 hz
  apply (localMultiplicity_eq_one_iff c z s.clock).mpr
  intro k hk hzero
  exact (quadratic_critical_hit_noninjective c s.clock k (s.openCylinder w)
    isOpen_interior z hzQ hk hzero) (stage_projection_injective s w)

/-- The merged arbitrary-anchor fiber criterion makes univalent
enlargement non-merging without a global regular-value hypothesis. -/
theorem univalent_enlargement_restriction (c : ℂ) (n : ℕ) (U V : Set ℂ)
    (hUV : U ⊆ V) (hUo : IsOpen U) (hUc : IsPreconnected U)
    (x : ℂ) (hx : (quad c)^[n] x ∈ U)
    (hi : InjOn ((quad c)^[n])
      (connectedComponentIn ((quad c)^[n] ⁻¹' V) x)) :
    connectedComponentIn ((quad c)^[n] ⁻¹' V) x ∩
        ((quad c)^[n] ⁻¹' U) =
      connectedComponentIn ((quad c)^[n] ⁻¹' U) x := by
  apply (quadratic_enlargement_no_merger_iff_fiber_eq
    c n U V hUV hUo hUc x hx ((quad c)^[n] x) hx).mp
  ext z
  simp only [mem_localFiber]
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨connectedComponentIn_mono x (preimage_mono hUV) hz, he⟩
  · rintro ⟨hz, he⟩
    have hxV : x ∈ connectedComponentIn ((quad c)^[n] ⁻¹' V) x :=
      mem_connectedComponentIn (hUV hx)
    have hzEq : z = x := hi hz hxV he
    subst z
    exact ⟨mem_connectedComponentIn hx, rfl⟩

/-- On two actually nested reached images at unchanged clock, independently
anchored declared cylinders satisfy the exact restriction identity.
There is no separate component-merger assumption. -/
theorem stage_nested_enlargement {W' : Type*}
    (s : Stage c W) (t : Stage c W') (w : W) (v : W')
    (hs : s.Anchored w) (ht : t.Anchored v)
    (hClock : s.clock = t.clock) (hBase : s.target ⊆ t.target)
    (hImage : s.reached ⊆ t.reached) :
    t.openCylinder v ∩ ((quad c)^[s.clock] ⁻¹' s.target) =
      s.openCylinder w := by
  have hxT : s.anchor ∈ t.openCylinder v :=
    ((stage_anchored_iff_exhausted t v).mp ht).1 (hImage (stage_anchor_mem s))
  have hG0 : connectedComponentIn ((quad c)^[s.clock] ⁻¹' s.target)
      s.anchor = s.openCylinder w := stage_declared_global s w s.anchor hs.1
  have hG1 : connectedComponentIn ((quad c)^[s.clock] ⁻¹' t.target)
      s.anchor = t.openCylinder v := by
    simpa only [hClock] using stage_declared_global t v s.anchor hxT
  have hi : InjOn ((quad c)^[s.clock])
      (connectedComponentIn ((quad c)^[s.clock] ⁻¹' t.target) s.anchor) := by
    rw [hG1, hClock]
    exact stage_projection_injective t v
  have hres := univalent_enlargement_restriction c s.clock s.target t.target
    hBase s.target_open s.target_preconnected s.anchor
    (stage_projection_maps s w hs.1) hi
  rw [hG1, hG0] at hres
  exact hres

/-- The remaining source-facing assertion is point authorization and the
actual native marked predicate on the very same word selector. -/
def NativeMarkedAnchorAuthorization {I : Type*} {Words : I → Type*}
    (s : (i : I) → Stage c (Words i))
    (mark : ((i : I) → Words i) → Prop) : Prop :=
  ∃ word, (∀ i, (s i).Anchored (word i)) ∧ mark word

/-- All demanded geometric clauses, local order, and exact restriction on
nested same-clock enlargement edges, together with the native marks. -/
def NativeReachedExhaustion {I : Type*} {Words : I → Type*}
    (s : (i : I) → Stage c (Words i))
    (mark : ((i : I) → Words i) → Prop) : Prop :=
  ∃ word, (∀ i, (s i).Exhausted (word i)) ∧ mark word ∧
    (∀ i z, z ∈ (s i).reached → localMultiplicity c z (s i).clock = 1) ∧
    (∀ i j, (s i).clock = (s j).clock → (s i).target ⊆ (s j).target →
      (s i).reached ⊆ (s j).reached →
      (s j).openCylinder (word j) ∩ ((quad c)^[(s i).clock] ⁻¹' (s i).target) =
        (s i).openCylinder (word i))

/-- A point/mark certificate is equivalent to the assembled actual
geometric clauses, for every demanded index set and every native
marked predicate. The geometric substatements are proved above. -/
theorem native_reached_decomposition {I : Type*} {Words : I → Type*}
    (s : (i : I) → Stage c (Words i))
    (mark : ((i : I) → Words i) → Prop) :
    NativeMarkedAnchorAuthorization s mark ↔ NativeReachedExhaustion s mark := by
  constructor
  · rintro ⟨word, ha, hm⟩
    refine ⟨word, fun i => (stage_anchored_iff_exhausted (s i) (word i)).mp
      (ha i), hm, ?_, ?_⟩
    · intro i z hz
      exact stage_selected_projection_order_one (s i) (word i) (ha i) z hz
    · intro i j hc hb hi
      exact stage_nested_enlargement (s i) (s j) (word i) (word j)
        (ha i) (ha j) hc hb hi
  · rintro ⟨word, he, hm, _, _⟩
    exact ⟨word, fun i => (stage_anchored_iff_exhausted (s i) (word i)).mpr
      (he i), hm⟩

end LoopsVirtualReachedCylinderAssembly
