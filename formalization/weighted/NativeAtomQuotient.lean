import StationaryGeometricFibers
import QuadraticEscapeFullness

/-!
# Fixed component observations on physical root pullbacks

The observation is fixed by the compact inventory: collapse precisely its
connected components, and leave every point outside it alone. The quotient
is Hausdorff without an assumed finite tree. Its cut directions are computed
on the physical carrier. On the root-pullback record the observation and
every selected arrow are defined by actual quadratic iterates.
-/

namespace LoopsNativeAtomQuotient

open Set Function Topology QuadraticEscape LoopsStationaryFiberDynamics

noncomputable section

section AtomPartition

variable {X : Type*} [TopologicalSpace X]

/-- The complete inventory, including its accumulation components, is a
set in the physical carrier. No quotient or observation is selected. -/
def AtomRel (U : Set X) (x y : X) : Prop :=
  x = y ∨ ∃ (hx : x ∈ U) (hy : y ∈ U),
    ConnectedComponents.mk (⟨x,hx⟩ : U) = ConnectedComponents.mk (⟨y,hy⟩ : U)

def atomSetoid (U : Set X) : Setoid X where
  r := AtomRel U
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with h | ⟨hx,hy,h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy,hx,h.symm⟩
    · intro x y z h k
      rcases h with rfl | ⟨hx,hy,h⟩
      · exact k
      rcases k with rfl | ⟨hy',hz,k⟩
      · exact Or.inr ⟨hx,hy,h⟩
      · exact Or.inr ⟨hx,hz,h.trans k⟩

abbrev AtomQuotient (U : Set X) := Quotient (atomSetoid U)

def atomProjection (U : Set X) : X → AtomQuotient U :=
  @Quotient.mk' _ (atomSetoid U)

theorem atomProjection_eq_iff (U : Set X) (x y : X) :
    atomProjection U x = atomProjection U y ↔ AtomRel U x y :=
  ⟨@Quotient.exact _ (atomSetoid U) x y,
    @Quotient.sound _ (atomSetoid U) x y⟩

theorem atomProjection_continuous (U : Set X) : Continuous (atomProjection U) := by
  change Continuous (@Quotient.mk' _ (atomSetoid U))
  exact continuous_quotient_mk'

theorem atomProjection_surjective (U : Set X) : Surjective (atomProjection U) := by
  intro t
  refine Quotient.inductionOn t ?_
  intro x
  exact ⟨x,rfl⟩

theorem atomProjection_fiber_inside (U : Set X) (x : X) (hx : x ∈ U) :
    atomProjection U ⁻¹' {atomProjection U x} = connectedComponentIn U x := by
  rw [connectedComponentIn_eq_image hx]
  ext y
  change atomProjection U y = atomProjection U x ↔
    y ∈ (Subtype.val : U → X) '' connectedComponent (⟨x,hx⟩ : U)
  rw [atomProjection_eq_iff]
  constructor
  · intro h
    rcases h with h | ⟨hy,_,he⟩
    · subst y
      exact ⟨⟨x,hx⟩,mem_connectedComponent,rfl⟩
    · exact ⟨⟨y,hy⟩,ConnectedComponents.coe_eq_coe'.mp he,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact Or.inr ⟨z.property,hx,ConnectedComponents.coe_eq_coe'.mpr hz⟩

theorem atomProjection_fiber_outside (U : Set X) (x : X) (hx : x ∉ U) :
    atomProjection U ⁻¹' {atomProjection U x} = {x} := by
  ext y
  change atomProjection U y = atomProjection U x ↔ y = x
  rw [atomProjection_eq_iff]
  constructor
  · rintro (h | ⟨_,h,_⟩)
    · exact h
    · exact (hx h).elim
  · exact Or.inl

theorem atomProjection_connected_fibers (U : Set X) (t : AtomQuotient U) :
    IsPreconnected (atomProjection U ⁻¹' {t}) := by
  obtain ⟨x,rfl⟩ := atomProjection_surjective U t
  by_cases hx : x ∈ U
  · rw [atomProjection_fiber_inside U x hx]
    exact isPreconnected_connectedComponentIn
  · rw [atomProjection_fiber_outside U x hx]
    exact isPreconnected_singleton

/-- Compactness of the inventory, not finiteness or a shrinking
estimate, makes the actual atomic equivalence relation closed. -/
theorem atomRel_closed [T2Space X] (U : Set X) (hU : IsCompact U) :
    IsClosed {p : X × X | AtomRel U p.1 p.2} := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let R : Set (U × U) := {p | ConnectedComponents.mk p.1 = ConnectedComponents.mk p.2}
  have hR : IsClosed R := isClosed_eq
    (ConnectedComponents.continuous_coe.comp continuous_fst)
    (ConnectedComponents.continuous_coe.comp continuous_snd)
  let j : U × U → X × X := fun p => (p.1.val,p.2.val)
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have he : {p : X × X | AtomRel U p.1 p.2} =
      {p : X × X | p.1 = p.2} ∪ j '' R := by
    ext p
    constructor
    · intro hp
      rcases hp with h | ⟨hx,hy,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨(⟨p.1,hx⟩,⟨p.2,hy⟩),h,by cases p; rfl⟩
    · rintro (h | ⟨z,hz,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨z.1.property,z.2.property,hz⟩
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (hR.isCompact.image hj).isClosed

theorem atomProjection_closed [CompactSpace X] [T2Space X]
    (U : Set X) (hU : IsCompact U) : IsClosedMap (atomProjection U) := by
  intro F hF
  let R : Set (X × X) := {p | AtomRel U p.1 p.2}
  have he : atomProjection U ⁻¹' (atomProjection U '' F) =
      Prod.snd '' (R ∩ Prod.fst ⁻¹' F) := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨(x,y),⟨(atomProjection_eq_iff U x y).mp hxy,hx⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,hp.2,(atomProjection_eq_iff U _ _).mpr hp.1⟩
  have hq : IsQuotientMap (atomProjection U) := by
    change IsQuotientMap (@Quotient.mk' _ (atomSetoid U))
    exact isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isClosed_preimage.mp
  rw [he]
  exact (((atomRel_closed U hU).inter (hF.preimage continuous_fst)).isCompact.image
    continuous_snd).isClosed

/-- Hausdorffness of this prescribed quotient on a compact carrier.
The proof uses closed saturation and normal separation of the two
actual fibers; it does not posit a Hausdorff realization. -/
theorem atomQuotient_t2 [CompactSpace X] [T2Space X]
    (U : Set X) (hU : IsCompact U) : T2Space (AtomQuotient U) := by
  have hclosed := atomProjection_closed U hU
  let p := atomProjection U
  have hf (x : X) : IsClosed (p ⁻¹' {p x}) := by
    have he : p ⁻¹' {p x} = (fun y : X => (y,x)) ⁻¹'
        {z : X × X | AtomRel U z.1 z.2} := by
      ext y
      exact atomProjection_eq_iff U y x
    rw [he]
    exact (atomRel_closed U hU).preimage (continuous_id.prodMk continuous_const)
  constructor
  intro t s hts
  obtain ⟨x,rfl⟩ := atomProjection_surjective U t
  obtain ⟨y,rfl⟩ := atomProjection_surjective U s
  have hd : Disjoint (p ⁻¹' {p x}) (p ⁻¹' {p y}) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hts ((show p z = p x from hz).symm.trans (show p z = p y from hz'))
  obtain ⟨A,B,hA,hB,hx,hy,hAB⟩ := normal_separation (hf x) (hf y) hd
  refine ⟨(p '' Aᶜ)ᶜ,(p '' Bᶜ)ᶜ,
    (hclosed _ hA.isClosed_compl).isOpen_compl,
    (hclosed _ hB.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨z,hz,hzx⟩
    exact hz (hx hzx)
  · rintro ⟨z,hz,hzy⟩
    exact hz (hy hzy)
  · apply Set.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨z,rfl⟩ := atomProjection_surjective U v
    have hzA : z ∈ A := by
      by_contra hn
      exact hv ⟨z,hn,rfl⟩
    have hzB : z ∈ B := by
      by_contra hn
      exact hv' ⟨z,hn,rfl⟩
    exact (Set.disjoint_left.mp hAB) hzA hzB

theorem atomQuotient_compact [CompactSpace X] (U : Set X) :
    CompactSpace (AtomQuotient U) :=
  Function.Surjective.compactSpace (atomProjection_continuous U)
    (atomProjection_surjective U)

/-- The observation respects the physical atom inventory under any
continuous arrow sending inventory into inventory. No compatibility
of a chosen quotient map is a premise. -/
theorem atomRel_map {Y : Type*} [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : X → Y) (hf : Continuous f)
    (hm : MapsTo f U V) {x y : X} (h : AtomRel U x y) :
    AtomRel V (f x) (f y) := by
  rcases h with rfl | ⟨hx,hy,he⟩
  · exact Or.inl rfl
  · let g : U → V := fun z => ⟨f z.val,hm z.property⟩
    have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
    exact Or.inr ⟨hm hx,hm hy,
      congrArg hg.connectedComponentsMap he⟩

/-- The actual descended map between fixed observations. -/
def atomMap {Y : Type*} [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : X → Y) (hf : Continuous f)
    (hm : MapsTo f U V) : AtomQuotient U → AtomQuotient V :=
  Quotient.lift (atomProjection V ∘ f) (by
    intro x y h
    exact (atomProjection_eq_iff V _ _).mpr (atomRel_map U V f hf hm h))

theorem atomMap_commutes {Y : Type*} [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : X → Y) (hf : Continuous f)
    (hm : MapsTo f U V) (x : X) :
    atomMap U V f hf hm (atomProjection U x) = atomProjection V (f x) := rfl

theorem atomMap_continuous {Y : Type*} [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : X → Y) (hf : Continuous f)
    (hm : MapsTo f U V) : Continuous (atomMap U V f hf hm) :=
  ((atomProjection_continuous V).comp hf).quotient_lift _

/-- The preimage of every connected subset of the quotient is connected
in the physical carrier (including subsets that are not closed). -/
theorem atomProjection_preimage_preconnected [CompactSpace X] [T2Space X]
    (U : Set X) (hU : IsCompact U) (S : Set (AtomQuotient U))
    (hS : IsPreconnected S) : IsPreconnected (atomProjection U ⁻¹' S) := by
  let p := atomProjection U
  have hclosed := atomProjection_closed U hU
  apply isPreconnected_closed_iff.mpr
  intro A B hA hB hcover hleft hright
  have hcover' : S ⊆ p '' A ∪ p '' B := by
    intro v hv
    obtain ⟨x,rfl⟩ := atomProjection_surjective U v
    rcases hcover hv with ha | hb
    · exact Or.inl ⟨x,ha,rfl⟩
    · exact Or.inr ⟨x,hb,rfl⟩
  obtain ⟨x,hx,hxA⟩ := hleft
  obtain ⟨y,hy,hyB⟩ := hright
  obtain ⟨v,hv,hvA,hvB⟩ := (isPreconnected_closed_iff.mp hS)
    (p '' A) (p '' B) (hclosed A hA) (hclosed B hB) hcover'
    ⟨p x,hx,x,hxA,rfl⟩ ⟨p y,hy,y,hyB,rfl⟩
  obtain ⟨a,ha,ha'⟩ := hvA
  obtain ⟨b,hb,hb'⟩ := hvB
  have hsub : p ⁻¹' {v} ⊆ A ∪ B := by
    intro z hz
    exact hcover (show p z ∈ S from (show p z = v from hz).symm ▸ hv)
  obtain ⟨z,hz,hzA,hzB⟩ := (isPreconnected_closed_iff.mp
    (atomProjection_connected_fibers U v)) A B hA hB hsub
    ⟨a,ha',ha⟩ ⟨b,hb',hb⟩
  refine ⟨z,?_,hzA,hzB⟩
  change p z ∈ S
  rwa [show p z = v from hz]

/-- Exact component correspondence on any saturated cut. In particular
directions at a contracted atom can be computed in its physical
complement rather than searched for in an unknown target tree. -/
theorem atomProjection_component_pullback [CompactSpace X] [T2Space X]
    (U : Set X) (hU : IsCompact U) (S : Set (AtomQuotient U))
    (x : X) (hx : atomProjection U x ∈ S) :
    connectedComponentIn (atomProjection U ⁻¹' S) x =
      atomProjection U ⁻¹' connectedComponentIn S (atomProjection U x) := by
  let p := atomProjection U
  apply Subset.antisymm
  · have hsub : p '' connectedComponentIn (p ⁻¹' S) x ⊆ S := by
      rintro _ ⟨z,hz,rfl⟩
      change z ∈ p ⁻¹' S
      exact connectedComponentIn_subset (p ⁻¹' S) x hz
    have hconn : IsPreconnected (p '' connectedComponentIn (p ⁻¹' S) x) :=
      isPreconnected_connectedComponentIn.image p
        (atomProjection_continuous U).continuousOn
    have hhit : p x ∈ p '' connectedComponentIn (p ⁻¹' S) x :=
      ⟨x,mem_connectedComponentIn hx,rfl⟩
    intro z hz
    exact hconn.subset_connectedComponentIn hhit hsub ⟨z,hz,rfl⟩
  · have hsub : p ⁻¹' connectedComponentIn S (p x) ⊆ p ⁻¹' S :=
      preimage_mono (connectedComponentIn_subset _ _)
    have hconn := atomProjection_preimage_preconnected U hU
      (connectedComponentIn S (p x)) isPreconnected_connectedComponentIn
    exact hconn.subset_connectedComponentIn (mem_connectedComponentIn hx) hsub

/-- At an actual inventory component, two physical side witnesses
lead to the same quotient cut component exactly when they lie in
the same physical complement component. This is an exact test for
surviving tree directions, not a claim about external prime-end
identification. -/
theorem atom_cut_direction_iff [CompactSpace X] [T2Space X]
    (U : Set X) (hU : IsCompact U) (a : X) (ha : a ∈ U)
    (x y : X) (hx : x ∉ connectedComponentIn U a) :
    atomProjection U y ∈
      connectedComponentIn ({atomProjection U a}ᶜ) (atomProjection U x) ↔
      y ∈ connectedComponentIn ((connectedComponentIn U a)ᶜ) x := by
  have he : atomProjection U ⁻¹' ({atomProjection U a}ᶜ) =
      (connectedComponentIn U a)ᶜ := by
    rw [preimage_compl,atomProjection_fiber_inside U a ha]
  have hx' : atomProjection U x ∈ ({atomProjection U a}ᶜ : Set (AtomQuotient U)) := by
    change x ∈ atomProjection U ⁻¹' ({atomProjection U a}ᶜ)
    rwa [he]
  have h := atomProjection_component_pullback U hU _ x hx'
  rw [he] at h
  rw [h]
  rfl

end AtomPartition

section NativeRootPullbacks

/-- Exact physical record from root_pullback_virtual_carrier, §2–3.
The full root and the complete compact inventory are physical sets;
the stages below are the actual selected inverse components. We do
not assume a finite quotient or a marking realization. -/
structure RootRecord where
  c : ℂ
  root : Set ℂ
  inventory : Set ℂ
  compact_root : IsCompact root
  connected_root : IsConnected root
  root_in_filled : root ⊆ quadraticFilled c
  compact_inventory : IsCompact inventory
  inventory_in_root : inventory ⊆ root

variable (R : RootRecord)

def stageBase (d : ℕ) : Set ℂ := orbit R.c d ⁻¹' R.root

def carrier (d : ℕ) (a : stageBase R d) : Set ℂ :=
  connectedComponentIn (stageBase R d) a.val

def stageInventory (d : ℕ) (a : stageBase R d) : Set (carrier R d a) :=
  (fun z : carrier R d a => orbit R.c d z.val) ⁻¹' R.inventory

theorem orbit_fixed_continuous (c : ℂ) (d : ℕ) : Continuous (orbit c d) :=
  (orbit_continuous d).comp (continuous_const.prodMk continuous_id)

theorem orbit_in_filled_iff (c : ℂ) (d : ℕ) (z : ℂ) :
    orbit c d z ∈ quadraticFilled c ↔ z ∈ quadraticFilled c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (orbit c d z)^2+c ∈ quadraticFilled c ↔ z ∈ quadraticFilled c
    exact (quadratic_filled_complete_invariant c _).trans ih

theorem stageBase_compact (d : ℕ) : IsCompact (stageBase R d) := by
  have hc : IsClosed (stageBase R d) :=
    R.compact_root.isClosed.preimage (orbit_fixed_continuous R.c d)
  apply (quadratic_filled_compact R.c).of_isClosed_subset hc
  intro z hz
  exact (orbit_in_filled_iff R.c d z).mp (R.root_in_filled hz)

theorem carrier_compact (d : ℕ) (a : stageBase R d) :
    IsCompact (carrier R d a) := by
  letI : CompactSpace (stageBase R d) := isCompact_iff_compactSpace.mp
    (stageBase_compact R d)
  rw [carrier,connectedComponentIn_eq_image a.property]
  exact (isClosed_connectedComponent.isCompact : IsCompact (connectedComponent a)).image
    continuous_subtype_val

theorem carrier_connected (d : ℕ) (a : stageBase R d) :
    IsConnected (carrier R d a) :=
  isConnected_connectedComponentIn_iff.mpr a.property

theorem stageInventory_compact (d : ℕ) (a : stageBase R d) :
    IsCompact (stageInventory R d a) := by
  letI : CompactSpace (carrier R d a) := isCompact_iff_compactSpace.mp
    (carrier_compact R d a)
  exact (R.compact_inventory.isClosed.preimage
    ((orbit_fixed_continuous R.c d).comp continuous_subtype_val)).isCompact

/-- The actual root-pullback observation is fixed by the root record and
the selected component. No arbitrary observation or homeomorphism
appears in this definition. -/
abbrev StageQuotient (d : ℕ) (a : stageBase R d) :=
  AtomQuotient (stageInventory R d a)

def stageProjection (d : ℕ) (a : stageBase R d) :
    carrier R d a → StageQuotient R d a :=
  atomProjection (stageInventory R d a)

theorem stage_quotient_hausdorff (d : ℕ) (a : stageBase R d) :
    T2Space (StageQuotient R d a) := by
  letI : CompactSpace (carrier R d a) := isCompact_iff_compactSpace.mp
    (carrier_compact R d a)
  exact atomQuotient_t2 _ (stageInventory_compact R d a)

theorem stage_quotient_compact (d : ℕ) (a : stageBase R d) :
    CompactSpace (StageQuotient R d a) := by
  letI : CompactSpace (carrier R d a) := isCompact_iff_compactSpace.mp
    (carrier_compact R d a)
  exact atomQuotient_compact _

theorem stage_quotient_fibers (d : ℕ) (a : stageBase R d) :
    Continuous (stageProjection R d a) ∧ Surjective (stageProjection R d a) ∧
      ∀ t : StageQuotient R d a, IsPreconnected (stageProjection R d a ⁻¹' {t}) :=
  ⟨atomProjection_continuous _,atomProjection_surjective _,
    atomProjection_connected_fibers _⟩

/-- The one-step parent of a selected component has the physical image
of its anchor as anchor, as required by the source routing certificate. -/
def parentAnchor (d : ℕ) (a : stageBase R (d+1)) : stageBase R d :=
  ⟨a.val^2+R.c,by
    change orbit R.c d (a.val^2+R.c) ∈ R.root
    rw [orbit_shift]
    exact a.property⟩

theorem parent_maps (d : ℕ) (a : stageBase R (d+1)) :
    MapsTo (fun z : ℂ => z^2+R.c) (carrier R (d+1) a)
      (carrier R d (parentAnchor R d a)) := by
  let f : ℂ → ℂ := fun z => z^2+R.c
  have hf : Continuous f := (continuous_id.pow 2).add continuous_const
  have hsub : f '' stageBase R (d+1) ⊆ stageBase R d := by
    rintro _ ⟨z,hz,rfl⟩
    change orbit R.c d (z^2+R.c) ∈ R.root
    rw [orbit_shift]
    exact hz
  intro z hz
  exact connectedComponentIn_mono _ hsub
    (hf.mapsTo_connectedComponentIn a.property hz)

def parentMap (d : ℕ) (a : stageBase R (d+1)) :
    carrier R (d+1) a → carrier R d (parentAnchor R d a) :=
  fun z => ⟨z.val^2+R.c,parent_maps R d a z.property⟩

theorem parentMap_continuous (d : ℕ) (a : stageBase R (d+1)) :
    Continuous (parentMap R d a) :=
  ((continuous_subtype_val.pow 2).add continuous_const).subtype_mk _

theorem parentMap_inventory (d : ℕ) (a : stageBase R (d+1)) :
    MapsTo (parentMap R d a) (stageInventory R (d+1) a)
      (stageInventory R d (parentAnchor R d a)) := by
  intro z hz
  change orbit R.c d (z.val^2+R.c) ∈ R.inventory
  rw [orbit_shift]
  exact hz

/-- The selected domains are the entire physical pullback components.
The actual one-step arrows descend on the fixed inventory partition. -/
def quotientParent (d : ℕ) (a : stageBase R (d+1)) :
    StageQuotient R (d+1) a → StageQuotient R d (parentAnchor R d a) :=
  atomMap _ _ (parentMap R d a) (parentMap_continuous R d a)
    (parentMap_inventory R d a)

theorem quotientParent_continuous (d : ℕ) (a : stageBase R (d+1)) :
    Continuous (quotientParent R d a) :=
  atomMap_continuous _ _ _ _ _

theorem quotientParent_physical (d : ℕ) (a : stageBase R (d+1))
    (z : carrier R (d+1) a) :
    quotientParent R d a (stageProjection R (d+1) a z) =
      stageProjection R d (parentAnchor R d a) (parentMap R d a z) :=
  rfl

/-- Fixed physical observations already respect every selected arrow.
The history relation adds no identifications or splits: for each
parent step equal observations give equal next observations. -/
theorem native_parent_history_stable (d : ℕ) (a : stageBase R (d+1))
    (x y : carrier R (d+1) a)
    (h : stageProjection R (d+1) a x = stageProjection R (d+1) a y) :
    stageProjection R d (parentAnchor R d a) (parentMap R d a x) =
      stageProjection R d (parentAnchor R d a) (parentMap R d a y) := by
  rw [← quotientParent_physical R d a x,← quotientParent_physical R d a y,h]

end NativeRootPullbacks

end
end LoopsNativeAtomQuotient

/-!
# Canonical interval coordinate and physical gate test

On the real spine of the source-defined 3/9 decoration example, the
complete compact atom inventory determines a continuous gap-integral
coordinate. Its fibers are exactly the fixed inventory partition, so
the tree realization is constructed rather than quantified over.
-/

namespace LoopsNativeIntervalAtomQuotient

open Set Function Topology MeasureTheory
open LoopsNativeAtomQuotient

noncomputable section

def gapWeight (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if S.Nonempty then Metric.infDist x S else 1

theorem gapWeight_continuous (S : Set ℝ) : Continuous (gapWeight S) := by
  classical
  by_cases h : S.Nonempty
  · have he : gapWeight S = (fun x : ℝ => Metric.infDist x S) := by
      funext x
      simp [gapWeight,h]
    rw [he]
    exact Metric.continuous_infDist_pt S
  · have he : gapWeight S = (fun _ : ℝ => (1 : ℝ)) := by
      funext x
      simp [gapWeight,h]
    rw [he]
    exact continuous_const

theorem gapWeight_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ gapWeight S x := by
  classical
  by_cases h : S.Nonempty <;> simp [gapWeight,h,Metric.infDist_nonneg]

theorem gapWeight_zero_iff (S : Set ℝ) (hS : IsClosed S) (x : ℝ) :
    gapWeight S x = 0 ↔ x ∈ S := by
  classical
  by_cases h : S.Nonempty
  · simpa [gapWeight,h] using (hS.mem_iff_infDist_zero h (x := x)).symm
  · have hn : x ∉ S := fun hx => h ⟨x,hx⟩
    simp [gapWeight,h,hn]

/-- This is determined by the physical gap set, including when the
inventory is empty. No candidate tree coordinate is an input. -/
def gapCoordinate (S : Set ℝ) (l x : ℝ) : ℝ :=
  ∫ t in l..x, gapWeight S t

theorem gapCoordinate_continuous (S : Set ℝ) (l : ℝ) :
    Continuous (gapCoordinate S l) :=
  intervalIntegral.continuous_primitive
    (fun a b => (gapWeight_continuous S).intervalIntegrable a b) l

theorem gapCoordinate_mono (S : Set ℝ) (l : ℝ) :
    Monotone (gapCoordinate S l) := by
  intro x y hxy
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((gapWeight_continuous S).intervalIntegrable (μ := volume) l x)
    ((gapWeight_continuous S).intervalIntegrable (μ := volume) x y)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy
    (gapWeight_nonneg S)
  change gapCoordinate S l x ≤ gapCoordinate S l y
  unfold gapCoordinate
  linarith

/-- A nontrivial subinterval is collapsed if and only if it lies
entirely in the actual compact inventory. This is the exact physical
collision test, not an assumed monotonicity of an unknown quotient. -/
theorem gapCoordinate_eq_iff (S : Set ℝ) (hS : IsClosed S) (l x y : ℝ)
    (hxy : x ≤ y) :
    gapCoordinate S l x = gapCoordinate S l y ↔
      x = y ∨ Icc x y ⊆ S := by
  have he : gapCoordinate S l x + (∫ t in x..y, gapWeight S t) =
      gapCoordinate S l y :=
    intervalIntegral.integral_add_adjacent_intervals
      ((gapWeight_continuous S).intervalIntegrable l x)
      ((gapWeight_continuous S).intervalIntegrable x y)
  constructor
  · intro h
    by_cases h' : x = y
    · exact Or.inl h'
    · right
      intro t ht
      by_contra hn
      have hp : 0 < gapWeight S t :=
        lt_of_le_of_ne (gapWeight_nonneg S t)
          (Ne.symm (fun hz => hn ((gapWeight_zero_iff S hS t).1 hz)))
      have hi : 0 < ∫ s in x..y, gapWeight S s :=
        intervalIntegral.integral_pos (lt_of_le_of_ne hxy h')
          (gapWeight_continuous S).continuousOn
          (fun u _ => gapWeight_nonneg S u) ⟨t,ht,hp⟩
      linarith
  · rintro (rfl | hsub)
    · rfl
    · have hz : (∫ t in x..y, gapWeight S t) = 0 := by
        calc
          (∫ t in x..y, gapWeight S t) = ∫ _ in x..y, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hxy] at ht
            exact (gapWeight_zero_iff S hS t).2 (hsub ht)
          _ = 0 := intervalIntegral.integral_zero
      linarith

section Interval

variable {l r : ℝ}

def realInventory (U : Set (Icc l r)) : Set ℝ :=
  (Subtype.val : Icc l r → ℝ) '' U

theorem realInventory_closed (U : Set (Icc l r)) (hU : IsCompact U) :
    IsClosed (realInventory U) :=
  (hU.image continuous_subtype_val).isClosed

theorem interval_atomRel_iff (U : Set (Icc l r)) (x y : Icc l r)
    (hxy : x.val ≤ y.val) :
    AtomRel U x y ↔ x = y ∨ Icc x.val y.val ⊆ realInventory U := by
  constructor
  · rintro (h | ⟨hx,hy,he⟩)
    · exact Or.inl h
    · right
      let f : U → ℝ := fun z => z.val.val
      have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
      have hc : IsPreconnected (f '' connectedComponent (⟨x,hx⟩ : U)) :=
        isPreconnected_connectedComponent.image _ hf.continuousOn
      have hyc : (⟨y,hy⟩ : U) ∈ connectedComponent (⟨x,hx⟩ : U) :=
        ConnectedComponents.coe_eq_coe'.mp he.symm
      have hI : Icc x.val y.val ⊆ f '' connectedComponent (⟨x,hx⟩ : U) :=
        hc.Icc_subset ⟨⟨x,hx⟩,mem_connectedComponent,rfl⟩ ⟨⟨y,hy⟩,hyc,rfl⟩
      intro t ht
      obtain ⟨z,_,rfl⟩ := hI ht
      exact ⟨z.val,z.property,rfl⟩
  · rintro (h | hI)
    · exact Or.inl h
    · let j : Icc x.val y.val → Icc l r := fun z =>
        ⟨z.val,⟨x.property.1.trans z.property.1,z.property.2.trans y.property.2⟩⟩
      have hj : Continuous j := continuous_subtype_val.subtype_mk _
      letI : PreconnectedSpace (Icc x.val y.val) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have hconn : IsPreconnected (range j) := isPreconnected_range hj
      have hxj : x ∈ range j := ⟨⟨x.val,le_rfl,hxy⟩,rfl⟩
      have hyj : y ∈ range j := ⟨⟨y.val,hxy,le_rfl⟩,rfl⟩
      have hsub : range j ⊆ U := by
        rintro _ ⟨z,rfl⟩
        obtain ⟨u,hu,he⟩ := hI z.property
        have he' : u = j z := Subtype.ext he
        rwa [he'] at hu
      have hxU := hsub hxj
      have hmem := hconn.subset_connectedComponentIn hxj hsub hyj
      have hp : atomProjection U y = atomProjection U x := by
        change y ∈ atomProjection U ⁻¹' {atomProjection U x}
        rw [atomProjection_fiber_inside U x hxU]
        exact hmem
      exact (atomProjection_eq_iff U x y).mp hp.symm

theorem interval_coordinate_exact (U : Set (Icc l r)) (hU : IsCompact U)
    (x y : Icc l r) :
    gapCoordinate (realInventory U) l x.val = gapCoordinate (realInventory U) l y.val ↔
      atomProjection U x = atomProjection U y := by
  have hc := realInventory_closed U hU
  have hordered (a b : Icc l r) (hab : a.val ≤ b.val) :
      gapCoordinate (realInventory U) l a.val = gapCoordinate (realInventory U) l b.val ↔
        atomProjection U a = atomProjection U b := by
    rw [gapCoordinate_eq_iff _ hc _ _ _ hab,atomProjection_eq_iff,
      interval_atomRel_iff U a b hab]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr h
  rcases le_total x.val y.val with h | h
  · exact hordered x y h
  · exact ⟨fun h' => ((hordered y x h).1 h'.symm).symm,
      fun h' => ((hordered y x h).2 h'.symm).symm⟩

def intervalTarget (U : Set (Icc l r)) : Set ℝ :=
  Icc (gapCoordinate (realInventory U) l l) (gapCoordinate (realInventory U) l r)

def intervalCoordinate (U : Set (Icc l r)) (x : Icc l r) : intervalTarget U :=
  ⟨gapCoordinate (realInventory U) l x.val,
    ⟨gapCoordinate_mono _ _ x.property.1,gapCoordinate_mono _ _ x.property.2⟩⟩

theorem intervalCoordinate_continuous (U : Set (Icc l r)) :
    Continuous (intervalCoordinate U) :=
  ((gapCoordinate_continuous _ _).comp continuous_subtype_val).subtype_mk _

theorem intervalCoordinate_surjective (U : Set (Icc l r)) (hlr : l ≤ r) :
    Surjective (intervalCoordinate U) := by
  let f := gapCoordinate (realInventory U) l
  have hconn : IsPreconnected (f '' Icc l r) :=
    isPreconnected_Icc.image _ (gapCoordinate_continuous _ _).continuousOn
  have hcover : Icc (f l) (f r) ⊆ f '' Icc l r :=
    hconn.Icc_subset ⟨l,⟨le_rfl,hlr⟩,rfl⟩ ⟨r,⟨hlr,le_rfl⟩,rfl⟩
  intro t
  obtain ⟨z,hz,hzt⟩ := hcover t.property
  exact ⟨⟨z,hz⟩,Subtype.ext hzt⟩

/-- The fixed inventory quotient is an actual compact interval.
The homeomorphism is constructed from the gap integral, not chosen
as an additional geometric hypothesis. -/
theorem fixed_interval_quotient (U : Set (Icc l r)) (hU : IsCompact U)
    (hlr : l ≤ r) :
    ∃ e : AtomQuotient U ≃ₜ intervalTarget U,
      ∀ x, e (atomProjection U x) = intervalCoordinate U x := by
  let f : AtomQuotient U → intervalTarget U := Quotient.lift (intervalCoordinate U)
    (by
      intro x y h
      exact Subtype.ext ((interval_coordinate_exact U hU x y).2
        ((atomProjection_eq_iff U x y).2 h)))
  have hf : Continuous f := (intervalCoordinate_continuous U).quotient_lift _
  have hbij : Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := atomProjection_surjective U a
      obtain ⟨y,rfl⟩ := atomProjection_surjective U b
      apply (interval_coordinate_exact U hU x y).1
      exact congrArg Subtype.val hab
    · intro t
      obtain ⟨x,rfl⟩ := intervalCoordinate_surjective U hlr t
      exact ⟨atomProjection U x,rfl⟩
  letI : CompactSpace (Icc l r) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (AtomQuotient U) := atomQuotient_compact U
  let e := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  exact ⟨e,fun _ => rfl⟩

/-- Nondegeneracy comes from a physical gap, not a presumed two-label
factor or a prescribed target edge. -/
theorem fixed_interval_nontrivial (U : Set (Icc l r)) (hU : IsCompact U)
    (hlr : l < r) (hgap : ∃ z ∈ Icc l r, z ∉ realInventory U) :
    gapCoordinate (realInventory U) l l < gapCoordinate (realInventory U) l r := by
  apply lt_of_le_of_ne (gapCoordinate_mono _ _ hlr.le)
  intro he
  rcases (gapCoordinate_eq_iff _ (realInventory_closed U hU) l l r hlr.le).1 he with h | h
  · exact hlr.ne h
  · obtain ⟨z,hz,hn⟩ := hgap
    exact hn (h hz)

/-- For a finite declared root gate list, its source landing and
ordered side determine the flag signature; there is no chosen
quotient observation. The test below is a literal interval test on
the physical inventory. Endpoint side validity is separate. -/
def gateSignature {G : Type*} (U : Set (Icc l r))
    (land : G → Icc l r) (side : G → Bool) (g : G) :
    AtomQuotient U × Bool :=
  (atomProjection U (land g),side g)

theorem fixed_gate_signature_iff {G : Type*} (U : Set (Icc l r))
    (land : G → Icc l r) (side : G → Bool) :
    Injective (gateSignature U land side) ↔
      ∀ g h : G, (land g).val ≤ (land h).val → side g = side h →
        (land g = land h ∨ Icc (land g).val (land h).val ⊆ realInventory U) →
        g = h := by
  constructor
  · intro hi g h hle hs hf
    apply hi
    exact Prod.ext ((atomProjection_eq_iff U _ _).2
      ((interval_atomRel_iff U _ _ hle).2 hf)) hs
  · intro hc g h he
    have hp : atomProjection U (land g) = atomProjection U (land h) :=
      congrArg Prod.fst he
    have hs : side g = side h := congrArg Prod.snd he
    rcases le_total (land g).val (land h).val with hle | hle
    · exact hc g h hle hs
        ((interval_atomRel_iff U _ _ hle).1 ((atomProjection_eq_iff U _ _).1 hp))
    · exact (hc h g hle hs.symm
        ((interval_atomRel_iff U _ _ hle).1 ((atomProjection_eq_iff U _ _).1 hp.symm))).symm

end Interval
end
end LoopsNativeIntervalAtomQuotient

/-!
# Fixed history of the physical real 3/9 direct-decoration spine

The source geometry is the actual real spine of the Kahn–Lyubich
second puzzle in the accepted 3/9 tip construction. The terminal
packet endpoints are physical critical orbit entries, and the
branches have the actual sixth iterate as inverse. The complete
inventory is constructed from the finite physical cylinder approximants.
The six intrinsic graph access records are kept distinct from the
unconstructed future Wave access inventory.
-/

namespace LoopsNativeTipHistory

open Set Function Topology QuadraticEscape LoopsStationaryFiberDynamics
open LoopsNativeAtomQuotient LoopsNativeIntervalAtomQuotient

noncomputable section

def tipOrbit (c : ℝ) (n : ℕ) : ℝ :=
  (orbit (c : ℂ) n 0).re

def terminalLo (c : ℝ) : ℝ := min (tipOrbit c 9) (tipOrbit c 18)
def terminalHi (c : ℝ) : ℝ := max (tipOrbit c 9) (tipOrbit c 18)

abbrev Spine (a : ℝ) := Icc (-a) a

def terminalPacket (c a : ℝ) : Set (Spine a) :=
  (Subtype.val : Spine a → ℝ) ⁻¹' Icc (terminalLo c) (terminalHi c)

/-- The exact physical source fields of the 3/9 direct-decoration
spine, as in the accepted audit sections 4 and 6. Existence of the
source puzzle and its real inverse branches is the cited analytic
input; there is no candidate observation, abstract Native predicate,
or finite target in the record. -/
structure TipSpine where
  c : ℝ
  a : ℝ
  positive_a : 0 < a
  dividing_bracket : (3 : ℝ) / 32 < a ∧ a < 1 / 10
  dividing_fixed : orbit (c : ℂ) 3 (a : ℂ) = (a : ℂ)
  parameter_bracket :
    (-607918036626757496169199575185708826140 : ℝ) / 2^128 < c ∧
    c < (-607918036626757496169199575185708826139 : ℝ) / 2^128
  tip_equation : orbit (c : ℂ) 18 0 = -orbit (c : ℂ) 9 0
  root_nontrivial : terminalLo c < terminalHi c
  root_inside : -a < terminalLo c ∧ terminalHi c < a
  spine_filled : ∀ z : Spine a, (z.val : ℂ) ∈ quadraticFilled (c : ℂ)
  branch : Bool → Spine a → Spine a
  branch_continuous : ∀ k, Continuous (branch k)
  branch_inverse : ∀ k (x : Spine a),
    orbit (c : ℂ) 6 ((branch k x).val : ℂ) = (x.val : ℂ)
  root_gap : ∀ k, Disjoint (terminalPacket c a) (range (branch k))
  branch_disjoint : Disjoint (range (branch false)) (range (branch true))
  branch_at_right : ∀ k, (branch k ⟨a,by constructor <;> linarith⟩).val =
    if k then a else -a

variable (D : TipSpine)

def loPoint : Spine D.a :=
  ⟨terminalLo D.c,⟨D.root_inside.1.le,
    D.root_nontrivial.le.trans D.root_inside.2.le⟩⟩

def hiPoint : Spine D.a :=
  ⟨terminalHi D.c,⟨D.root_inside.1.le.trans D.root_nontrivial.le,
    D.root_inside.2.le⟩⟩

def leftPoint : Spine D.a := ⟨-D.a,le_rfl,by linarith [D.positive_a]⟩
def rightPoint : Spine D.a := ⟨D.a,by linarith [D.positive_a],le_rfl⟩

theorem loPoint_mem : loPoint D ∈ terminalPacket D.c D.a :=
  ⟨le_rfl,D.root_nontrivial.le⟩

theorem hiPoint_mem : hiPoint D ∈ terminalPacket D.c D.a :=
  ⟨D.root_nontrivial.le,le_rfl⟩

/-- Compact finite approximants on the actual spine. The zero-th
approximation is the whole spine; each step retains the terminal
packet and the two physical inverse cylinders. -/
def approximant : ℕ → Set (Spine D.a)
  | 0 => univ
  | n+1 => terminalPacket D.c D.a ∪
    (D.branch false '' approximant n ∪ D.branch true '' approximant n)

def inventory : Set (Spine D.a) := ⋂ n, approximant D n

def liftWord : List Bool → Spine D.a → Spine D.a
  | [], x => x
  | k :: w, x => D.branch k (liftWord w x)

/-- The recursive approximant equals precisely the physical finite-word
union of source equation (13.1), restricted to the actual real spine. -/
theorem approximant_word_formula (n : ℕ) (x : Spine D.a) :
    x ∈ approximant D n ↔
      (∃ w : List Bool, w.length < n ∧
        ∃ z ∈ terminalPacket D.c D.a, liftWord D w z = x) ∨
      (∃ w : List Bool, w.length = n ∧
        ∃ z : Spine D.a, liftWord D w z = x) := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro _
      exact Or.inr ⟨[],rfl,x,rfl⟩
    · intro _
      exact mem_univ _
  | succ n ih =>
    constructor
    · intro h
      rcases h with h | (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
      · exact Or.inl ⟨[],by simp,x,h,rfl⟩
      · rcases (ih y).1 hy with ⟨w,hw,z,hz,rfl⟩ | ⟨w,hw,z,rfl⟩
        · exact Or.inl ⟨false::w,by simp; omega,z,hz,rfl⟩
        · exact Or.inr ⟨false::w,by simp [hw],z,rfl⟩
      · rcases (ih y).1 hy with ⟨w,hw,z,hz,rfl⟩ | ⟨w,hw,z,rfl⟩
        · exact Or.inl ⟨true::w,by simp; omega,z,hz,rfl⟩
        · exact Or.inr ⟨true::w,by simp [hw],z,rfl⟩
    · rintro (⟨w,hw,z,hz,rfl⟩ | ⟨w,hw,z,rfl⟩)
      · cases w with
        | nil => exact Or.inl hz
        | cons k w =>
          have hm : liftWord D w z ∈ approximant D n :=
            (ih _).2 (Or.inl ⟨w,by simp at hw; omega,z,hz,rfl⟩)
          cases k
          · exact Or.inr (Or.inl ⟨_,hm,rfl⟩)
          · exact Or.inr (Or.inr ⟨_,hm,rfl⟩)
      · cases w with
        | nil => simp at hw
        | cons k w =>
          have hm : liftWord D w z ∈ approximant D n :=
            (ih _).2 (Or.inr ⟨w,by simpa using hw,z,rfl⟩)
          cases k
          · exact Or.inr (Or.inl ⟨_,hm,rfl⟩)
          · exact Or.inr (Or.inr ⟨_,hm,rfl⟩)

theorem terminalPacket_compact : IsCompact (terminalPacket D.c D.a) := by
  letI : CompactSpace (Spine D.a) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isClosed_Icc.preimage continuous_subtype_val).isCompact

theorem terminalPacket_preconnected : IsPreconnected (terminalPacket D.c D.a) := by
  let j : Icc (terminalLo D.c) (terminalHi D.c) → Spine D.a :=
    fun x => ⟨x.val,⟨D.root_inside.1.le.trans x.property.1,
      x.property.2.trans D.root_inside.2.le⟩⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  letI : PreconnectedSpace (Icc (terminalLo D.c) (terminalHi D.c)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have he : terminalPacket D.c D.a = range j := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x.val,hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact x.property
  rw [he]
  exact isPreconnected_range hj

theorem approximant_compact (n : ℕ) : IsCompact (approximant D n) := by
  letI : CompactSpace (Spine D.a) := isCompact_iff_compactSpace.mp isCompact_Icc
  induction n with
  | zero => exact isCompact_univ
  | succ n ih =>
    exact (terminalPacket_compact D).union
      ((ih.image (D.branch_continuous false)).union
        (ih.image (D.branch_continuous true)))

theorem inventory_compact : IsCompact (inventory D) := by
  letI : CompactSpace (Spine D.a) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isClosed_iInter (fun n => (approximant_compact D n).isClosed)).isCompact

theorem terminal_inside_inventory : terminalPacket D.c D.a ⊆ inventory D := by
  intro x hx
  apply mem_iInter.mpr
  intro n
  cases n with
  | zero => exact mem_univ _
  | succ n => exact Or.inl hx

theorem branch_injective (k : Bool) : Injective (D.branch k) := by
  intro x y he
  have h := congrArg (fun z : Spine D.a => orbit (D.c : ℂ) 6 (z.val : ℂ)) he
  rw [D.branch_inverse k x,D.branch_inverse k y] at h
  exact Subtype.ext (Complex.ofReal_injective h)

/-- The root is one exact connected component of the complete physical
inventory, not an arbitrary chosen marked cluster. -/
theorem terminal_component :
    connectedComponentIn (inventory D) (loPoint D) = terminalPacket D.c D.a := by
  have hlo := loPoint_mem D
  have hloU := terminal_inside_inventory D hlo
  have hsub : terminalPacket D.c D.a ⊆
      connectedComponentIn (inventory D) (loPoint D) :=
    (terminalPacket_preconnected D).subset_connectedComponentIn hlo
      (terminal_inside_inventory D)
  apply Subset.antisymm _ hsub
  let A := terminalPacket D.c D.a
  let B := range (D.branch false) ∪ range (D.branch true)
  letI : CompactSpace (Spine D.a) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hA : IsClosed A := (terminalPacket_compact D).isClosed
  have hB : IsClosed B := (isCompact_range (D.branch_continuous false)).isClosed.union
    (isCompact_range (D.branch_continuous true)).isClosed
  have hd : Disjoint A B := disjoint_union_right.mpr
    ⟨D.root_gap false,D.root_gap true⟩
  have hcover : connectedComponentIn (inventory D) (loPoint D) ⊆ A ∪ B := by
    intro x hx
    have hxU := connectedComponentIn_subset _ _ hx
    have h1 := mem_iInter.mp hxU 1
    simpa only [approximant,image_univ] using h1
  intro x hx
  by_contra hn
  have hxB : x ∈ B := (hcover hx).resolve_left hn
  obtain ⟨z,_,hzA,hzB⟩ := (isPreconnected_closed_iff.mp
    (isPreconnected_connectedComponentIn : IsPreconnected
      (connectedComponentIn (inventory D) (loPoint D))))
    A B hA hB hcover ⟨loPoint D,mem_connectedComponentIn hloU,hlo⟩
    ⟨x,hx,hxB⟩
  exact (Set.disjoint_left.mp hd) hzA hzB

theorem inventory_unfold :
    inventory D = terminalPacket D.c D.a ∪
      (D.branch false '' inventory D ∪ D.branch true '' inventory D) := by
  apply Subset.antisymm
  · intro x hx
    by_cases hK : x ∈ terminalPacket D.c D.a
    · exact Or.inl hK
    · have h1 := mem_iInter.mp hx 1
      have hbranches : x ∈ range (D.branch false) ∪ range (D.branch true) := by
        have h1' : x ∈ terminalPacket D.c D.a ∪
            (range (D.branch false) ∪ range (D.branch true)) := by
          simpa only [approximant,image_univ] using h1
        exact h1'.resolve_left hK
      right
      rcases hbranches with ⟨y,rfl⟩ | ⟨y,rfl⟩
      · left
        refine ⟨y,mem_iInter.mpr (fun n => ?_),rfl⟩
        have hn := mem_iInter.mp hx (n+1)
        rcases hn with h | (⟨z,hz,he⟩ | ⟨z,hz,he⟩)
        · exact (hK h).elim
        · exact (branch_injective D false he) ▸ hz
        · exact ((Set.disjoint_left.mp D.branch_disjoint)
            ⟨y,rfl⟩ ⟨z,he⟩).elim
      · right
        refine ⟨y,mem_iInter.mpr (fun n => ?_),rfl⟩
        have hn := mem_iInter.mp hx (n+1)
        rcases hn with h | (⟨z,hz,he⟩ | ⟨z,hz,he⟩)
        · exact (hK h).elim
        · exact ((Set.disjoint_left.mp D.branch_disjoint)
            ⟨z,he⟩ ⟨y,rfl⟩).elim
        · exact (branch_injective D true he) ▸ hz
  · intro x hx
    apply mem_iInter.mpr
    intro n
    cases n with
    | zero => exact mem_univ _
    | succ n =>
      rcases hx with h | (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨y,mem_iInter.mp hy n,rfl⟩)
      · exact Or.inr (Or.inr ⟨y,mem_iInter.mp hy n,rfl⟩)

/-- A source root record built from the physical 3/9 spine and the
canonical approximants, not from a supplied abstract inventory map. -/
def physicalRoot : RootRecord where
  c := D.c
  root := Complex.ofReal '' Icc (-D.a) D.a
  inventory := (fun z : Spine D.a => (z.val : ℂ)) '' inventory D
  compact_root := isCompact_Icc.image Complex.continuous_ofReal
  connected_root := (isConnected_Icc (by linarith [D.positive_a] : -D.a ≤ D.a)).image
    _ Complex.continuous_ofReal.continuousOn
  root_in_filled := by
    rintro _ ⟨z,hz,rfl⟩
    exact D.spine_filled ⟨z,hz⟩
  compact_inventory := (inventory_compact D).image
    (Complex.continuous_ofReal.comp continuous_subtype_val)
  inventory_in_root := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.val,z.property,rfl⟩

abbrev FixedQuotient := AtomQuotient (inventory D)

def observe : Spine D.a → FixedQuotient D := atomProjection (inventory D)

/-- The domain is exactly the nonterminal physical inventory; the
terminal-cycle arrow is not falsely identified with this sixth iterate. -/
def preRootDomain : Set (Spine D.a) :=
  inventory D \ terminalPacket D.c D.a

theorem preRoot_target (x : preRootDomain D) :
    ∃ y ∈ inventory D, orbit (D.c : ℂ) 6 (x.val.val : ℂ) = (y.val : ℂ) := by
  have hx := x.property.1
  rw [inventory_unfold D] at hx
  rcases hx with h | (⟨y,hy,he⟩ | ⟨y,hy,he⟩)
  · exact (x.property.2 h).elim
  · exact ⟨y,hy,by rw [← he]; exact D.branch_inverse false y⟩
  · exact ⟨y,hy,by rw [← he]; exact D.branch_inverse true y⟩

def preRootMap (x : preRootDomain D) : Spine D.a :=
  ⟨(orbit (D.c : ℂ) 6 (x.val.val : ℂ)).re,by
    obtain ⟨y,_,he⟩ := preRoot_target D x
    rw [he,Complex.ofReal_re]
    exact y.property⟩

theorem preRootMap_physical (x : preRootDomain D) :
    (preRootMap D x).val = (orbit (D.c : ℂ) 6 (x.val.val : ℂ)).re := rfl

theorem preRootMap_image (x : preRootDomain D) : preRootMap D x ∈ inventory D := by
  obtain ⟨y,hy,he⟩ := preRoot_target D x
  have he' : preRootMap D x = y := Subtype.ext (by
    rw [preRootMap_physical D x,he,Complex.ofReal_re])
  rwa [he']

theorem preRootMap_continuous : Continuous (preRootMap D) := by
  have hc : Continuous (fun x : preRootDomain D =>
      (orbit (D.c : ℂ) 6 (x.val.val : ℂ)).re) :=
    Complex.continuous_re.comp ((orbit_fixed_continuous (D.c : ℂ) 6).comp
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_subtype_val)))
  exact hc.subtype_mk _

theorem preRootDomain_saturated {x y : Spine D.a}
    (he : observe D x = observe D y) (hx : x ∈ preRootDomain D) :
    y ∈ preRootDomain D := by
  have hfiber : y ∈ atomProjection (inventory D) ⁻¹'
      {atomProjection (inventory D) x} := he.symm
  rw [atomProjection_fiber_inside _ x hx.1] at hfiber
  refine ⟨connectedComponentIn_subset _ _ hfiber,?_⟩
  intro hy
  have hyl : observe D y = observe D (loPoint D) := by
    change y ∈ atomProjection (inventory D) ⁻¹'
      {atomProjection (inventory D) (loPoint D)}
    rw [atomProjection_fiber_inside _ _ (terminal_inside_inventory D (loPoint_mem D)),
      terminal_component D]
    exact hy
  have hxl : x ∈ atomProjection (inventory D) ⁻¹'
      {atomProjection (inventory D) (loPoint D)} := he.trans hyl
  rw [atomProjection_fiber_inside _ _ (terminal_inside_inventory D (loPoint_mem D)),
    terminal_component D] at hxl
  exact hx.2 hxl

theorem preRoot_equal_next (x y : preRootDomain D)
    (he : observe D x.val = observe D y.val) :
    observe D (preRootMap D x) = observe D (preRootMap D y) := by
  let F : Set (Spine D.a) := observe D ⁻¹' {observe D x.val}
  have hF : IsPreconnected F := atomProjection_connected_fibers _ _
  have hsub : F ⊆ preRootDomain D := by
    intro z hz
    exact preRootDomain_saturated D (show observe D z = observe D x.val from hz).symm
      x.property
  let S : Set (preRootDomain D) := Subtype.val ⁻¹' F
  have heF : (Subtype.val : preRootDomain D → Spine D.a) '' S = F := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z,hsub hz⟩,hz,rfl⟩
  have hS : IsPreconnected S :=
    IsInducing.subtypeVal.isPreconnected_image.mp (heF.symm ▸ hF)
  have hconn : IsPreconnected (preRootMap D '' S) :=
    hS.image _ (preRootMap_continuous D).continuousOn
  have hU : preRootMap D '' S ⊆ inventory D := by
    rintro _ ⟨z,_,rfl⟩
    exact preRootMap_image D z
  have hx : preRootMap D x ∈ preRootMap D '' S := ⟨x,rfl,rfl⟩
  have hy : preRootMap D y ∈ preRootMap D '' S := ⟨y,he.symm,rfl⟩
  have hm := hconn.subset_connectedComponentIn hx hU hy
  have hq : observe D (preRootMap D y) = observe D (preRootMap D x) := by
    change preRootMap D y ∈ atomProjection (inventory D) ⁻¹'
      {atomProjection (inventory D) (preRootMap D x)}
    rw [atomProjection_fiber_inside _ _ (preRootMap_image D x)]
    exact hm
  exact hq.symm

/-- Histories are fixed by the native selected domain and actual sixth
iterate. Definedness and the empty observation are part of the history. -/
def observeHistory : ℕ → Spine D.a → Option (FixedQuotient D)
  | 0, x => some (observe D x)
  | n+1, x => by
    classical
    exact if hx : x ∈ preRootDomain D then
      observeHistory n (preRootMap D ⟨x,hx⟩) else none

theorem fixed_history_eq_iff (x y : Spine D.a) :
    (∀ n, observeHistory D n x = observeHistory D n y) ↔ observe D x = observe D y := by
  classical
  constructor
  · intro h
    exact Option.some.inj (h 0)
  · intro h n
    induction n generalizing x y with
    | zero => exact congrArg some h
    | succ n ih =>
      by_cases hx : x ∈ preRootDomain D
      · have hy := preRootDomain_saturated D h hx
        simpa [observeHistory,hx,hy] using
          ih (preRootMap D ⟨x,hx⟩) (preRootMap D ⟨y,hy⟩)
            (preRoot_equal_next D ⟨x,hx⟩ ⟨y,hy⟩ h)
      · have hy : y ∉ preRootDomain D := fun h' =>
          hx (preRootDomain_saturated D h.symm h')
        simp [observeHistory,hx,hy]

theorem fixed_history_component (x : Spine D.a) :
    connectedComponentIn {y | ∀ n, observeHistory D n y = observeHistory D n x} x =
      observe D ⁻¹' {observe D x} := by
  have he : {y | ∀ n, observeHistory D n y = observeHistory D n x} =
      observe D ⁻¹' {observe D x} := by
    ext y
    exact fixed_history_eq_iff D y x
  rw [he]
  exact (atomProjection_connected_fibers _ _).connectedComponentIn rfl

/-- For the exact physical real-spine input the fixed history quotient
is a compact interval. No arbitrary observation or homeomorphism
is an existential premise. -/
theorem native_tip_fixed_history_interval :
    ∃ e : FixedQuotient D ≃ₜ intervalTarget (inventory D),
      ∀ x, e (observe D x) = intervalCoordinate (inventory D) x :=
  fixed_interval_quotient _ (inventory_compact D) (by linarith [D.positive_a])

/-- The six access names are those in section 6 of the source 3/9
audit, before contraction. They are not asserted to be the complete
future Wave gate list. -/
inductive TipGate
  | leftEnd | rootLoUpper | rootLoLower | rootHiUpper | rootHiLower | rightEnd
  deriving DecidableEq, Fintype

def gateLanding : TipGate → Spine D.a
  | .leftEnd => leftPoint D
  | .rootLoUpper | .rootLoLower => loPoint D
  | .rootHiUpper | .rootHiLower => hiPoint D
  | .rightEnd => rightPoint D

/-- The oriented upper/lower sector data of the intrinsic root crosscuts.
The endpoints each have their single available incident direction. -/
def gateSide : TipGate → Bool
  | .rootLoUpper | .rootHiUpper | .leftEnd => true
  | _ => false

theorem native_terminal_gate_collision :
    gateSignature (inventory D) (gateLanding D) gateSide TipGate.rootLoUpper =
      gateSignature (inventory D) (gateLanding D) gateSide TipGate.rootHiUpper := by
  have hh : hiPoint D ∈ atomProjection (inventory D) ⁻¹'
      {atomProjection (inventory D) (loPoint D)} := by
    rw [atomProjection_fiber_inside _ _ (terminal_inside_inventory D (loPoint_mem D)),
      terminal_component D]
    exact hiPoint_mem D
  exact Prod.ext (show observe D (loPoint D) = observe D (hiPoint D) from
    (show observe D (hiPoint D) = observe D (loPoint D) from hh).symm) rfl

theorem native_six_gate_signature_not_injective :
    ¬ Injective (gateSignature (inventory D) (gateLanding D) gateSide) := by
  intro h
  have he := h (native_terminal_gate_collision D)
  contradiction

/-- Each physical branch carries the complete rooted-end inventory
exactly to its trace in that branch, rather than dropping end points. -/
theorem branch_inventory_iff (k : Bool) (x : Spine D.a) :
    D.branch k x ∈ inventory D ↔ x ∈ inventory D := by
  constructor
  · intro hx
    rw [inventory_unfold D] at hx
    have hK : D.branch k x ∉ terminalPacket D.c D.a :=
      fun h => (Set.disjoint_left.mp (D.root_gap k)) h ⟨x,rfl⟩
    rcases hx with h | (⟨z,hz,he⟩ | ⟨z,hz,he⟩)
    · exact (hK h).elim
    · cases k
      · exact branch_injective D false he ▸ hz
      · exact ((Set.disjoint_left.mp D.branch_disjoint)
          ⟨z,he⟩ ⟨x,rfl⟩).elim
    · cases k
      · exact ((Set.disjoint_left.mp D.branch_disjoint)
          ⟨x,rfl⟩ ⟨z,he⟩).elim
      · exact branch_injective D true he ▸ hz
  · intro hx
    rw [inventory_unfold D]
    cases k
    · exact Or.inr (Or.inl ⟨x,hx,rfl⟩)
    · exact Or.inr (Or.inr ⟨x,hx,rfl⟩)

theorem word_inventory_iff (w : List Bool) (x : Spine D.a) :
    liftWord D w x ∈ inventory D ↔ x ∈ inventory D := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    change D.branch k (liftWord D w x) ∈ inventory D ↔ x ∈ inventory D
    exact (branch_inventory_iff D k _).trans ih

theorem physical_word_parent (k : Bool) (w : List Bool) (x : Spine D.a) :
    orbit (D.c : ℂ) 6 ((liftWord D (k::w) x).val : ℂ) =
      ((liftWord D w x).val : ℂ) :=
  D.branch_inverse k (liftWord D w x)

/-- The entire native nonterminal domain is compact. Both branches
carry the full inventory, and the terminal component is excluded. -/
theorem preRootDomain_compact : IsCompact (preRootDomain D) := by
  have he : preRootDomain D =
      D.branch false '' inventory D ∪ D.branch true '' inventory D := by
    ext x
    constructor
    · intro hx
      have h := hx.1
      rw [inventory_unfold D] at h
      exact h.resolve_left hx.2
    · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
      · exact ⟨(branch_inventory_iff D false z).2 hz,
          fun h => (Set.disjoint_left.mp (D.root_gap false)) h ⟨z,rfl⟩⟩
      · exact ⟨(branch_inventory_iff D true z).2 hz,
          fun h => (Set.disjoint_left.mp (D.root_gap true)) h ⟨z,rfl⟩⟩
  rw [he]
  exact ((inventory_compact D).image (D.branch_continuous false)).union
    ((inventory_compact D).image (D.branch_continuous true))

/-- The actual sixth iterate descends continuously on its specified
saturated domain, not on the terminal-cycle root. -/
theorem preRoot_continuous_factor :
    ∃ τ : (observe D '' preRootDomain D) → FixedQuotient D,
      Continuous τ ∧ ∀ x : preRootDomain D,
        τ ⟨observe D x.val,x.val,x.property,rfl⟩ =
          observe D (preRootMap D x) := by
  classical
  let ρ : preRootDomain D → (observe D '' preRootDomain D) :=
    fun x => ⟨observe D x.val,x.val,x.property,rfl⟩
  let τ : (observe D '' preRootDomain D) → FixedQuotient D :=
    fun y => observe D (preRootMap D
      ⟨Classical.choose y.property,(Classical.choose_spec y.property).1⟩)
  have hsem (x : preRootDomain D) : τ (ρ x) = observe D (preRootMap D x) := by
    exact preRoot_equal_next D _ x (Classical.choose_spec (ρ x).property).2
  have hs : Surjective ρ := by
    intro t
    obtain ⟨x,hx,he⟩ := t.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hρ : Continuous ρ :=
    ((atomProjection_continuous (inventory D)).comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (τ ∘ ρ) := by
    have he : τ ∘ ρ = fun x => observe D (preRootMap D x) := funext hsem
    rw [he]
    exact (atomProjection_continuous _).comp (preRootMap_continuous D)
  letI : CompactSpace (Spine D.a) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : T2Space (FixedQuotient D) := atomQuotient_t2 _ (inventory_compact D)
  letI : CompactSpace (preRootDomain D) :=
    isCompact_iff_compactSpace.mp (preRootDomain_compact D)
  refine ⟨τ,?_,hsem⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  have he : τ ⁻¹' S = ρ '' ((τ ∘ ρ) ⁻¹' S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := hs y
      refine ⟨x,?_,hx⟩
      change τ (ρ x) ∈ S
      rwa [hx]
    · rintro ⟨x,hx,rfl⟩
      exact hx
  rw [he]
  exact hρ.isClosedMap _ (hS.preimage hc)

/-- The three physical marked vertices remain distinct; both terminal
endpoint coordinates become the same strictly interior vertex. -/
theorem terminal_fiber_exact :
    observe D ⁻¹' {observe D (loPoint D)} = terminalPacket D.c D.a := by
  change atomProjection (inventory D) ⁻¹'
    {atomProjection (inventory D) (loPoint D)} = terminalPacket D.c D.a
  rw [atomProjection_fiber_inside _ _ (terminal_inside_inventory D (loPoint_mem D)),
    terminal_component D]

theorem native_three_mark_order :
    (intervalCoordinate (inventory D) (leftPoint D)).val <
      (intervalCoordinate (inventory D) (loPoint D)).val ∧
    (intervalCoordinate (inventory D) (loPoint D)).val =
      (intervalCoordinate (inventory D) (hiPoint D)).val ∧
    (intervalCoordinate (inventory D) (hiPoint D)).val <
      (intervalCoordinate (inventory D) (rightPoint D)).val := by
  have hh : observe D (hiPoint D) = observe D (loPoint D) := by
    have h : hiPoint D ∈ observe D ⁻¹' {observe D (loPoint D)} := by
      rw [terminal_fiber_exact D]
      exact hiPoint_mem D
    exact h
  have hL : observe D (leftPoint D) ≠ observe D (loPoint D) := by
    intro he
    have h : leftPoint D ∈ observe D ⁻¹' {observe D (loPoint D)} := he
    rw [terminal_fiber_exact D] at h
    exact (not_le_of_gt D.root_inside.1) h.1
  have hR : observe D (hiPoint D) ≠ observe D (rightPoint D) := by
    intro he
    have h : rightPoint D ∈ observe D ⁻¹' {observe D (loPoint D)} :=
      he.symm.trans hh
    rw [terminal_fiber_exact D] at h
    exact (not_le_of_gt D.root_inside.2) h.2
  have heL := (interval_coordinate_exact (inventory D) (inventory_compact D)
    (leftPoint D) (loPoint D))
  have heR := (interval_coordinate_exact (inventory D) (inventory_compact D)
    (hiPoint D) (rightPoint D))
  refine ⟨lt_of_le_of_ne (gapCoordinate_mono _ _ D.root_inside.1.le)
    (fun h => hL (heL.1 h)),?_,
    lt_of_le_of_ne (gapCoordinate_mono _ _ D.root_inside.2.le)
      (fun h => hR (heR.1 h))⟩
  exact (interval_coordinate_exact (inventory D) (inventory_compact D)
    (loPoint D) (hiPoint D)).2 hh.symm

/-- The four slots in the ribbon boundary of the marked interval:
left endpoint, upper side of the terminal vertex, right endpoint,
lower side of the terminal vertex. They are fixed by the source
landing/sector data, not chosen to force an injective map. -/
inductive TipFlag
  | leftEnd | upper | rightEnd | lower
  deriving DecidableEq, Fintype

def gateFlag : TipGate → TipFlag
  | .leftEnd => .leftEnd
  | .rootLoUpper | .rootHiUpper => .upper
  | .rightEnd => .rightEnd
  | .rootLoLower | .rootHiLower => .lower

def gateOrder : TipGate → Fin 6
  | .leftEnd => 0
  | .rootLoUpper => 1
  | .rootHiUpper => 2
  | .rightEnd => 3
  | .rootHiLower => 4
  | .rootLoLower => 5

def flagOrder : TipFlag → Fin 4
  | .leftEnd => 0
  | .upper => 1
  | .rightEnd => 2
  | .lower => 3

theorem gate_order_preserved (g h : TipGate)
    (hle : gateOrder g ≤ gateOrder h) :
    flagOrder (gateFlag g) ≤ flagOrder (gateFlag h) := by
  cases g <;> cases h <;> simp_all [gateOrder,gateFlag,flagOrder] <;> decide

/-- A literal finite test on the source-declared sublist of six
intrinsic accesses. No candidate observation, homeomorphism or
flag assignment occurs in the remaining condition. -/
def IntrinsicGateResidual (G : Finset TipGate) : Prop :=
  (TipGate.rootLoUpper ∈ G → TipGate.rootHiUpper ∉ G) ∧
  (TipGate.rootLoLower ∈ G → TipGate.rootHiLower ∉ G)

theorem fixed_intrinsic_gate_test (G : Finset TipGate) :
    Injective (fun g : {g : TipGate // g ∈ G} => gateFlag g.val) ↔
      IntrinsicGateResidual G := by
  constructor
  · intro h
    constructor
    · intro hlo hhi
      have he := @h ⟨TipGate.rootLoUpper,hlo⟩
        ⟨TipGate.rootHiUpper,hhi⟩ rfl
      have hc := congrArg Subtype.val he
      cases hc
    · intro hlo hhi
      have he := @h ⟨TipGate.rootLoLower,hlo⟩
        ⟨TipGate.rootHiLower,hhi⟩ rfl
      have hc := congrArg Subtype.val he
      cases hc
  · rintro ⟨hu,hl⟩ ⟨g,hg⟩ ⟨h,hh⟩ he
    apply Subtype.ext
    change gateFlag g = gateFlag h at he
    cases g <;> cases h <;> simp only [gateFlag] at he <;>
      first
      | rfl
      | contradiction
      | exact False.elim (hu hg hh)
      | exact False.elim (hu hh hg)
      | exact False.elim (hl hg hh)
      | exact False.elim (hl hh hg)


/-- The explicit four-slot record has exactly the same collisions as
the signature computed from the physical quotient landing and side.
In particular the finite residual is a property of the fixed
geometric quotient, not of a separate hypothetical flag map. -/
theorem gate_signature_eq_iff_flag (g h : TipGate) :
    gateSignature (inventory D) (gateLanding D) gateSide g =
      gateSignature (inventory D) (gateLanding D) gateSide h ↔
      gateFlag g = gateFlag h := by
  have hm := native_three_mark_order D
  have hh : atomProjection (inventory D) (hiPoint D) =
      atomProjection (inventory D) (loPoint D) :=
    (interval_coordinate_exact _ (inventory_compact D) _ _).1 hm.2.1.symm
  have hL : atomProjection (inventory D) (leftPoint D) ≠
      atomProjection (inventory D) (loPoint D) :=
    fun he => (ne_of_lt hm.1)
      ((interval_coordinate_exact _ (inventory_compact D) _ _).2 he)
  have hr : (intervalCoordinate (inventory D) (loPoint D)).val <
      (intervalCoordinate (inventory D) (rightPoint D)).val := by
    rw [hm.2.1]
    exact hm.2.2
  have hR : atomProjection (inventory D) (loPoint D) ≠
      atomProjection (inventory D) (rightPoint D) :=
    fun he => (ne_of_lt hr)
      ((interval_coordinate_exact _ (inventory_compact D) _ _).2 he)
  have hLR : atomProjection (inventory D) (leftPoint D) ≠
      atomProjection (inventory D) (rightPoint D) :=
    fun he => (ne_of_lt (hm.1.trans hr))
      ((interval_coordinate_exact _ (inventory_compact D) _ _).2 he)
  cases g <;> cases h <;>
    simp [gateSignature,gateLanding,gateSide,gateFlag,hh,hL,hR,hLR,
      Ne.symm hL,Ne.symm hR,Ne.symm hLR]

theorem fixed_intrinsic_signature_test (G : Finset TipGate) :
    Injective (fun g : {g : TipGate // g ∈ G} =>
      gateSignature (inventory D) (gateLanding D) gateSide g.val) ↔
      IntrinsicGateResidual G := by
  rw [← fixed_intrinsic_gate_test G]
  constructor
  · intro h x y he
    exact h ((gate_signature_eq_iff_flag D _ _).2 he)
  · intro h x y he
    exact h ((gate_signature_eq_iff_flag D _ _).1 he)

theorem all_six_intrinsic_gate_test_fails :
    ¬ IntrinsicGateResidual (Finset.univ : Finset TipGate) := by
  intro h
  exact h.1 (Finset.mem_univ _) (Finset.mem_univ _)

/-- The actual selected sixth-iterate domains have a continuous
factor, the canonical history quotient is an explicitly constructed
nondegenerate marked interval, and the only finite-list question
about the specified intrinsic flag injection is the literal
two-pair exclusion test. This is a restricted root-record theorem,
not a universal virtual-molecule extraction theorem. -/
theorem fixed_tip_root_record_reduction (G : Finset TipGate)
    (hG : IntrinsicGateResidual G) :
    (∃ e : FixedQuotient D ≃ₜ intervalTarget (inventory D),
      ∀ x, e (observe D x) = intervalCoordinate (inventory D) x) ∧
    (∃ τ : (observe D '' preRootDomain D) → FixedQuotient D,
      Continuous τ ∧ ∀ x : preRootDomain D,
        τ ⟨observe D x.val,x.val,x.property,rfl⟩ =
          observe D (preRootMap D x)) ∧
    Injective (fun g : {g : TipGate // g ∈ G} =>
      gateSignature (inventory D) (gateLanding D) gateSide g.val) :=
  ⟨native_tip_fixed_history_interval D,preRoot_continuous_factor D,
    (fixed_intrinsic_signature_test D G).2 hG⟩

end
end LoopsNativeTipHistory
