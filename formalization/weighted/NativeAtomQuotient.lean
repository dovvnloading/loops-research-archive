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
    have hconn := isPreconnected_connectedComponentIn.image p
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
