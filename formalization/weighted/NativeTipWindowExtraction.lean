import NativeAtomQuotient

/-!
# A finite cellular real-spine window

The native geometry used here is the 3/9 direct-decoration spine of the
accepted physical audit. The input tests below are on that physical spine,
not on a possible quotient. In particular the two full inverse-branch
intervals, not just their atom inventories, are the selected domains.
-/

namespace LoopsNativeTipWindowExtraction

open Set Function Topology QuadraticEscape LoopsStationaryFiberDynamics
open LoopsNativeAtomQuotient LoopsNativeIntervalAtomQuotient LoopsNativeTipHistory
open LoopsQuadraticEscapeFullness

noncomputable section

variable (D : TipSpine)

def minusPoint : Spine D.a := D.branch false (leftPoint D)
def plusPoint : Spine D.a := D.branch true (leftPoint D)

def EndAtom (x : Spine D.a) : Prop :=
  x ∈ inventory D ∧ connectedComponentIn (inventory D) x = {x}

/-- These are independently checkable real-plane conditions. In the
source's real 3/9 picture the four endpoint points are singleton ends.
No tree, quotient observation, or descended map is an input. -/
structure WindowGeometry : Prop where
  empty_interior : interior (quadraticFilled (D.c : ℂ)) = ∅
  minus_anti : Antitone (fun x : Spine D.a => (D.branch false x).val)
  plus_mono : Monotone (fun x : Spine D.a => (D.branch true x).val)
  minus_range : range (D.branch false) = Icc (leftPoint D) (minusPoint D)
  plus_range : range (D.branch true) = Icc (plusPoint D) (rightPoint D)
  left_lt_minus : (leftPoint D).val < (minusPoint D).val
  minus_lt_root : (minusPoint D).val < (loPoint D).val
  root_lt_plus : (hiPoint D).val < (plusPoint D).val
  plus_lt_right : (plusPoint D).val < (rightPoint D).val
  left_atom : EndAtom D (leftPoint D)
  right_atom : EndAtom D (rightPoint D)
  minus_atom : EndAtom D (minusPoint D)
  plus_atom : EndAtom D (plusPoint D)

abbrev Target := intervalTarget (inventory D)

def pi : Spine D.a → Target D := intervalCoordinate (inventory D)
def coord (x : Spine D.a) : ℝ := (pi D x).val

theorem pi_continuous : Continuous (pi D) :=
  intervalCoordinate_continuous _

theorem pi_surjective : Surjective (pi D) :=
  intervalCoordinate_surjective _ (by linarith [D.positive_a])

theorem coord_mono : Monotone (coord D) := by
  intro x y h
  exact gapCoordinate_mono _ _ (show x.val ≤ y.val from h)

theorem coord_eq_iff (x y : Spine D.a) :
    coord D x = coord D y ↔ observe D x = observe D y :=
  interval_coordinate_exact _ (inventory_compact D) x y

theorem pi_eq_iff (x y : Spine D.a) :
    pi D x = pi D y ↔ observe D x = observe D y :=
  ⟨fun h => (coord_eq_iff D x y).1 (congrArg Subtype.val h),
   fun h => Subtype.ext ((coord_eq_iff D x y).2 h)⟩

theorem pi_fiber (x : Spine D.a) :
    pi D ⁻¹' {pi D x} = observe D ⁻¹' {observe D x} := by
  ext y
  exact pi_eq_iff D y x

theorem pi_connected_fibers (t : Target D) :
    IsPreconnected (pi D ⁻¹' {t}) := by
  obtain ⟨x,rfl⟩ := pi_surjective D t
  rw [pi_fiber D x]
  exact atomProjection_connected_fibers _ _

theorem pi_atom_fiber (x : Spine D.a) (hx : x ∈ inventory D) :
    pi D ⁻¹' {pi D x} = connectedComponentIn (inventory D) x := by
  rw [pi_fiber D x]
  exact atomProjection_fiber_inside _ _ hx

theorem pi_nonatom_fiber (x : Spine D.a) (hx : x ∉ inventory D) :
    pi D ⁻¹' {pi D x} = {x} := by
  rw [pi_fiber D x]
  exact atomProjection_fiber_outside _ _ hx

theorem pi_end_fiber (x : Spine D.a) (hx : EndAtom D x) :
    pi D ⁻¹' {pi D x} = {x} :=
  (pi_atom_fiber D x hx.1).trans hx.2

theorem pi_upper_semicontinuous (t : Target D) (O : Set (Spine D.a))
    (hO : IsOpen O) (hsub : pi D ⁻¹' {t} ⊆ O) :
    ∃ V : Set (Target D), IsOpen V ∧ t ∈ V ∧ pi D ⁻¹' V ⊆ O := by
  letI : CompactSpace (Spine D.a) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨(pi D '' Oᶜ)ᶜ,
    ((pi_continuous D).isClosedMap _ hO.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxt⟩
    exact hx (hsub hxt)
  · intro x hx
    by_contra h
    exact hx ⟨x,h,rfl⟩

theorem coord_strict_at_left (x y : Spine D.a) (hx : EndAtom D x)
    (hlt : x.val < y.val) : coord D x < coord D y := by
  apply lt_of_le_of_ne (coord_mono D hlt.le)
  intro he
  have hy : y ∈ pi D ⁻¹' {pi D x} := Subtype.ext he.symm
  rw [pi_end_fiber D x hx] at hy
  exact (ne_of_lt hlt) (congrArg Subtype.val (show y = x from hy).symm)

theorem coord_strict_at_right (x y : Spine D.a) (hy : EndAtom D y)
    (hlt : x.val < y.val) : coord D x < coord D y := by
  apply lt_of_le_of_ne (coord_mono D hlt.le)
  intro he
  have hx : x ∈ pi D ⁻¹' {pi D y} := Subtype.ext he
  rw [pi_end_fiber D y hy] at hx
  exact (ne_of_lt hlt) (congrArg Subtype.val (show x = y from hx))

/-- All five marks have a physical meaning: the two extreme end atoms,
the two inverse-domain boundary end atoms, and the terminal packet.
No unmarked subdivision is introduced to obtain a tree. -/
def markPoint : Fin 5 → Spine D.a :=
  ![leftPoint D,minusPoint D,loPoint D,plusPoint D,rightPoint D]

def vertex (i : Fin 5) : ℝ := coord D (markPoint D i)

theorem five_marks_strict (H : WindowGeometry D) :
    vertex D 0 < vertex D 1 ∧ vertex D 1 < vertex D 2 ∧
      vertex D 2 < vertex D 3 ∧ vertex D 3 < vertex D 4 := by
  have h₁ := coord_strict_at_left D _ _ H.left_atom H.left_lt_minus
  have h₂ := coord_strict_at_left D _ _ H.minus_atom H.minus_lt_root
  have h₃ := coord_strict_at_right D (loPoint D) (plusPoint D) H.plus_atom
    (show (loPoint D).val < (plusPoint D).val from
      D.root_nontrivial.trans H.root_lt_plus)
  have h₄ := coord_strict_at_left D _ _ H.plus_atom H.plus_lt_right
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem vertex_strictMono (H : WindowGeometry D) : StrictMono (vertex D) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := five_marks_strict D H
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (by omega)
    | linarith

theorem marker_in_inventory (H : WindowGeometry D) (i : Fin 5) :
    markPoint D i ∈ inventory D := by
  fin_cases i
  · exact H.left_atom.1
  · exact H.minus_atom.1
  · exact terminal_inside_inventory D (loPoint_mem D)
  · exact H.plus_atom.1
  · exact H.right_atom.1

def markCluster (i : Fin 5) : Set (Spine D.a) :=
  connectedComponentIn (inventory D) (markPoint D i)

theorem marked_cluster_exact (H : WindowGeometry D) (i : Fin 5) :
    pi D ⁻¹' {pi D (markPoint D i)} = markCluster D i :=
  pi_atom_fiber D _ (marker_in_inventory D H i)

theorem marked_clusters_distinct (H : WindowGeometry D) :
    Injective (markCluster D) := by
  intro i j he
  have hi : markPoint D i ∈ markCluster D i :=
    mem_connectedComponentIn (marker_in_inventory D H i)
  rw [he,← marked_cluster_exact D H j] at hi
  exact (vertex_strictMono D H).injective (congrArg Subtype.val
    (show pi D (markPoint D i) = pi D (markPoint D j) from hi))

theorem inactive_does_not_merge_mark (H : WindowGeometry D)
    (x : Spine D.a) (i : Fin 5) (hx : x ∉ markCluster D i) :
    pi D x ≠ pi D (markPoint D i) := by
  intro he
  apply hx
  rw [← marked_cluster_exact D H i]
  exact he

/-- The actual geometric tree is the real closed interval with the five
ordered marked vertices. Its edges are precisely the consecutive
closed subintervals. -/
def edge (i : Fin 4) : Set ℝ :=
  Icc (vertex D i.castSucc) (vertex D i.succ)

theorem finite_path_is_tree : (SimpleGraph.pathGraph 5).IsTree :=
  SimpleGraph.isTree_pathGraph_add_one 4

theorem edge_cover (H : WindowGeometry D) :
    (⋃ i : Fin 4, edge D i) = Target D := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := five_marks_strict D H
  have ht : Target D = Icc (vertex D 0) (vertex D 4) := rfl
  rw [ht]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have h0 : (0 : Fin 5) ≤ i.castSucc := by omega
    have h4 : i.succ ≤ (4 : Fin 5) := by omega
    exact ⟨((vertex_strictMono D H).monotone h0).trans hi.1,
      hi.2.trans ((vertex_strictMono D H).monotone h4)⟩
  · intro x hx
    apply mem_iUnion.mpr
    by_cases h₁x : x ≤ vertex D 1
    · exact ⟨0,⟨hx.1,h₁x⟩⟩
    by_cases h₂x : x ≤ vertex D 2
    · exact ⟨1,⟨le_of_lt (lt_of_not_ge h₁x),h₂x⟩⟩
    by_cases h₃x : x ≤ vertex D 3
    · exact ⟨2,⟨le_of_lt (lt_of_not_ge h₂x),h₃x⟩⟩
    exact ⟨3,⟨le_of_lt (lt_of_not_ge h₃x),hx.2⟩⟩

theorem edge_connected (H : WindowGeometry D) (i : Fin 4) :
    IsConnected (edge D i) := by
  apply isConnected_Icc
  exact (vertex_strictMono D H (by omega : i.castSucc < i.succ)).le

theorem edge_interiors_disjoint (H : WindowGeometry D)
    (i j : Fin 4) (hij : i < j) :
    Disjoint (Ioo (vertex D i.castSucc) (vertex D i.succ))
      (Ioo (vertex D j.castSucc) (vertex D j.succ)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hle : i.succ ≤ j.castSucc := by omega
  have hh := (vertex_strictMono D H).monotone hle
  exact (not_lt_of_ge hh) (hy.1.trans hx.2)

theorem one_cell_minimal (S : Set ℝ) (hS : IsPreconnected S)
    (hleft : vertex D 0 ∈ S) (hright : vertex D 4 ∈ S) :
    (Target D : Set ℝ) ⊆ S :=
  hS.Icc_subset hleft hright

/-- The complement of any point in the actual target has only the two
ordered interval sides; no contracted inactive atom creates a third
branch. -/
theorem target_cut_two_sides (t : Target D) :
    (Target D : Set ℝ) \ {t.val} =
      Ico (vertex D 0) t.val ∪ Ioc t.val (vertex D 4) ∧
    IsPreconnected (Ico (vertex D 0) t.val) ∧
    IsPreconnected (Ioc t.val (vertex D 4)) := by
  have ht : t.val ∈ Icc (vertex D 0) (vertex D 4) := t.property
  refine ⟨?_,isPreconnected_Ico,isPreconnected_Ioc⟩
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    have hxc : x ∈ Icc (vertex D 0) (vertex D 4) := hx
    have hne : x ≠ t.val := hn
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨hxc.1,h⟩
    · exact Or.inr ⟨h,hxc.2⟩
  · rintro (hx | hx)
    · exact ⟨⟨hx.1,hx.2.le.trans ht.2⟩,ne_of_lt hx.2⟩
    · exact ⟨⟨ht.1.trans hx.1.le,hx.2⟩,ne_of_gt hx.1⟩

theorem interval_domain_saturated (a b : Spine D.a)
    (ha : EndAtom D a) (hb : EndAtom D b) (x y : Spine D.a)
    (hx : x ∈ Icc a b) (he : pi D x = pi D y) : y ∈ Icc a b := by
  have hxy : coord D x = coord D y := congrArg Subtype.val he
  constructor
  · by_contra hn
    have hy : y.val < a.val := lt_of_not_ge hn
    have hlt := coord_strict_at_right D y a ha hy
    have hle := coord_mono D hx.1
    rw [hxy] at hle
    exact (not_lt_of_ge hle) hlt
  · by_contra hn
    have hy : b.val < y.val := lt_of_not_ge hn
    have hlt := coord_strict_at_left D b y hb hy
    have hle := coord_mono D hx.2
    rw [hxy] at hle
    exact (not_lt_of_ge hle) hlt

theorem branch_domain_saturated (H : WindowGeometry D) (k : Bool)
    (x y : Spine D.a) (hx : x ∈ range (D.branch k))
    (he : pi D x = pi D y) : y ∈ range (D.branch k) := by
  cases k
  · rw [H.minus_range] at hx ⊢
    exact interval_domain_saturated D _ _ H.left_atom H.minus_atom x y hx he
  · rw [H.plus_range] at hx ⊢
    exact interval_domain_saturated D _ _ H.plus_atom H.right_atom x y hx he

/-- Real interval order and exact physical inventory pullback reflect
the component relation through either univalent branch. This also
controls all nonterminal end atoms, not just finite words. -/
theorem branch_reflect (H : WindowGeometry D) (k : Bool) (x y : Spine D.a)
    (he : pi D (D.branch k x) = pi D (D.branch k y)) :
    pi D x = pi D y := by
  have hordered (u v : Spine D.a) (huv : u.val ≤ v.val)
      (h : pi D (D.branch k u) = pi D (D.branch k v)) : pi D u = pi D v := by
    have hor := (pi_eq_iff D _ _).1 h
    have hrel : AtomRel (inventory D) (D.branch k u) (D.branch k v) :=
      (atomProjection_eq_iff _ _ _).1 hor
    apply (pi_eq_iff D u v).2
    apply (atomProjection_eq_iff _ _ _).2
    apply (interval_atomRel_iff _ u v huv).2
    cases k
    · have hle := H.minus_anti (show u ≤ v from huv)
      have hr := (interval_atomRel_iff _ (D.branch false v) (D.branch false u) hle).1
        ((atomProjection_eq_iff _ _ _).1 hor.symm)
      rcases hr with heq | hI
      · exact Or.inl ((branch_injective D false heq).symm)
      · right
        intro t ht
        let z : Spine D.a := ⟨t,⟨u.property.1.trans ht.1,ht.2.trans v.property.2⟩⟩
        have hz : (D.branch false z).val ∈ realInventory (inventory D) :=
          hI ⟨H.minus_anti (show z ≤ v from ht.2),
              H.minus_anti (show u ≤ z from ht.1)⟩
        obtain ⟨w,hw,heq⟩ := hz
        have hw' : w = D.branch false z := Subtype.ext heq
        rw [hw'] at hw
        exact ⟨z,(branch_inventory_iff D false z).1 hw,rfl⟩
    · have hle := H.plus_mono (show u ≤ v from huv)
      rcases (interval_atomRel_iff _ (D.branch true u) (D.branch true v) hle).1 hrel
        with heq | hI
      · exact Or.inl (branch_injective D true heq)
      · right
        intro t ht
        let z : Spine D.a := ⟨t,⟨u.property.1.trans ht.1,ht.2.trans v.property.2⟩⟩
        have hz : (D.branch true z).val ∈ realInventory (inventory D) :=
          hI ⟨H.plus_mono (show u ≤ z from ht.1),
              H.plus_mono (show z ≤ v from ht.2)⟩
        obtain ⟨w,hw,heq⟩ := hz
        have hw' : w = D.branch true z := Subtype.ext heq
        rw [hw'] at hw
        exact ⟨z,(branch_inventory_iff D true z).1 hw,rfl⟩
  rcases le_total x.val y.val with h | h
  · exact hordered x y h he
  · exact (hordered y x h he.symm).symm

theorem branch_preserve (k : Bool) (x y : Spine D.a)
    (he : pi D x = pi D y) : pi D (D.branch k x) = pi D (D.branch k y) := by
  apply (pi_eq_iff D _ _).2
  apply (atomProjection_eq_iff _ _ _).2
  apply atomRel_map _ _ _ (D.branch_continuous k)
    (fun z hz => (branch_inventory_iff D k z).2 hz)
  exact (atomProjection_eq_iff _ _ _).1 ((pi_eq_iff D x y).1 he)

/-- Entire fibers, including the atom labels and singleton gap
points, transport bijectively under each physical branch. -/
theorem branch_fiber_exact (H : WindowGeometry D) (k : Bool) (x : Spine D.a) :
    pi D ⁻¹' {pi D (D.branch k x)} =
      D.branch k '' (pi D ⁻¹' {pi D x}) := by
  ext y
  constructor
  · intro hy
    have hdom := branch_domain_saturated D H k (D.branch k x) y ⟨x,rfl⟩
      (show pi D y = pi D (D.branch k x) from hy).symm
    obtain ⟨z,rfl⟩ := hdom
    exact ⟨z,branch_reflect D H k z x hy,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact branch_preserve D k z x hz

def domainImage (k : Bool) : Set (Target D) :=
  pi D '' range (D.branch k)

def domainPoint (k : Bool) (x : Spine D.a) : domainImage D k :=
  ⟨pi D (D.branch k x),D.branch k x,⟨x,rfl⟩,rfl⟩

theorem domainPoint_surjective (k : Bool) : Surjective (domainPoint D k) := by
  intro y
  obtain ⟨z,⟨x,rfl⟩,he⟩ := y.property
  exact ⟨x,Subtype.ext he⟩

theorem domainPoint_continuous (k : Bool) : Continuous (domainPoint D k) :=
  ((pi_continuous D).comp (D.branch_continuous k)).subtype_mk _

/-- A cellular factor is constructed on the complete selected branch
interval, not merely on the pre-root Cantor inventory. Its value is
the quotient of the actual sixth iterate. -/
theorem full_branch_factor (H : WindowGeometry D) (k : Bool) :
    ∃ τ : domainImage D k → Target D, Continuous τ ∧
      (∀ x : Spine D.a, τ (domainPoint D k x) = pi D x) ∧
      (∀ x : Spine D.a, (τ (domainPoint D k x)).val =
        gapCoordinate (realInventory (inventory D)) (-D.a)
          (orbit (D.c : ℂ) 6 ((D.branch k x).val : ℂ)).re) := by
  classical
  let ρ := domainPoint D k
  let τ : domainImage D k → Target D :=
    fun t => pi D (Classical.choose (domainPoint_surjective D k t))
  have hsem (x : Spine D.a) : τ (ρ x) = pi D x := by
    have h := Classical.choose_spec (domainPoint_surjective D k (ρ x))
    exact branch_reflect D H k _ x (congrArg Subtype.val h)
  letI : CompactSpace (Spine D.a) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (τ ∘ ρ) := by
    have he : τ ∘ ρ = pi D := funext hsem
    rw [he]
    exact pi_continuous D
  refine ⟨τ,?_,hsem,?_⟩
  · apply continuous_iff_isClosed.mpr
    intro S hS
    have he : τ ⁻¹' S = ρ '' ((τ ∘ ρ) ⁻¹' S) := by
      ext t
      constructor
      · intro ht
        obtain ⟨x,hx⟩ := domainPoint_surjective D k t
        refine ⟨x,?_,hx⟩
        change τ (ρ x) ∈ S
        rwa [hx]
      · rintro ⟨x,hx,rfl⟩
        exact hx
    rw [he]
    exact (domainPoint_continuous D k).isClosedMap _ (hS.preimage hc)
  · intro x
    rw [hsem x,D.branch_inverse k x,Complex.ofReal_re]
    rfl

theorem branch_at_right_exact (k : Bool) :
    D.branch k (rightPoint D) = if k then rightPoint D else leftPoint D := by
  cases k
  · apply Subtype.ext
    exact D.branch_at_right false
  · apply Subtype.ext
    exact D.branch_at_right true

/-- The selected domain images are the two outer edges of the fixed
five-vertex path. All endpoints are original physical branch boundary
marks, and the terminal cluster is not a source of these arrows. -/
theorem domain_images_are_edges (H : WindowGeometry D) (k : Bool) :
    (Subtype.val : Target D → ℝ) '' domainImage D k =
      if k then edge D 3 else edge D 0 := by
  letI : PreconnectedSpace (Spine D.a) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f : Spine D.a → ℝ := fun x => coord D (D.branch k x)
  have hf : Continuous f :=
    continuous_subtype_val.comp ((pi_continuous D).comp (D.branch_continuous k))
  have hconn : IsPreconnected (range f) := isPreconnected_range hf
  have he : (Subtype.val : Target D → ℝ) '' domainImage D k = range f := by
    ext t
    constructor
    · rintro ⟨u,⟨z,⟨x,rfl⟩,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨pi D (D.branch k x),⟨D.branch k x,⟨x,rfl⟩,rfl⟩,rfl⟩
  rw [he]
  cases k
  · change range f = Icc (coord D (leftPoint D)) (coord D (minusPoint D))
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      have hz : D.branch false z ∈ Icc (leftPoint D) (minusPoint D) := by
        rw [← H.minus_range]
        exact ⟨z,rfl⟩
      exact ⟨coord_mono D hz.1,coord_mono D hz.2⟩
    · apply hconn.Icc_subset
      · exact ⟨rightPoint D,by change coord D (D.branch false (rightPoint D)) = _;
          rw [branch_at_right_exact D false]; rfl⟩
      · exact ⟨leftPoint D,rfl⟩
  · change range f = Icc (coord D (plusPoint D)) (coord D (rightPoint D))
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      have hz : D.branch true z ∈ Icc (plusPoint D) (rightPoint D) := by
        rw [← H.plus_range]
        exact ⟨z,rfl⟩
      exact ⟨coord_mono D hz.1,coord_mono D hz.2⟩
    · apply hconn.Icc_subset
      · exact ⟨leftPoint D,rfl⟩
      · exact ⟨rightPoint D,by change coord D (D.branch true (rightPoint D)) = _;
          rw [branch_at_right_exact D true]; rfl⟩

/-- The physical order on the two branch intervals induces the signed
order on the quotient, with strictness whenever the target points
are distinct. This is the ribbon path's side transport convention. -/
theorem signed_branch_order (H : WindowGeometry D) (x y : Spine D.a)
    (h : coord D x < coord D y) :
    coord D (D.branch false y) < coord D (D.branch false x) ∧
      coord D (D.branch true x) < coord D (D.branch true y) := by
  have hxy : x ≤ y := by
    by_contra hn
    exact (not_le_of_gt h) (coord_mono D (le_of_lt (lt_of_not_ge hn)))
  constructor
  · apply lt_of_le_of_ne (coord_mono D (H.minus_anti hxy))
    intro he
    have hq := branch_reflect D H false y x (Subtype.ext he)
    exact (ne_of_lt h) (congrArg Subtype.val hq.symm)
  · apply lt_of_le_of_ne (coord_mono D (H.plus_mono hxy))
    intro he
    have hq := branch_reflect D H true x y (Subtype.ext he)
    exact (ne_of_lt h) (congrArg Subtype.val hq)

/-- The complete gate catalogue of this restricted window is the four
specified intrinsic records. It is not a rule that discards gates
from a larger native proof-use catalogue. -/
def windowGates : Finset TipGate :=
  {TipGate.leftEnd,TipGate.rootLoUpper,TipGate.rightEnd,TipGate.rootLoLower}

theorem window_gate_collision_excluded : IntrinsicGateResidual windowGates := by
  simp [IntrinsicGateResidual,windowGates]

theorem window_gate_signature_injective :
    Injective (fun g : {g : TipGate // g ∈ windowGates} =>
      gateSignature (inventory D) (gateLanding D) gateSide g.val) :=
  (fixed_intrinsic_signature_test D windowGates).2 window_gate_collision_excluded

/-- The full boundary traversal of the five-vertex path has eight
slots. The four declared gate slots are 0,2,4,6, in that order. -/
def ribbonFlag (g : TipGate) : Fin 8 :=
  ⟨2 * (flagOrder (gateFlag g)).val,by omega⟩

theorem ribbon_flag_injective :
    Injective (fun g : {g : TipGate // g ∈ windowGates} => ribbonFlag g.val) := by
  intro g h he
  apply (fixed_intrinsic_gate_test windowGates).2 window_gate_collision_excluded
  have hh := congrArg Fin.val he
  change 2 * (flagOrder (gateFlag g.val)).val =
      2 * (flagOrder (gateFlag h.val)).val at hh
  have he' : flagOrder (gateFlag g.val) = flagOrder (gateFlag h.val) :=
    Fin.ext (by omega)
  have hi : Injective flagOrder := by
    intro a b hab
    cases a <;> cases b <;> simp_all [flagOrder]
  exact hi he'

theorem ribbon_flag_order (g h : TipGate) (hle : gateOrder g ≤ gateOrder h) :
    ribbonFlag g ≤ ribbonFlag h := by
  have hh := gate_order_preserved g h hle
  change (flagOrder (gateFlag g)).val ≤ (flagOrder (gateFlag h)).val at hh
  change 2 * (flagOrder (gateFlag g)).val ≤ 2 * (flagOrder (gateFlag h)).val
  omega

theorem window_incidence_bound : windowGates.card + Fintype.card (Fin 5) ≤ 9 := by
  decide

/-- The physical real spine is full and lies in the actual Julia set,
using the source's empty-interior filled-set property. -/
theorem physical_carrier_full (H : WindowGeometry D) :
    IsConnected (physicalRoot D).root ∧ IsCompact (physicalRoot D).root ∧
      IsConnected ((physicalRoot D).root)ᶜ ∧
      (physicalRoot D).root ⊆ frontier (quadraticFilled (D.c : ℂ)) := by
  have h := quadratic_filled_compact_subcarrier_full (D.c : ℂ) (physicalRoot D).root
    (physicalRoot D).compact_root (physicalRoot D).root_in_filled H.empty_interior
  refine ⟨(physicalRoot D).connected_root,(physicalRoot D).compact_root,h.2,?_⟩
  rw [frontier,(quadratic_filled_compact (D.c : ℂ)).isClosed.closure_eq,
    H.empty_interior,diff_empty]
  exact (physicalRoot D).root_in_filled

end
end LoopsNativeTipWindowExtraction
