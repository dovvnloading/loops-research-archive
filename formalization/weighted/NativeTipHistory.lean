import NativeIntervalAtomQuotient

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
