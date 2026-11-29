import QuadraticEscape

/-!
# Canonical connected history refinement for physical partial returns

The carrier is a subset of the actual quadratic plane. The arrows are
specified restrictions of actual polynomial iterates, not vertex maps.
A history observation remembers definedness as well as the output.
Connected components of its fibers give the coarsest compatible
connected-fiber refinement. Finite ribbon-tree realization is a separate
geometric problem.
-/

namespace LoopsPhysicalHistoryRefinement

open Set Function QuadraticEscape

noncomputable section

structure PhysicalReturns (A : Type*) where
  c : ℂ
  carrier : Set ℂ
  domain : A → Set carrier
  time : A → ℕ
  maps : ∀ a (x : carrier), x ∈ domain a →
    orbit c (time a) (x : ℂ) ∈ carrier

variable {A : Type*} (P : PhysicalReturns A)

/-- Outside the specified domain the extension is never observed. -/
def step (a : A) (x : P.carrier) : P.carrier := by
  classical
  exact if h : x ∈ P.domain a then
    ⟨orbit P.c (P.time a) (x : ℂ), P.maps a x h⟩ else x

theorem step_physical (a : A) (x : P.carrier) (hx : x ∈ P.domain a) :
    (step P a x : ℂ) = orbit P.c (P.time a) (x : ℂ) := by
  classical
  simp [step,hx]

theorem step_continuousOn (a : A) : ContinuousOn (step P a) (P.domain a) := by
  classical
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun x : P.domain a => step P a x.val)
  have h : Continuous (fun x : P.domain a =>
      orbit P.c (P.time a) (x.val : ℂ)) :=
    (orbit_continuous (P.time a)).comp
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))
  have he : (fun x : P.domain a => step P a x.val) =
      (fun x : P.domain a =>
        (⟨orbit P.c (P.time a) (x.val : ℂ), P.maps a x.val x.property⟩ : P.carrier)) := by
    funext x
    simp [step,x.property]
  rw [he]
  exact h.subtype_mk _

/-- Words use only the supplied partial arrows. An illegal word has no
observation; even the empty word retains the original observation. -/
def observeWord {Y : Type*} (P : PhysicalReturns A) (p : P.carrier → Y) : List A → P.carrier → Option Y
  | [], x => some (p x)
  | a :: w, x => by
    classical
    exact if x ∈ P.domain a then observeWord P p w (step P a x) else none

def history {Y : Type*} (p : P.carrier → Y) (x : P.carrier) : Set P.carrier :=
  {y | ∀ w, observeWord P p w y = observeWord P p w x}

def historyComponent {Y : Type*} (p : P.carrier → Y) (x : P.carrier) :
    Set P.carrier :=
  connectedComponentIn (history P p x) x

theorem historyComponent_self {Y : Type*} (p : P.carrier → Y) (x : P.carrier) :
    x ∈ historyComponent P p x :=
  mem_connectedComponentIn (fun _ => rfl)

theorem history_domain {Y : Type*} (p : P.carrier → Y) (a : A)
    {x y : P.carrier} (hx : x ∈ P.domain a) (hy : y ∈ history P p x) :
    y ∈ P.domain a := by
  classical
  by_contra h
  have he := hy [a]
  simp [observeWord,hx,h] at he

theorem historyComponent_eq_iff {Y : Type*} (p : P.carrier → Y)
    (x y : P.carrier) :
    y ∈ historyComponent P p x ↔ historyComponent P p y = historyComponent P p x := by
  constructor
  · intro hy
    have h := connectedComponentIn_subset (history P p x) x hy
    have he : history P p y = history P p x := by
      ext z
      constructor
      · intro hz w
        exact (hz w).trans (h w)
      · intro hz w
        exact (hz w).trans (h w).symm
    change connectedComponentIn (history P p y) y =
      connectedComponentIn (history P p x) x
    rw [he]
    exact (connectedComponentIn_eq hy).symm
  · intro he
    rw [← he]
    exact historyComponent_self P p y

/-- A legal physical arrow takes the entire connected history fiber into
one connected history fiber. No compatibility of the observation is
assumed, and no inverse branch is assumed at a critical step. -/
theorem historyComponent_step {Y : Type*} (p : P.carrier → Y) (a : A)
    (x : P.carrier) (hx : x ∈ P.domain a) :
    MapsTo (step P a) (historyComponent P p x)
      (historyComponent P p (step P a x)) := by
  classical
  have hD : historyComponent P p x ⊆ P.domain a := by
    intro y hy
    exact history_domain P p a hx (connectedComponentIn_subset _ _ hy)
  have him : step P a '' historyComponent P p x ⊆ history P p (step P a x) := by
    rintro _ ⟨y,hy,rfl⟩
    have h := connectedComponentIn_subset (history P p x) x hy
    intro w
    have he := h (a :: w)
    simpa [observeWord,hx,hD hy] using he
  have hpc : IsPreconnected (step P a '' historyComponent P p x) :=
    isPreconnected_connectedComponentIn.image _ ((step_continuousOn P a).mono hD)
  have hhit : step P a x ∈ step P a '' historyComponent P p x :=
    ⟨x,historyComponent_self P p x,rfl⟩
  intro y hy
  exact hpc.subset_connectedComponentIn hhit him ⟨y,hy,rfl⟩

def historySetoid {Y : Type*} (p : P.carrier → Y) : Setoid P.carrier where
  r x y := historyComponent P p x = historyComponent P p y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev HistoryQuotient {Y : Type*} (p : P.carrier → Y) :=
  Quotient (historySetoid P p)

def projection {Y : Type*} (p : P.carrier → Y) :
    P.carrier → HistoryQuotient P p := @Quotient.mk' _ (historySetoid P p)

theorem projection_eq_iff {Y : Type*} (p : P.carrier → Y) (x y : P.carrier) :
    projection P p x = projection P p y ↔ y ∈ historyComponent P p x := by
  constructor
  · intro h
    have he : historyComponent P p x = historyComponent P p y :=
      @Quotient.exact _ (historySetoid P p) x y h
    exact (historyComponent_eq_iff P p x y).2 he.symm
  · intro h
    exact @Quotient.sound _ (historySetoid P p) x y
      ((historyComponent_eq_iff P p x y).1 h).symm

theorem projection_continuous {Y : Type*} (p : P.carrier → Y) :
    Continuous (projection P p) := by
  change Continuous (@Quotient.mk' _ (historySetoid P p))
  exact continuous_quotient_mk'

theorem projection_surjective {Y : Type*} (p : P.carrier → Y) :
    Surjective (projection P p) := by
  intro t
  refine Quotient.inductionOn t ?_
  intro x
  exact ⟨x,rfl⟩

theorem projection_fiber {Y : Type*} (p : P.carrier → Y) (x : P.carrier) :
    projection P p ⁻¹' {projection P p x} = historyComponent P p x := by
  ext y
  change projection P p y = projection P p x ↔ y ∈ historyComponent P p x
  rw [eq_comm]
  exact projection_eq_iff P p x y

theorem projection_connected_fibers {Y : Type*} (p : P.carrier → Y)
    (t : HistoryQuotient P p) :
    IsPreconnected (projection P p ⁻¹' {t}) := by
  obtain ⟨x,rfl⟩ := projection_surjective P p t
  rw [projection_fiber P p x]
  exact isPreconnected_connectedComponentIn

theorem projection_refines {Y : Type*} (p : P.carrier → Y) (x y : P.carrier)
    (h : projection P p x = projection P p y) : p x = p y := by
  have hm := (projection_eq_iff P p x y).1 h
  have hh := connectedComponentIn_subset (history P p x) x hm
  have he : some (p y) = some (p x) := hh []
  exact (Option.some.inj he).symm

/-- The equality conditions are used only to express the universal
property. They are proved for the canonical refinement, not assumed. -/
def Compatible {Y : Type*} (r : P.carrier → Y) : Prop :=
  (∀ a x y, r x = r y → (x ∈ P.domain a ↔ y ∈ P.domain a)) ∧
  (∀ a x y, x ∈ P.domain a → y ∈ P.domain a → r x = r y →
    r (step P a x) = r (step P a y))

theorem projection_compatible {Y : Type*} (p : P.carrier → Y) :
    Compatible P (projection P p) := by
  constructor
  · intro a x y he
    constructor
    · intro hx
      exact history_domain P p a hx
        (connectedComponentIn_subset _ _ ((projection_eq_iff P p x y).1 he))
    · intro hy
      exact history_domain P p a hy
        (connectedComponentIn_subset _ _ ((projection_eq_iff P p y x).1 he.symm))
  · intro a x y hx _ he
    exact (projection_eq_iff P p (step P a x) (step P a y)).2
      (historyComponent_step P p a x hx ((projection_eq_iff P p x y).1 he))

/-- Every connected-fiber compatible refinement factors through the
canonical partition at the level of equality of points. This proves
coarseness, not just existence of some compatible refinement. -/
theorem projection_coarsest {Y Z : Type*} (p : P.carrier → Y)
    (r : P.carrier → Z) (hcompat : Compatible P r)
    (href : ∀ x y, r x = r y → p x = p y)
    (hconn : ∀ t, IsPreconnected (r ⁻¹' {t}))
    (x y : P.carrier) (hxy : r x = r y) :
    projection P p x = projection P p y := by
  classical
  have hw : ∀ w : List A, ∀ x y : P.carrier, r x = r y →
      observeWord P p w y = observeWord P p w x := by
    intro w
    induction w with
    | nil =>
      intro x y h
      exact congrArg some (href x y h).symm
    | cons a w ih =>
      intro x y he
      by_cases hx : x ∈ P.domain a
      · have hy := (hcompat.1 a x y he).1 hx
        simpa [observeWord,hx,hy] using
          ih (step P a x) (step P a y) (hcompat.2 a x y hx hy he)
      · have hy : y ∉ P.domain a := fun h => hx ((hcompat.1 a x y he).2 h)
        simp [observeWord,hx,hy]
  have hsub : r ⁻¹' {r x} ⊆ history P p x := by
    intro z hz w
    exact hw w x z (show r z = r x from hz).symm
  have hx : x ∈ r ⁻¹' {r x} := by simp
  have hy : y ∈ r ⁻¹' {r x} := hxy.symm
  exact (projection_eq_iff P p x y).2
    ((hconn (r x)).subset_connectedComponentIn hx hsub hy)

theorem projection_fixed_point {Y : Type*} (p : P.carrier → Y)
    (hcompat : Compatible P p) (hconn : ∀ t, IsPreconnected (p ⁻¹' {t}))
    (x y : P.carrier) :
    projection P p x = projection P p y ↔ p x = p y :=
  ⟨projection_refines P p x y,
    projection_coarsest P p p hcompat (fun _ _ h => h) hconn x y⟩

/-- A saturated physical domain in a compact carrier gives a continuous
partial factor into a Hausdorff target, even when that domain is not
closed. A closed carrier projection restricts to a closed map on the
preimage of any target subspace. No cellular map is postulated. -/
theorem continuous_partial_factor {T : Type*} [TopologicalSpace T] [T2Space T]
    (π : P.carrier → T) (hp : Continuous π) (hcompat : Compatible P π)
    (a : A) (hC : IsCompact P.carrier) :
    ∃ τ : (π '' P.domain a) → T, Continuous τ ∧
      ∀ x : P.domain a, τ ⟨π x.val, x.val, x.property, rfl⟩ = π (step P a x.val) := by
  classical
  let ρ : P.domain a → (π '' P.domain a) :=
    fun x => ⟨π x.val, x.val, x.property, rfl⟩
  let τ : (π '' P.domain a) → T :=
    fun t => π (step P a (Classical.choose t.property))
  have hsem (x : P.domain a) : τ (ρ x) = π (step P a x.val) := by
    have h := Classical.choose_spec (ρ x).property
    exact hcompat.2 a _ _ h.1 x.property h.2
  have hs : Surjective ρ := by
    intro t
    obtain ⟨x,hx,hxt⟩ := t.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxt⟩
  have hc : Continuous (τ ∘ ρ) := by
    have he : τ ∘ ρ = fun x : P.domain a => π (step P a x.val) := funext hsem
    rw [he]
    exact hp.comp (continuousOn_iff_continuous_restrict.mp (step_continuousOn P a))
  letI : CompactSpace P.carrier := isCompact_iff_compactSpace.mp hC
  have hclosed : IsClosedMap ρ := by
    intro F hF
    obtain ⟨S,hS,rfl⟩ := isClosed_induced_iff.mp hF
    have he : ρ '' ((Subtype.val : P.domain a → P.carrier) ⁻¹' S) =
        (Subtype.val : (π '' P.domain a) → T) ⁻¹' (π '' S) := by
      ext t
      constructor
      · rintro ⟨x,hx,hxt⟩
        exact ⟨x.val,hx,congrArg Subtype.val hxt⟩
      · rintro ⟨x,hx,hxt⟩
        obtain ⟨y,hy,hyt⟩ := t.property
        have hxD := (hcompat.1 a x y (hxt.trans hyt.symm)).2 hy
        exact ⟨⟨x,hxD⟩,hx,Subtype.ext hxt⟩
    rw [he]
    exact (hp.isClosedMap S hS).preimage continuous_subtype_val
  refine ⟨τ,?_,hsem⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  have he : τ ⁻¹' S = ρ '' ((τ ∘ ρ) ⁻¹' S) := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx⟩ := hs t
      refine ⟨x,?_,hx⟩
      change τ (ρ x) ∈ S
      rw [hx]
      exact ht
    · rintro ⟨x,hx,rfl⟩
      exact hx
  rw [he]
  exact hclosed _ (hS.preimage hc)

/-- Any compatible monotone compact Hausdorff realization is unchanged
by the canonical connected history refinement, up to a homeomorphism. -/
theorem history_fixed_homeomorph {T : Type*} [TopologicalSpace T] [T2Space T]
    (hC : IsCompact P.carrier) (p : P.carrier → T) (hp : Continuous p)
    (hs : Surjective p) (hcompat : Compatible P p)
    (hconn : ∀ t, IsPreconnected (p ⁻¹' {t})) :
    ∃ e : HistoryQuotient P p ≃ₜ T, ∀ x, e (projection P p x) = p x := by
  classical
  let f : HistoryQuotient P p → T := Quotient.lift p (by
    intro x y h
    exact projection_refines P p x y (@Quotient.sound _ (historySetoid P p) x y h))
  have hf : Continuous f := hp.quotient_lift _
  have hbij : Bijective f := by
    constructor
    · intro u v huv
      obtain ⟨x,rfl⟩ := projection_surjective P p u
      obtain ⟨y,rfl⟩ := projection_surjective P p v
      exact (projection_fixed_point P p hcompat hconn x y).2 huv
    · intro t
      obtain ⟨x,rfl⟩ := hs t
      exact ⟨projection P p x,rfl⟩
  letI : CompactSpace P.carrier := isCompact_iff_compactSpace.mp hC
  letI : CompactSpace (HistoryQuotient P p) :=
    Function.Surjective.compactSpace (projection_continuous P p) (projection_surjective P p)
  let e := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  exact ⟨e,fun _ => rfl⟩

/-- Static conditions are imposed on the actual projected carrier and
its given marks. The arrow test is a pointwise relation on source and
target positions (for example, vertex and cell/side/orbit labels).
This deliberately does not assume equality preservation. -/
def Extracted {T : Type*} [TopologicalSpace T] (Good : (P.carrier → T) → Prop)
    (Test : A → T → T → Prop) (π : P.carrier → T) : Prop :=
  Continuous π ∧ Surjective π ∧ (∀ t, IsPreconnected (π ⁻¹' {t})) ∧ Good π ∧
    (∀ a x y, π x = π y → (x ∈ P.domain a ↔ y ∈ P.domain a)) ∧
    ∀ a, ∃ τ : (π '' P.domain a) → T, Continuous τ ∧
      (∀ x : P.domain a, τ ⟨π x.val,x.val,x.property,rfl⟩ = π (step P a x.val)) ∧
      ∀ t, Test a t.val (τ t)

/-- The residual realization problem has no descended arrows or
fiberwise equality-preservation hypothesis. The observations may be
chosen from the native marking records. -/
def HistoryTreeRealization {T : Type*} [TopologicalSpace T]
    (Good : (P.carrier → T) → Prop) (Test : A → T → T → Prop) : Prop :=
  ∃ (p : P.carrier → T) (e : HistoryQuotient P p ≃ₜ T),
    Good (e ∘ projection P p) ∧
      ∀ a (x : P.domain a),
        Test a (e (projection P p x.val)) (e (projection P p (step P a x.val)))

/-- Exact decomposition for a prescribed geometric target. The remaining
realization problem is to exhibit a homeomorphism from the already
constructed history quotient to the target, with its static marks and
physical pointwise tests. The entire continuous partial-arrow system
then follows. Conversely an extracted quotient is a fixed point of the
construction, so this decomposition loses no extracted quotient. -/
theorem extraction_iff_history_realization {T : Type*} [TopologicalSpace T] [T2Space T]
    (hC : IsCompact P.carrier)
    (Good : (P.carrier → T) → Prop) (Test : A → T → T → Prop) :
    (∃ π : P.carrier → T, Extracted P Good Test π) ↔
      HistoryTreeRealization P Good Test := by
  unfold HistoryTreeRealization
  constructor
  · rintro ⟨π,hp,hs,hconn,hgood,hsat,harrow⟩
    have hcompat : Compatible P π := by
      refine ⟨hsat,?_⟩
      intro a x y hx hy he
      obtain ⟨τ,_,hτ,_⟩ := harrow a
      have ht : (⟨π x,x,hx,rfl⟩ : π '' P.domain a) =
          ⟨π y,y,hy,rfl⟩ := Subtype.ext he
      exact (hτ ⟨x,hx⟩).symm.trans ((congrArg τ ht).trans (hτ ⟨y,hy⟩))
    obtain ⟨e,he⟩ := history_fixed_homeomorph P hC π hp hs hcompat hconn
    refine ⟨π,e,?_,?_⟩
    · have heq : e ∘ projection P π = π := funext he
      rwa [heq]
    · intro a x
      obtain ⟨τ,_,hτ,ht⟩ := harrow a
      rw [he,he,← hτ x]
      exact ht ⟨π x.val,x.val,x.property,rfl⟩
  · rintro ⟨p,e,hgood,htest⟩
    let π := e ∘ projection P p
    have hc : Compatible P π := by
      have h := projection_compatible P p
      constructor
      · intro a x y he
        exact h.1 a x y (e.injective he)
      · intro a x y hx hy he
        exact congrArg e (h.2 a x y hx hy (e.injective he))
    have hm (t : T) : IsPreconnected (π ⁻¹' {t}) := by
      obtain ⟨s,rfl⟩ := e.surjective t
      have he : π ⁻¹' {e s} = projection P p ⁻¹' {s} := by
        ext x
        change e (projection P p x) = e s ↔ projection P p x = s
        exact ⟨fun h => e.injective h,fun h => congrArg e h⟩
      rw [he]
      exact projection_connected_fibers P p s
    have hp : Continuous π := e.continuous.comp (projection_continuous P p)
    refine ⟨π,hp,e.surjective.comp (projection_surjective P p),hm,hgood,hc.1,?_⟩
    intro a
    obtain ⟨τ,hτ,hs⟩ := continuous_partial_factor P π hp hc a hC
    refine ⟨τ,hτ,hs,?_⟩
    intro t
    obtain ⟨x,hx,hxt⟩ := t.property
    have he : (⟨π x,x,hx,rfl⟩ : π '' P.domain a) = t := Subtype.ext hxt
    rw [← he,hs ⟨x,hx⟩]
    exact htest a ⟨x,hx⟩

/-- The actual full-carrier and native marking requirements are
supplied by the source-specific predicate Native on physical records.
Compactness is the only part of that record used in the dynamics proof. -/
def NativeCarrierRecord (Native : PhysicalReturns A → Prop) : Prop :=
  IsCompact P.carrier ∧ Native P

/-- Upper semicontinuity of the carrier's fiber decomposition, stated
using open neighborhoods of entire fibers in the physical carrier. -/
def UpperSemicontinuousFibers {T : Type*} [TopologicalSpace T]
    (π : P.carrier → T) : Prop :=
  ∀ (t : T) (U : Set P.carrier), IsOpen U → π ⁻¹' {t} ⊆ U →
    ∃ V : Set T, IsOpen V ∧ t ∈ V ∧ π ⁻¹' V ⊆ U

theorem upper_semicontinuous_fibers {T : Type*} [TopologicalSpace T] [T2Space T]
    (hC : IsCompact P.carrier) (π : P.carrier → T) (hp : Continuous π) :
    UpperSemicontinuousFibers P π := by
  letI : CompactSpace P.carrier := isCompact_iff_compactSpace.mp hC
  intro t U hU hsub
  refine ⟨(π '' Uᶜ)ᶜ, (hp.isClosedMap Uᶜ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x,hx,hxt⟩
    exact hx (hsub (show x ∈ π ⁻¹' {t} from hxt))
  · intro x hx
    by_contra h
    exact hx ⟨x,h,rfl⟩

/-- The two named geometric tasks together imply extraction on the
same physical record, with all specified pointwise arrow tests and
upper semicontinuous connected fibers. Neither task supplies a
descended map. The native and marking predicates are retained,
not weakened. -/
theorem native_record_history_tree_implies_extraction
    {T : Type*} [TopologicalSpace T] [T2Space T]
    (Native : PhysicalReturns A → Prop)
    (Good : (P.carrier → T) → Prop) (Test : A → T → T → Prop)
    (hNative : NativeCarrierRecord P Native)
    (hTree : HistoryTreeRealization P Good Test) :
    Native P ∧ ∃ π : P.carrier → T, Extracted P Good Test π ∧
      UpperSemicontinuousFibers P π := by
  obtain ⟨π,hπ⟩ := (extraction_iff_history_realization P hNative.1 Good Test).2 hTree
  exact ⟨hNative.2,π,hπ,upper_semicontinuous_fibers P hNative.1 π hπ.1⟩

end
end LoopsPhysicalHistoryRefinement
