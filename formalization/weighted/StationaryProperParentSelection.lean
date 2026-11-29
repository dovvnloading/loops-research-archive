import StationaryPhysicalItinerary
import PrimeEndSectorImpressions

/-!
# Native proper restriction endpoint selection

Only the tail at the specified deep end is used. The terminal proper
cover gives compactness in the ambient source surface, before passing
to the filled graph. Parent footprints are images of this same compact
connected limit, not independently chosen points or component labels.
-/

namespace LoopsStationaryProperParentSelection

open Set Function
open LoopsStationaryPhysicalItinerary

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- The actual physical cluster set of the indicated endpoint tail. -/
def endpointFootprint (M : Y → Z) (S : ℕ → Set Y) : Set Z :=
  ⋂ m, closure (M '' S m)

/-- A proper terminal projection confines a deep tail in the ambient
source. No immersion collar or physical endpoint is an input. All
continuous parent projections commute with the very same cluster set. -/
theorem proper_tail_covariance (P : Y → Z) (S : ℕ → Set Y)
    (hP : Continuous P) (hproper : IsProperMap P)
    (hcompact : IsCompact (closure (P '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m)) :
    (⋂ m, closure (S m)).Nonempty ∧
      IsPreconnected (⋂ m, closure (S m)) ∧
      ∀ M : Y → Z, Continuous M →
        M '' (⋂ m, closure (S m)) = endpointFootprint M S := by
  have hc (m : ℕ) : IsCompact (closure (S m)) := by
    have hsub : closure (S m) ⊆ P ⁻¹' closure (P '' S 0) := by
      apply closure_minimal _ (isClosed_closure.preimage hP)
      intro z hz
      exact subset_closure ⟨z, hnest (Nat.zero_le m) hz, rfl⟩
    exact (hproper.isCompact_preimage hcompact).of_isClosed_subset
      isClosed_closure hsub
  obtain ⟨hn, hp⟩ :=
    PrimeEndSectorFilters.nested_impression_connected S hnest hc hne hconn
  refine ⟨hn, hp, ?_⟩
  intro M hM
  have hd : Directed (· ⊇ ·) (fun m => closure (S m)) := by
    intro a b
    exact ⟨max a b, closure_mono (hnest (le_max_left a b)),
      closure_mono (hnest (le_max_right a b))⟩
  rw [LoopsLeastCarrier.directed_image_intersection M hM _ hc hd]
  have hcl (m : ℕ) : M '' closure (S m) = closure (M '' S m) :=
    PrimeEndSectorFilters.image_closure_eq_compact M hM (S m) (hc m)
  simp only [endpointFootprint, hcl]

/-- Genuine path tails meet the three set hypotheses. The parameter
radii decrease to zero in the application to a supplied proper path. -/
theorem proper_path_tail_data (γ : ℝ → Y) (r : ℕ → ℝ)
    (hr : Antitone r) (hpos : ∀ m, 0 < r m) (hle : ∀ m, r m ≤ 1)
    (hγ : ContinuousOn γ (Ioo (0 : ℝ) 1)) :
    Antitone (fun m => γ '' Ioo 0 (r m)) ∧
      (∀ m, (γ '' Ioo 0 (r m)).Nonempty) ∧
      ∀ m, IsPreconnected (γ '' Ioo 0 (r m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply image_mono
    intro t ht
    exact ⟨ht.1, ht.2.trans_le (hr hab)⟩
  · intro m
    exact (nonempty_Ioo.mpr (hpos m)).image γ
  · intro m
    exact isPreconnected_Ioo.image γ
      (hγ.mono (fun t ht => ⟨ht.1, ht.2.trans_le (hle m)⟩))

section Physical

variable {X : Type*} [TopologicalSpace X]

/-- The endpoint images are ordered from the root to the deep end.
Only raw critical-limb contacts, not selected-component contacts,
are read at the positive depths. At the root one may use either
connectedness of the whole root carrier or contact with Q0. -/
theorem central_parent_induction (F : X → X) (D T : Set X)
    (Q L A : ℕ → Set X) (q : ℕ → X) (a d : X) (n : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hDcomp : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hopen : IsOpenMap F) (hD : IsOpen D)
    (hcover : D ⊆ F '' D) (hinj : InjOn F (D ∩ F ⁻¹' D))
    (hL0 : L 0 = T ∩ D) (hLD : ∀ j ≤ n, L j ⊆ D)
    (hQ0 : IsPreconnected (Q 0))
    (hQsub : ∀ j ≤ n, Q j ⊆ L j)
    (hq : ∀ j ≤ n, q j ∈ Q j)
    (hQparent : ∀ j < n, F '' Q (j+1) = Q j)
    (hLparent : ∀ j < n, L (j+1) =
      connectedComponentIn (F ⁻¹' L j) (q (j+1)))
    (hAconn : ∀ j ≤ n, IsPreconnected (A j))
    (hAparent : ∀ j < n, F '' A (j+1) = A j)
    (hAT : A 0 ⊆ T) (havoid : a ∉ A 0)
    (hcontact : ∀ j ≤ n, (A j ∩ D).Nonempty)
    (hroot : IsPreconnected (L 0) ∨ (A 0 ∩ Q 0).Nonempty) :
    ∀ j, 0 < j → j ≤ n →
      A j ⊆ L j ∧ ∀ x ∈ A j,
        L j = connectedComponentIn ((F^[j]) ⁻¹' L 0) x := by
  have hAavoid : ∀ j ≤ n, a ∉ A j := by
    intro j
    induction j with
    | zero => exact fun _ => havoid
    | succ j ih =>
      intro hj ha
      have hf : F a ∈ F '' A (j+1) := ⟨a, ha, rfl⟩
      rw [hfix, hAparent j (by omega)] at hf
      exact ih (by omega) hf
  have hAD (j : ℕ) (hj : j ≤ n) : A j ⊆ D := by
    obtain ⟨x, hxA, hxD⟩ := hcontact j hj
    have hx : x ∈ connectedComponentIn ({a} : Set X)ᶜ d := hDcomp ▸ hxD
    have heq : connectedComponentIn ({a} : Set X)ᶜ x = D :=
      (connectedComponentIn_eq hx).symm.trans hDcomp.symm
    rw [← heq]
    apply (hAconn j hj).subset_connectedComponentIn hxA
    intro z hz
    change z ∉ ({a} : Set X)
    intro hza
    exact hAavoid j hj ((mem_singleton_iff.mp hza) ▸ hz)
  let B := connectedComponentIn (L 0) (q 0)
  have hBsub : B ⊆ L 0 := connectedComponentIn_subset _ _
  have hBpre : IsPreconnected B := isPreconnected_connectedComponentIn
  have hQ0B : Q 0 ⊆ B :=
    hQ0.subset_connectedComponentIn (hq 0 (Nat.zero_le n)) (hQsub 0 (Nat.zero_le n))
  have hA0L : A 0 ⊆ L 0 := by
    rw [hL0]
    exact fun z hz => ⟨hAT hz, hAD 0 (Nat.zero_le n) hz⟩
  have hA0B : A 0 ⊆ B := by
    rcases hroot with hc | hc
    · exact hA0L.trans (hc.subset_connectedComponentIn
        (hQsub 0 (Nat.zero_le n) (hq 0 (Nat.zero_le n))) Subset.rfl)
    · obtain ⟨x, hxA, hxQ⟩ := hc
      have hxB : x ∈ B := hQ0B hxQ
      have he : connectedComponentIn (L 0) x = B :=
        (connectedComponentIn_eq hxB).symm
      rw [← he]
      exact (hAconn 0 (Nat.zero_le n)).subset_connectedComponentIn hxA hA0L
  have hqL (j : ℕ) (hj : j ≤ n) : q j ∈ L j := hQsub j hj (hq j hj)
  have hFq (j : ℕ) (hj : j < n) : F (q (j+1)) ∈ Q j := by
    rw [← hQparent j hj]
    exact ⟨_, hq (j+1) (by omega), rfl⟩
  have hpreL (j : ℕ) (hj : j < n) : IsPreconnected (L (j+1)) := by
    rw [hLparent j hj]
    exact isPreconnected_connectedComponentIn
  have hfirst (hn : 0 < n) : D ∩ F ⁻¹' B = L 1 := by
    have hqb : q 1 ∈ D ∩ F ⁻¹' B :=
      ⟨hLD 1 (by omega) (hqL 1 (by omega)), hQ0B (hFq 0 hn)⟩
    have hcomp := limb_inverse_component F D B a d (q 1) hfix hDcomp
      hopen hD hcover hinj (hBsub.trans (hLD 0 (Nat.zero_le n))) hBpre hqb
    rw [hcomp, hLparent 0 hn]
    have hsubpre : F ⁻¹' B ⊆ F ⁻¹' L 0 := preimage_mono hBsub
    apply Subset.antisymm (connectedComponentIn_mono (q 1) hsubpre)
    have hLpre : IsPreconnected (L 1) := hpreL 0 hn
    have himage : IsPreconnected (F '' L 1) := hLpre.image F hF.continuousOn
    have himageSub : F '' L 1 ⊆ L 0 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hLparent 0 hn] at hz
      exact connectedComponentIn_subset (F ⁻¹' L 0) (q 1) hz
    have hmem : F (q 1) ∈ F '' L 1 := ⟨_, hqL 1 (by omega), rfl⟩
    have he : connectedComponentIn (L 0) (F (q 1)) = B :=
      (connectedComponentIn_eq (hQ0B (hFq 0 hn))).symm
    have hsub : F '' L 1 ⊆ B := by
      rw [← he]
      exact himage.subset_connectedComponentIn hmem himageSub
    have hh : L 1 ⊆ connectedComponentIn (F ⁻¹' B) (q 1) :=
      hLpre.subset_connectedComponentIn (hqL 1 (by omega))
        (fun z hz => hsub ⟨z, hz, rfl⟩)
    simpa only [hLparent 0 hn] using hh
  have hstep (j : ℕ) (hj : j < n) (hjpos : 0 < j) :
      D ∩ F ⁻¹' L j = L (j+1) := by
    have hp : IsPreconnected (L j) := by
      cases j with
      | zero => omega
      | succ k => exact hpreL k (by omega)
    have hm : q (j+1) ∈ D ∩ F ⁻¹' L j :=
      ⟨hLD (j+1) (by omega) (hqL (j+1) (by omega)),
        hQsub j (by omega) (hFq j hj)⟩
    rw [limb_inverse_component F D (L j) a d (q (j+1)) hfix hDcomp
      hopen hD hcover hinj (hLD j (by omega)) hp hm, hLparent j hj]
  have hAL : ∀ j ≤ n, A j ⊆ L j := by
    intro j
    induction j with
    | zero => exact fun _ => hA0L
    | succ j ih =>
      intro hj z hz
      have hparent : F z ∈ A j := by
        rw [← hAparent j (by omega)]
        exact ⟨z, hz, rfl⟩
      by_cases hj0 : j = 0
      · subst j
        rw [← hfirst (by omega)]
        exact ⟨hAD 1 hj hz, hA0B hparent⟩
      · rw [← hstep j (by omega) (by omega)]
        exact ⟨hAD (j+1) hj hz, ih (by omega) hparent⟩
  intro j hjpos hjn
  refine ⟨hAL j hjn, ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
    intro x hx
    have hxm : x ∈ L (j+1) := hAL (j+1) hjn hx
    have hcomp : L (j+1) = connectedComponentIn (F ⁻¹' L j) x := by
      rw [hLparent j (by omega)] at hxm ⊢
      exact connectedComponentIn_eq hxm
    cases j with
    | zero => simpa using hcomp
    | succ k =>
      have hfx : F x ∈ A (k+1) := by
        rw [← hAparent (k+1) (by omega)]
        exact ⟨x, hx, rfl⟩
      have he := ih (by omega) (by omega) (F x) hfx
      have ht : (F^[k+1]) (F x) ∈ L 0 := by
        have h := hAL (k+1) (by omega) hfx
        rw [he] at h
        exact connectedComponentIn_subset ((F^[k+1]) ⁻¹' L 0) (F x) h
      rw [hcomp, he, LoopsSaturatedTelescope.component_pullback_comp F
        (F^[k+1]) (L 0) x hF ht]
      rw [← Function.iterate_succ]

end Physical

/-- Concrete, independently observable subcase of an endpoint record.
No selected component, source landing point, or collar is in this test.
The complement includes gate contacts and physically unresolved labels. -/
def PhysicalRootCase {X : Type*} [TopologicalSpace X]
    (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D Q0 L0 : Set X) (a : X) (n : ℕ) : Prop :=
  i a ∉ endpointFootprint (M n) S ∧
  (∀ k ≤ n, (endpointFootprint (M k) S ∩ i '' D).Nonempty) ∧
  (IsPreconnected L0 ∨ (endpointFootprint (M n) S ∩ i '' Q0).Nonempty)

/-- The demanded actual subset and its ordered component entries,
read from the same restriction rather than from a selected anchor. -/
def ProperParentSelection {X : Type*} [TopologicalSpace X]
    (F : X → X) (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (L : ℕ → Set X) (n : ℕ) : Prop :=
  (∀ j, 0 < j → j ≤ n →
    endpointFootprint (M (n-j)) S ⊆ i '' L j ∧
    ∀ x : X, i x ∈ endpointFootprint (M (n-j)) S →
      L j = connectedComponentIn ((F^[j]) ⁻¹' L 0) x) ∧
  ∃ x : X, ∀ j ≤ n,
    i ((F^[n-j]) x) ∈ endpointFootprint (M (n-j)) S

/-- The ambient proper restriction case. K is the pulled filled set,
e is the proved filled-graph homeomorphism, and M k are the actual
intermediate covering/immersion projections. Their agreement is
required only on K, never on the supplied path. -/
theorem physical_root_case_selection
    {X : Type*} [TopologicalSpace X]
    (F : X → X) (D T : Set X) (Q L : ℕ → Set X) (q : ℕ → X)
    (a d : X) (n : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hDcomp : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hopen : IsOpenMap F) (hD : IsOpen D)
    (hcover : D ⊆ F '' D) (hinj : InjOn F (D ∩ F ⁻¹' D))
    (hL0 : L 0 = T ∩ D) (hLD : ∀ j ≤ n, L j ⊆ D)
    (hQ0 : IsPreconnected (Q 0))
    (hQsub : ∀ j ≤ n, Q j ⊆ L j)
    (hq : ∀ j ≤ n, q j ∈ Q j)
    (hQparent : ∀ j < n, F '' Q (j+1) = Q j)
    (hLparent : ∀ j < n, L (j+1) =
      connectedComponentIn (F ⁻¹' L j) (q (j+1)))
    (i : X → Z) (hi : Injective i) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ n, Continuous (M k))
    (hproper : IsProperMap (M n))
    (hK : (M n) ⁻¹' range i = K)
    (hgraph : ∀ (z : K) k, k ≤ n → M k z = i ((F^[k]) (e z)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M n '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M n) S ⊆ i '' T)
    (hcase : PhysicalRootCase i M S D (Q 0) (L 0) a n) :
    ProperParentSelection F i M S L n := by
  obtain ⟨hneE, hconnE, hcov⟩ :=
    proper_tail_covariance (M n) S (hM n le_rfl) hproper hcompact hnest hne hconn
  let E : Set Y := ⋂ m, closure (S m)
  have hEK : E ⊆ K := by
    intro z hz
    have hm : M n z ∈ endpointFootprint (M n) S := by
      rw [← hcov (M n) (hM n le_rfl)]
      exact ⟨z, hz, rfl⟩
    rw [← hK]
    obtain ⟨x, _, hx⟩ := hinner hm
    exact ⟨x, hx⟩
  letI : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.mp hconnE
  let p : E → X := fun z => e ⟨z.1, hEK z.2⟩
  have hp : Continuous p :=
    e.continuous.comp (continuous_subtype_val.subtype_mk (fun z => hEK z.2))
  let A : ℕ → Set X := fun j => range (fun z : E => (F^[n-j]) (p z))
  have hAconn (j : ℕ) (_ : j ≤ n) : IsPreconnected (A j) :=
    isPreconnected_range ((hF.iterate (n-j)).comp hp)
  have hAparent (j : ℕ) (hj : j < n) : F '' A (j+1) = A j := by
    have har : n-j = n-(j+1)+1 := by omega
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      change (F^[n-j]) (p z) = F ((F^[n-(j+1)]) (p z))
      rw [har, Function.iterate_succ_apply']
    · rintro _ ⟨z, rfl⟩
      refine ⟨(F^[n-(j+1)]) (p z), ⟨z, rfl⟩, ?_⟩
      change F ((F^[n-(j+1)]) (p z)) = (F^[n-j]) (p z)
      rw [har, Function.iterate_succ_apply']
  have hAphysical (j : ℕ) (hj : j ≤ n) :
      i '' A j = endpointFootprint (M (n-j)) S := by
    rw [← hcov (M (n-j)) (hM _ (by omega))]
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨z.1, z.2, hgraph ⟨z.1, hEK z.2⟩ _ (by omega)⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(F^[n-j]) (p ⟨z, hz⟩), ⟨⟨z, hz⟩, rfl⟩,
        (hgraph ⟨z, hEK hz⟩ _ (by omega)).symm⟩
  have hAphysical0 : i '' A 0 = endpointFootprint (M n) S := by
    simpa only [Nat.sub_zero] using hAphysical 0 (Nat.zero_le n)
  have hAt : A 0 ⊆ T := by
    intro x hx
    have hh : i x ∈ endpointFootprint (M n) S := by
      rw [← hAphysical0]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hinner hh
    exact (hi he) ▸ hy
  obtain ⟨ha, hc, hr⟩ := hcase
  have hAavoid : a ∉ A 0 := by
    intro hx
    apply ha
    rw [← hAphysical0]
    exact ⟨a, hx, rfl⟩
  have hAcontact (j : ℕ) (hj : j ≤ n) : (A j ∩ D).Nonempty := by
    obtain ⟨y, hy, hyD⟩ := hc (n-j) (by omega)
    rw [← hAphysical j hj] at hy
    obtain ⟨x, hx, he⟩ := hy
    obtain ⟨w, hw, he'⟩ := hyD
    exact ⟨x, hx, (hi (he.trans he'.symm)).symm ▸ hw⟩
  have hAroot : IsPreconnected (L 0) ∨ (A 0 ∩ Q 0).Nonempty := by
    rcases hr with hr | hr
    · exact Or.inl hr
    · right
      obtain ⟨y, hy, hyQ⟩ := hr
      rw [← hAphysical0] at hy
      obtain ⟨x, hx, he⟩ := hy
      obtain ⟨w, hw, he'⟩ := hyQ
      exact ⟨x, hx, (hi (he.trans he'.symm)).symm ▸ hw⟩
  have hsel := central_parent_induction F D T Q L A q a d n
    hF hfix hDcomp hopen hD hcover hinj hL0 hLD hQ0 hQsub hq
    hQparent hLparent hAconn hAparent hAt hAavoid hAcontact hAroot
  refine ⟨?_, ?_⟩
  · intro j hj hjn
    obtain ⟨hs, ha⟩ := hsel j hj hjn
    rw [← hAphysical j hjn]
    refine ⟨image_mono hs, ?_⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := hx
    exact ha x ((hi he) ▸ hy)
  · obtain ⟨z, hz⟩ := hneE
    refine ⟨p ⟨z, hz⟩, ?_⟩
    intro j hj
    rw [← hAphysical j hj]
    exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩

/-- Every raw physical Q-parent mark whose entire nonempty footprint
is supported by its declared small Julia set passes the case test.
The proof does not use the selected carrier components. -/
theorem direct_Q_parent_case {X : Type*} [TopologicalSpace X]
    (i : X → Z) (hi : Injective i) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D L0 : Set X) (Q : ℕ → Set X) (a : X) (n : ℕ)
    (havoid : a ∉ D) (hQ : ∀ j ≤ n, Q j ⊆ D)
    (hne : ∀ k ≤ n, (endpointFootprint (M k) S).Nonempty)
    (hmark : ∀ k ≤ n, endpointFootprint (M k) S ⊆ i '' Q (n-k)) :
    PhysicalRootCase i M S D (Q 0) L0 a n := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · intro h
    obtain ⟨x, hx, he⟩ := hmark n le_rfl h
    exact havoid ((hi he) ▸ hQ (n-n) (by omega) hx)
  · intro k hk
    obtain ⟨y, hy⟩ := hne k hk
    exact ⟨y, hy, image_mono (hQ (n-k) (by omega)) (hmark k hk hy)⟩
  · obtain ⟨y, hy⟩ := hne n le_rfl
    refine ⟨y, hy, ?_⟩
    simpa only [Nat.sub_self] using hmark n le_rfl hy

/-- The ordered actual-component address is read from one limiting
point of the same occurrence. All choices of that point give the
same entries by ProperParentSelection, so no word is preassigned. -/
theorem actual_parent_word {X : Type*} [TopologicalSpace X]
    (F : X → X) (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (L : ℕ → Set X) (n : ℕ)
    (hsel : ProperParentSelection F i M S L n) :
    ∃ x : X, (∀ j ≤ n,
      i ((F^[n-j]) x) ∈ endpointFootprint (M (n-j)) S) ∧
      (fun k : Fin n => connectedComponentIn ((F^[k.val+1]) ⁻¹' L 0)
        ((F^[n-(k.val+1)]) x)) = (fun k : Fin n => L (k.val+1)) := by
  obtain ⟨hentries, x, hx⟩ := hsel
  refine ⟨x, hx, ?_⟩
  funext k
  have hk : k.val+1 ≤ n := Nat.succ_le_of_lt k.isLt
  exact ((hentries _ (by omega) hk).2 _ (hx _ hk)).symm

/-- Explicit partition of the original compatibility test, not an
equivalent single residual: one side is the proved physical-root class,
and the complementary class contains precisely the excluded endpoints. -/
def ComplementaryParentSelection {X : Type*} [TopologicalSpace X]
    (F : X → X) (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D Q0 : Set X) (L : ℕ → Set X) (a : X) (n : ℕ) : Prop :=
  ¬ PhysicalRootCase i M S D Q0 (L 0) a n →
    ProperParentSelection F i M S L n

theorem parent_selection_partition {X : Type*} [TopologicalSpace X]
    (F : X → X) (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D Q0 : Set X) (L : ℕ → Set X) (a : X) (n : ℕ)
    (hproved : PhysicalRootCase i M S D Q0 (L 0) a n →
      ProperParentSelection F i M S L n)
    (hremaining : ComplementaryParentSelection F i M S D Q0 L a n) :
    ProperParentSelection F i M S L n := by
  classical
  by_cases h : PhysicalRootCase i M S D Q0 (L 0) a n
  · exact hproved h
  · exact hremaining h

/-- The only remaining case hypothesis in the native proper restriction
setting is the complementary class. The positive case is discharged
by the proved theorem above. -/
theorem native_selection_from_complement
    {X : Type*} [TopologicalSpace X]
    (F : X → X) (D T : Set X) (Q L : ℕ → Set X) (q : ℕ → X)
    (a d : X) (n : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hDcomp : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hopen : IsOpenMap F) (hD : IsOpen D)
    (hcover : D ⊆ F '' D) (hinj : InjOn F (D ∩ F ⁻¹' D))
    (hL0 : L 0 = T ∩ D) (hLD : ∀ j ≤ n, L j ⊆ D)
    (hQ0 : IsPreconnected (Q 0))
    (hQsub : ∀ j ≤ n, Q j ⊆ L j)
    (hq : ∀ j ≤ n, q j ∈ Q j)
    (hQparent : ∀ j < n, F '' Q (j+1) = Q j)
    (hLparent : ∀ j < n, L (j+1) =
      connectedComponentIn (F ⁻¹' L j) (q (j+1)))
    (i : X → Z) (hi : Injective i) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ n, Continuous (M k))
    (hproper : IsProperMap (M n))
    (hK : (M n) ⁻¹' range i = K)
    (hgraph : ∀ (z : K) k, k ≤ n → M k z = i ((F^[k]) (e z)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M n '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M n) S ⊆ i '' T)
    (hremaining : ComplementaryParentSelection F i M S D (Q 0) L a n) :
    ProperParentSelection F i M S L n := by
  apply parent_selection_partition F i M S D (Q 0) L a n _ hremaining
  exact physical_root_case_selection F D T Q L q a d n
    hF hfix hDcomp hopen hD hcover hinj hL0 hLD hQ0 hQsub hq
    hQparent hLparent i hi K e M hM hproper hK hgraph S hcompact
    hnest hne hconn hinner

end LoopsStationaryProperParentSelection
