import StationaryProperParentSelection
import StationaryMonotoneGeometry
import TerminalFiberExclusion

/-!
# Removing the disconnected-root residual of native PUS

The auxiliary quotient is used only to produce compact connected
bridges in the physical punctured limb. It need not be the specified
KKL marking quotient, and the actual carrier is not replaced by a lift.
-/

namespace LoopsStationaryParentResidual

open Set Function
open LoopsStationaryMonotoneGeometry
open LoopsStationaryProperParentSelection

section Root

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [LocallyConnectedSpace V]

/-- The complete punctured limb of the physical filled continuum has
compact connected bridges between any two of its points. Only the
fiber of the omitted fixed point has to be a singleton. -/
theorem punctured_limb_compact_bridge (p : X → V)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a d : X) (hd : d ≠ a)
    (ha : p ⁻¹' ({p a} : Set V) = {a})
    (D : Set X) (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (x y : X) (hx : x ∈ D) (hy : y ∈ D) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ C ⊆ D ∧ x ∈ C ∧ y ∈ C := by
  let W := connectedComponentIn ({p a} : Set V)ᶜ (p d)
  have hDlift : D = p ⁻¹' W :=
    hD.trans (punctured_component_full_lift p hp hsurj hf a d ha hd)
  have hpd : p d ≠ p a := by
    intro he
    have hmem : d ∈ p ⁻¹' ({p a} : Set V) := he
    rw [ha] at hmem
    exact hd hmem
  have hWopen : IsOpen W :=
    isClosed_singleton.isOpen_compl.connectedComponentIn
  have hWconn : IsConnected W :=
    isConnected_connectedComponentIn_iff.mpr hpd
  have hxW : p x ∈ W := by
    rw [hDlift] at hx
    exact hx
  have hyW : p y ∈ W := by
    rw [hDlift] at hy
    exact hy
  have htwo : ({p x, p y} : Set V) ⊆ W := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with h | h
    · exact h ▸ hxW
    · exact h ▸ hyW
  obtain ⟨B, hBc, hBconn, hBW, htwoB⟩ :=
    LoopsTerminalFiberExclusion.compact_connected_envelope W {p x, p y}
      hWopen hWconn (isCompact_singleton.insert _) htwo
  have hxB : p x ∈ B :=
    interior_subset (htwoB (by simp))
  have hyB : p y ∈ B :=
    interior_subset (htwoB (by simp))
  refine ⟨p ⁻¹' B, (hBc.isClosed.preimage hp).isCompact, ?_, ?_, hxB, hyB⟩
  · exact ⟨⟨x, hxB⟩, preconnected_preimage_closed_fibers p hp.isClosedMap hsurj
      hf hBconn.isPreconnected⟩
  · rw [hDlift]
    exact preimage_mono hBW

/-- Actual compact carrier intersection with the punctured physical
limb is preconnected, even if the carrier is not saturated for the
auxiliary quotient. In a full empty-interior planar filled continuum,
the compact intersection hypothesis is the Janiszewski property. -/
theorem native_root_preconnected (p : X → V)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a d : X) (hd : d ≠ a)
    (ha : p ⁻¹' ({p a} : Set V) = {a})
    (D T : Set X) (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hTc : IsClosed T) (hT : IsConnected T)
    (hu : ∀ U V : Set X, IsClosed U → IsClosed V →
      IsConnected U → IsConnected V → IsPreconnected (U ∩ V)) :
    IsPreconnected (T ∩ D) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨C, hCc, hC, hCD, hxC, hyC⟩ :=
    punctured_limb_compact_bridge p hp hsurj hf a d hd ha D hD
      x y hx.2 hy.2
  exact ⟨T ∩ C, fun z hz => ⟨hz.1, hCD hz.2⟩,
    ⟨hx.1, hxC⟩, ⟨hy.1, hyC⟩, hu T C hTc hCc.isClosed hT hC⟩

/-- The disconnected-root disjunct is impossible for the native
carrier geometry, for any terminal footprint at any horizon. -/
theorem disconnected_root_case_empty (p : X → V)
    (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (a d : X) (hd : d ≠ a)
    (ha : p ⁻¹' ({p a} : Set V) = {a})
    (D T : Set X) (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hTc : IsClosed T) (hT : IsConnected T)
    (hu : ∀ U V : Set X, IsClosed U → IsClosed V →
      IsConnected U → IsConnected V → IsPreconnected (U ∩ V))
    (Q J : Set X) :
    ¬ (¬ IsPreconnected (T ∩ D) ∧ ¬ (J ∩ Q).Nonempty) := by
  intro h
  exact h.1 (native_root_preconnected p hp hsurj hf a d hd ha D T hD hTc hT hu)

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

end Root

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- Cutpoint and missed-limb cases, in disjoint priority order. -/
def CutpointCase {X : Type*}
    (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y) (a : X) (n : ℕ) : Prop :=
  i a ∈ endpointFootprint (M n) S

def MissedLimbCase {X : Type*}
    (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D : Set X) (a : X) (n : ℕ) : Prop :=
  ¬ CutpointCase i M S a n ∧
    ∃ k ≤ n, ¬ (endpointFootprint (M k) S ∩ i '' D).Nonempty

/-- An actual common endpoint on the declared deepest small-Julia
parent forces all physical parent contacts. No requirement of full
support in the little Julia set or of singleton landing is used. -/
theorem deepest_mark_forces_all_contacts {X : Type*} [TopologicalSpace X]
    (F : X → X) (D : Set X) (Q : ℕ → Set X) (n : ℕ)
    (hQ : ∀ j ≤ n, Q j ⊆ D)
    (hparent : ∀ j < n, F '' Q (j+1) = Q j)
    (i : X → Z) (hi : Injective i) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ n, Continuous (M k))
    (hproper : IsProperMap (M n)) (hK : (M n) ⁻¹' range i = K)
    (hgraph : ∀ (z : K) k, k ≤ n → M k z = i ((F^[k]) (e z)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M n '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M n) S ⊆ range i)
    (hmark : (endpointFootprint (M 0) S ∩ i '' Q n).Nonempty) :
    ∀ k ≤ n, (endpointFootprint (M k) S ∩ i '' D).Nonempty := by
  obtain ⟨_, _, hcov⟩ :=
    proper_tail_covariance (M n) S (hM n le_rfl) hproper hcompact hnest hne hconn
  let E : Set Y := ⋂ m, closure (S m)
  obtain ⟨w, hw, hwQ⟩ := hmark
  rw [← hcov (M 0) (hM 0 (Nat.zero_le n))] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  obtain ⟨x, hxQ, hxw⟩ := hwQ
  have hzK : z ∈ K := by
    rw [← hK]
    apply hinner
    rw [← hcov (M n) (hM n le_rfl)]
    exact ⟨z, hz, rfl⟩
  have hzx : e ⟨z, hzK⟩ = x := by
    apply hi
    have h := hgraph ⟨z, hzK⟩ 0 (Nat.zero_le n)
    simpa using h.symm.trans (hzw.trans hxw.symm)
  have hiter (k : ℕ) (hk : k ≤ n) : (F^[k]) x ∈ Q (n-k) := by
    induction k with
    | zero => simpa using hxQ
    | succ k ih =>
      have hidx : n-k = n-(k+1)+1 := by omega
      have hm : F ((F^[k]) x) ∈ F '' Q (n-(k+1)+1) := by
        exact ⟨_, hidx ▸ ih (by omega), rfl⟩
      rw [hparent (n-(k+1)) (by omega)] at hm
      simpa only [Function.iterate_succ_apply'] using hm
  intro k hk
  refine ⟨M k z, ?_, ?_⟩
  · rw [← hcov (M k) (hM k hk)]
    exact ⟨z, hz, rfl⟩
  · refine ⟨(F^[k]) x, hQ (n-k) (by omega) (hiter k hk), ?_⟩
    rw [hgraph ⟨z, hzK⟩ k hk, hzx]

/-- Cutpoint and limb-contact failures remain distinct; the former
cannot be repaired by a different word on the same positive clock. -/
theorem selection_excludes_cutpoint {X : Type*} [TopologicalSpace X]
    (F : X → X) (i : X → Z) (hi : Injective i)
    (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (L : ℕ → Set X) (a : X) (n : ℕ) (hn : 0 < n)
    (havoid : a ∉ L 0)
    (hstep : ∀ j < n, MapsTo F (L (j+1)) (L j))
    (hgraphFootprint : endpointFootprint (M n) S ⊆
      i '' ((F^[n]) '' (i ⁻¹' endpointFootprint (M 0) S)))
    (hsel : ProperParentSelection F i M S L n) :
    ¬ CutpointCase i M S a n := by
  have hmaps : ∀ j ≤ n, MapsTo (F^[j]) (L j) (L 0) := by
    intro j
    induction j with
    | zero => intro _ hx; simpa using hx
    | succ j ih =>
      intro hj x hx
      rw [Function.iterate_succ_apply]
      exact ih (by omega) (hstep j (by omega) hx)
  intro ha
  obtain ⟨y, hy, hey⟩ := hgraphFootprint ha
  obtain ⟨x, hx, hxy⟩ := hy
  have hxL : x ∈ L n := by
    have hsub := (hsel.1 n hn le_rfl).1
    rw [Nat.sub_self] at hsub
    obtain ⟨v, hv, he⟩ := hsub hx
    exact (hi he) ▸ hv
  have hyL : y ∈ L 0 := hxy ▸ hmaps n le_rfl hxL
  exact havoid ((hi hey) ▸ hyL)

theorem native_selection_from_two_remaining_cases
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
    (hroot : IsPreconnected (L 0))
    (hcut : CutpointCase i M S a n → ProperParentSelection F i M S L n)
    (hmiss : MissedLimbCase i M S D a n → ProperParentSelection F i M S L n) :
    ProperParentSelection F i M S L n := by
  classical
  apply native_selection_from_complement F D T Q L q a d n
    hF hfix hDcomp hopen hD hcover hinj hL0 hLD hQ0 hQsub hq
    hQparent hLparent i hi K e M hM hproper hK hgraph S hcompact
    hnest hne hconn hinner
  intro hncase
  by_cases hc : CutpointCase i M S a n
  · exact hcut hc
  · by_cases hm : ∃ k ≤ n, ¬ (endpointFootprint (M k) S ∩ i '' D).Nonempty
    · exact hmiss ⟨hc, hm⟩
    · exfalso
      apply hncase
      refine ⟨hc, ?_, Or.inl hroot⟩
      intro k hk
      by_contra h
      exact hm ⟨k, hk, h⟩

/-- The prior finite parent-chain induction includes its endpoint,
not just strict initial prefixes. This theorem states the actual
part of the terminal-depth case now discharged. -/
theorem inclusive_horizon_physical_case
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
    (hroot : IsPreconnected (L 0))
    (havoid : ¬ CutpointCase i M S a n)
    (hcontact : ∀ k ≤ n, (endpointFootprint (M k) S ∩ i '' D).Nonempty) :
    ProperParentSelection F i M S L n := by
  apply physical_root_case_selection F D T Q L q a d n
    hF hfix hDcomp hopen hD hcover hinj hL0 hLD hQ0 hQsub hq
    hQparent hLparent i hi K e M hM hproper hK hgraph S hcompact
    hnest hne hconn hinner
  exact ⟨havoid, hcontact, Or.inl hroot⟩


/-- Missing contact is tested first, without excluding a cutpoint. -/
def AnyMissedLimbCase {X : Type*}
    (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D : Set X) (n : ℕ) : Prop :=
  ∃ k ≤ n, ¬ (endpointFootprint (M k) S ∩ i '' D).Nonempty

/-- For the singleton cutpoint impression (verified by the native
prime-end argument in NOTE.md), cutpoint contact forces a root miss. -/
theorem terminal_cutpoint_forces_root_miss {X : Type*}
    (i : X → Z) (hi : Injective i)
    (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D : Set X) (a : X) (n : ℕ) (ha : a ∉ D)
    (hsingle : CutpointCase i M S a n →
      endpointFootprint (M n) S = {i a})
    (hcut : CutpointCase i M S a n) :
    ¬ (endpointFootprint (M n) S ∩ i '' D).Nonempty := by
  rw [hsingle hcut]
  rintro ⟨z, hz, hzD⟩
  obtain ⟨v, hv, he⟩ := hzD
  have hza : z = i a := hz
  exact ha ((hi (he.trans hza)) ▸ hv)

theorem cutpoint_without_miss_empty {X : Type*}
    (i : X → Z) (hi : Injective i)
    (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (D : Set X) (a : X) (n : ℕ) (ha : a ∉ D)
    (hsingle : CutpointCase i M S a n →
      endpointFootprint (M n) S = {i a}) :
    ¬ (CutpointCase i M S a n ∧ ¬ AnyMissedLimbCase i M S D n) := by
  rintro ⟨hcut, hno⟩
  exact hno ⟨n, le_rfl,
    terminal_cutpoint_forces_root_miss i hi M S D a n ha hsingle hcut⟩

theorem native_selection_from_missed_limb
    {X V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [LocallyConnectedSpace V]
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
    (p : X → V) (hp : Continuous p) (hsurj : Surjective p)
    (hf : ∀ y : V, IsPreconnected (p ⁻¹' {y}))
    (hd : d ≠ a) (ha : p ⁻¹' ({p a} : Set V) = {a})
    (hTc : IsClosed T) (hT : IsConnected T)
    (hu : ∀ U V : Set X, IsClosed U → IsClosed V →
      IsConnected U → IsConnected V → IsPreconnected (U ∩ V))
    (hsingle : CutpointCase i M S a n →
      endpointFootprint (M n) S = {i a})
    (hmiss : AnyMissedLimbCase i M S D n → ProperParentSelection F i M S L n) :
    ProperParentSelection F i M S L n := by
  have haD : a ∉ D := by
    intro h
    have h' : a ∈ connectedComponentIn ({a} : Set X)ᶜ d := hDcomp ▸ h
    exact (connectedComponentIn_subset _ _ h') (mem_singleton _)
  have hroot : IsPreconnected (L 0) := by
    rw [hL0]
    exact native_root_preconnected p hp hsurj hf a d hd ha D T hDcomp hTc hT hu
  apply native_selection_from_two_remaining_cases F D T Q L q a d n
    hF hfix hDcomp hopen hD hcover hinj hL0 hLD hQ0 hQsub hq
    hQparent hLparent i hi K e M hM hproper hK hgraph S hcompact
    hnest hne hconn hinner hroot
  · intro hc
    exact hmiss ⟨n, le_rfl, terminal_cutpoint_forces_root_miss i hi M S D a n
      haD hsingle hc⟩
  · intro hm
    exact hmiss hm.2

end LoopsStationaryParentResidual
