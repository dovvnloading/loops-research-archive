import VirtualNativeMarkedAuthorization

/-!
# Native continuation certificates for the declared direct-decoration words

The two source inverse charts are restrictions of the actual q-th
quadratic iterate on the separator. All cylinders are literal images
of the same given base under those charts, not newly chosen components.
-/

namespace LoopsNativeMarkedAnchorContinuation

open Set Function
open LoopsQuadraticCylinderRamification
open LoopsVirtualReachedCylinderAssembly
open LoopsNativeVirtualAuthorization

variable {Alphabet : Type*}

def wordSection (φ : Alphabet → ℂ → ℂ) : List Alphabet → ℂ → ℂ
  | [] => id
  | a :: w => φ a ∘ wordSection φ w

def cylinder (φ : Alphabet → ℂ → ℂ) (P : Set ℂ) (w : List Alphabet) : Set ℂ :=
  wordSection φ w '' P

theorem wordSection_mapsTo (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P) (w : List Alphabet) :
    MapsTo (wordSection φ w) P P := by
  induction w with
  | nil => exact fun _ hz => hz
  | cons a w ih => exact fun _ hz => hφ a (ih hz)

theorem wordSection_append (φ : Alphabet → ℂ → ℂ) (u v : List Alphabet) (z : ℂ) :
    wordSection φ (u ++ v) z = wordSection φ u (wordSection φ v z) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change φ a (wordSection φ (u ++ v) z) =
      φ a (wordSection φ u (wordSection φ v z))
    rw [ih]

theorem cylinder_prefix_subset (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P) (u v : List Alphabet) :
    cylinder φ P (u ++ v) ⊆ cylinder φ P u := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨wordSection φ v z, wordSection_mapsTo φ P hφ v hz,
    (wordSection_append φ u v z).symm⟩

theorem wordSection_leftInverse (c : ℂ) (q : ℕ)
    (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (w : List Alphabet) (z : ℂ) (hz : z ∈ P) :
    (((quad c)^[q])^[w.length]) (wordSection φ w z) = z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (((quad c)^[q])^[w.length+1]) (φ a (wordSection φ w z)) = z
    rw [Function.iterate_succ_apply,
      hleft a (wordSection φ w z) (wordSection_mapsTo φ P hφ w hz)]
    exact ih

/-- Actual polynomial shift of the physical word, at the whole-block
clock, including the case when the deleted prefix reaches the root. -/
theorem actual_prefix_shift (c : ℂ) (q : ℕ)
    (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (p t : List Alphabet) (z : ℂ) (hz : z ∈ P) :
    (quad c)^[q*p.length] (wordSection φ (p ++ t) z) = wordSection φ t z := by
  rw [Function.iterate_mul, wordSection_append]
  exact wordSection_leftInverse c q φ P hφ hleft p (wordSection φ t z)
    (wordSection_mapsTo φ P hφ t hz)

/-- Actual geometric cancellation of a common prefix. Distinct first
symbols are disjoint planar pieces; equal symbols cancel using the
actual polynomial left inverse. No symbolic membership test is assumed. -/
theorem actual_prefix_membership (c : ℂ) (q : ℕ)
    (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (hdisj : ∀ a b, a ≠ b → Disjoint (φ a '' P) (φ b '' P))
    (a : ℂ) (ha : a ∈ P) (t v : List Alphabet) (hlen : t.length ≤ v.length) :
    wordSection φ t a ∈ cylinder φ P v ↔
      ∃ u : List Alphabet, v = t ++ u ∧ a ∈ cylinder φ P u := by
  constructor
  · induction t generalizing v with
    | nil =>
      intro h
      exact ⟨v, rfl, h⟩
    | cons d t ih =>
      cases v with
      | nil => simp at hlen
      | cons e v =>
        intro h
        obtain ⟨z, hz, heq⟩ := h
        have heq' : φ e (wordSection φ v z) = φ d (wordSection φ t a) := heq
        have htP := wordSection_mapsTo φ P hφ t ha
        have hvP := wordSection_mapsTo φ P hφ v hz
        have hde : d = e := by
          by_contra hn
          have h₁ : φ d (wordSection φ t a) ∈ φ d '' P := ⟨_, htP, rfl⟩
          have h₂ : φ d (wordSection φ t a) ∈ φ e '' P := ⟨_, hvP, heq'⟩
          exact Set.disjoint_left.mp (hdisj d e hn) h₁ h₂
        subst e
        have hcancel : wordSection φ v z = wordSection φ t a := by
          have hh := congrArg ((quad c)^[q]) heq'
          rw [hleft d _ hvP, hleft d _ htP] at hh
          exact hh
        have hmem : wordSection φ t a ∈ cylinder φ P v := ⟨z, hz, hcancel⟩
        have hl : t.length ≤ v.length := by simpa using hlen
        obtain ⟨u, hu, hau⟩ := ih v hl hmem
        exact ⟨u, by simp only [List.cons_append, hu], hau⟩
  · rintro ⟨u, rfl, ⟨z, hz, hza⟩⟩
    exact ⟨z, hz, (wordSection_append φ t u z).trans (congrArg (wordSection φ t) hza)⟩

/-- The exact missing equal-depth ownership test for a native block
stage: the appended continuation is determined at the root, not on
each of the exponentially many source cylinders. -/
theorem actual_equal_depth_ownership (c : ℂ) (q : ℕ)
    (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (hdisj : ∀ a b, a ≠ b → Disjoint (φ a '' P) (φ b '' P))
    (a : ℂ) (ha : a ∈ P) (p t v : List Alphabet)
    (hv : v.length = (p ++ t).length) :
    (quad c)^[q*p.length] (wordSection φ (p ++ t) a) ∈ cylinder φ P v ↔
      ∃ u : List Alphabet, u.length = p.length ∧ v = t ++ u ∧
        a ∈ cylinder φ P u := by
  rw [actual_prefix_shift c q φ P hφ hleft p t a ha]
  have hl : t.length ≤ v.length := by simp only [hv, List.length_append]; omega
  rw [actual_prefix_membership c q φ P hφ hleft hdisj a ha t v hl]
  constructor
  · rintro ⟨u, hu, hm⟩
    have hlen : (t ++ u).length = (p ++ t).length := hu ▸ hv
    simp only [List.length_append] at hlen
    exact ⟨u, by omega, hu, hm⟩
  · rintro ⟨u, _, hu, hm⟩
    exact ⟨u, hu, hm⟩

theorem cylinder_same_depth_unique (c : ℂ) (q : ℕ)
    (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (hdisj : ∀ a b, a ≠ b → Disjoint (φ a '' P) (φ b '' P))
    (u v : List Alphabet) (hlen : u.length = v.length) (z : ℂ)
    (hu : z ∈ cylinder φ P u) (hv : z ∈ cylinder φ P v) : u = v := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨w, hw, _⟩ := (actual_prefix_membership c q φ P hφ hleft hdisj
    a ha u v hlen.le).mp hv
  have hl : w.length = 0 := by
    rw [hw, List.length_append] at hlen
    omega
  have hnil : w = [] := by
    cases w with
    | nil => rfl
    | cons a w => simp at hl
  simpa [hnil] using hw.symm

/-- A single actual depth-H root continuation authorizes the explicit
same-depth target at every whole-block prefix k through H, simultaneously
for all source words of length at least k. -/
theorem native_continuation_all_block_times (c : ℂ) (q : ℕ)
    (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (hdisj : ∀ a b, a ≠ b → Disjoint (φ a '' P) (φ b '' P))
    (w u : List Alphabet) (k : ℕ) (hkw : k ≤ w.length) (hku : k ≤ u.length)
    (a : ℂ) (ha : a ∈ cylinder φ P u) :
    let v := w.drop k ++ u.take k
    v.length = w.length ∧
    (quad c)^[q*k] (wordSection φ w a) ∈ cylinder φ P v ∧
    (∀ v' : List Alphabet, v'.length = w.length →
      (quad c)^[q*k] (wordSection φ w a) ∈ cylinder φ P v' → v' = v) := by
  have haP : a ∈ P := by
    obtain ⟨z, hz, rfl⟩ := ha
    exact wordSection_mapsTo φ P hφ u hz
  have haut : a ∈ cylinder φ P (u.take k ++ u.drop k) := by
    rw [List.take_append_drop]
    exact ha
  have hroot : a ∈ cylinder φ P (u.take k) :=
    cylinder_prefix_subset φ P hφ (u.take k) (u.drop k) haut
  have hpl : (w.take k).length = k := by simp [List.length_take, Nat.min_eq_left hkw]
  have hul : (u.take k).length = k := by simp [List.length_take, Nat.min_eq_left hku]
  have hvlen : (w.drop k ++ u.take k).length = w.length := by
    rw [List.length_append, List.length_drop, hul]
    omega
  have hshift : (quad c)^[q*k] (wordSection φ w a) = wordSection φ (w.drop k) a := by
    have hh := actual_prefix_shift c q φ P hφ hleft (w.take k) (w.drop k) a haP
    rw [List.take_append_drop, hpl] at hh
    exact hh
  have hmem : (quad c)^[q*k] (wordSection φ w a) ∈
      cylinder φ P (w.drop k ++ u.take k) := by
    rw [hshift]
    apply (actual_prefix_membership c q φ P hφ hleft hdisj a haP _ _ (by simp)).mpr
    exact ⟨u.take k, rfl, hroot⟩
  refine ⟨hvlen, hmem, ?_⟩
  intro v' hv' hm
  exact cylinder_same_depth_unique c q φ P hφ hleft hdisj v'
    (w.drop k ++ u.take k) (hv'.trans hvlen.symm) _ hm hmem

/-- Direct link to the exact Stage anchor predicate of the parent PR.
The independently declared cylinder is required to be the source's
actual word cylinder; no selection from all global inverse components
is made here. -/
theorem native_stage_anchor_from_continuation {c : ℂ} {W X : Type*}
    [TopologicalSpace X] (s : NativeStage c W X)
    (q : ℕ) (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (hdisj : ∀ a b, a ≠ b → Disjoint (φ a '' P) (φ b '' P))
    (encode : Alphabet → ℕ) (w u : List Alphabet)
    (hsource : s.sourceWord = w.map encode)
    (k : ℕ) (hkw : k ≤ w.length) (hku : k ≤ u.length)
    (hroot : s.geom.rootAnchor ∈ cylinder φ P u)
    (hsection : s.geom.sectionMap s.geom.rootAnchor =
      wordSection φ w s.geom.rootAnchor)
    (hclock : s.geom.time = q*k)
    (v : W) (hword : s.targetWord v = (w.drop k ++ u.take k).map encode)
    (hdecl : ∀ z : List Alphabet, s.targetWord v = z.map encode →
      s.geom.openCylinder v = cylinder φ P z)
    (hloc : s.geom.openCylinder v ⊆ s.geom.localization) :
    s.geom.Anchored v ∧ (s.targetWord v).length = s.sourceWord.length := by
  refine ⟨⟨?_, hloc⟩, s.equal_depth v⟩
  rw [hdecl (w.drop k ++ u.take k) hword]
  change (quad c)^[s.geom.time] (s.geom.sectionMap s.geom.rootAnchor) ∈ _
  rw [hclock, hsection]
  exact (native_continuation_all_block_times c q φ P hφ hleft hdisj
    w u k hkw hku s.geom.rootAnchor hroot).2.1

/-- The same actual root continuation on a fixed source word and clock
forces the same declared address before and after a root enlargement,
regardless of the size of the two connected root domains. -/
theorem native_fixed_family_address_stable (c : ℂ) (q : ℕ)
    (φ : Alphabet → ℂ → ℂ) (P : Set ℂ)
    (hφ : ∀ a, MapsTo (φ a) P P)
    (hleft : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z)
    (hdisj : ∀ a b, a ≠ b → Disjoint (φ a '' P) (φ b '' P))
    (w u v₀ v₁ : List Alphabet) (k : ℕ) (hkw : k ≤ w.length) (hku : k ≤ u.length)
    (a : ℂ) (ha : a ∈ cylinder φ P u)
    (h₀ : v₀.length = w.length)
    (h₁ : v₁.length = w.length)
    (hm₀ : (quad c)^[q*k] (wordSection φ w a) ∈ cylinder φ P v₀)
    (hm₁ : (quad c)^[q*k] (wordSection φ w a) ∈ cylinder φ P v₁) : v₀ = v₁ := by
  have h := (native_continuation_all_block_times c q φ P hφ hleft hdisj
    w u k hkw hku a ha).2.2
  exact (h v₀ h₀ hm₀).trans (h v₁ h₁ hm₁).symm

/-! ## Exact smaller residual for an actual fixed-family demanded block -/

variable {c : ℂ} {I : Type*} {Words : I → Type*} {X : Type*}
  [TopologicalSpace X]

/-- A supplied native block whose demanded stages use the same actual
direct-decoration separator and inverse charts at whole-block clocks.
The alphabet may be exactly Fin 2. The labels in NativeStage are
identified with these physical words, not used to define the geometry. -/
structure FixedFamilyCorridor (B : NativeBlock c I Words X) (Alphabet : Type*) where
  q : ℕ
  φ : Alphabet → ℂ → ℂ
  P : Set ℂ
  branch_maps : ∀ a, MapsTo (φ a) P P
  branch_left : ∀ a z, z ∈ P → (quad c)^[q] (φ a z) = z
  branch_disjoint : ∀ a b, a ≠ b → Disjoint (φ a '' P) (φ b '' P)
  encode : Alphabet → ℕ
  anchor : ℂ
  anchor_mem : anchor ∈ P
  horizon : ℕ
  blockTime : I → ℕ
  source : I → List Alphabet
  target : (i : I) → Words i → List Alphabet
  source_label : ∀ i, (B.stage i).sourceWord = (source i).map encode
  target_label : ∀ i v, (B.stage i).targetWord v = (target i v).map encode
  time_eq : ∀ i, (B.stage i).geom.time = q * blockTime i
  stepClock_eq : ∀ i, (B.stage i).stepClock = q
  targetBase_eq : ∀ i, (B.stage i).geom.target = P
  rootAnchor_eq : ∀ i, (B.stage i).geom.rootAnchor = anchor
  section_eq : ∀ i, (B.stage i).geom.sectionMap anchor = wordSection φ (source i) anchor
  declared_eq : ∀ i v, (B.stage i).geom.openCylinder v = cylinder φ P (target i v)
  time_le_depth : ∀ i, blockTime i ≤ (source i).length
  time_le_horizon : ∀ i, blockTime i ≤ horizon
  maxStage : I
  maxStage_time : blockTime maxStage = horizon

namespace FixedFamilyCorridor

variable {B : NativeBlock c I Words X} {A : Type*}

theorem target_depth (C : FixedFamilyCorridor B A) (i : I) (v : Words i) :
    (C.target i v).length = (C.source i).length := by
  have h := (B.stage i).equal_depth v
  rw [C.source_label i, C.target_label i v] at h
  simpa only [List.length_map] using h

theorem anchor_membership_iff (C : FixedFamilyCorridor B A) (i : I) (v : Words i) :
    (B.stage i).geom.anchor ∈ (B.stage i).geom.openCylinder v ↔
      (quad c)^[C.q*C.blockTime i] (wordSection C.φ (C.source i) C.anchor) ∈
        cylinder C.φ C.P (C.target i v) := by
  unfold Stage.anchor
  rw [C.time_eq i, C.rootAnchor_eq i, C.section_eq i, C.declared_eq i v]

/-- A single root-cylinder membership at the largest demanded block
time, plus native word/localization and metadata data for the explicit
continuation words. This replaces every demanded-stage point test. -/
def RootContinuationAuthorization (C : FixedFamilyCorridor B A) : Prop :=
  ∃ u : List A, u.length = C.horizon ∧ C.anchor ∈ cylinder C.φ C.P u ∧
    ∃ word : (i : I) → Words i,
      (∀ i, C.target i (word i) =
          (C.source i).drop (C.blockTime i) ++ u.take (C.blockTime i) ∧
        (B.stage i).geom.openCylinder (word i) ⊆ (B.stage i).geom.localization) ∧
      NativeMetadata B word

/-- The native residual has an exact smaller point certificate on this
source subfamily. A root continuation at the maximum block time is
necessary and sufficient for every actual demanded-stage anchor, with
the very same marked word selector. -/
theorem marked_anchor_iff_root_continuation (C : FixedFamilyCorridor B A) :
    LoopsNativeVirtualAuthorization.NativeMarkedAnchorAuthorization B ↔
      C.RootContinuationAuthorization := by
  constructor
  · rintro ⟨word, ha, hm⟩
    let i := C.maxStage
    let k := C.blockTime i
    let p := (C.source i).take k
    let t := (C.source i).drop k
    have hp : p.length = k := by
      simp [p, k, List.length_take, Nat.min_eq_left (C.time_le_depth i)]
    have hpt : p ++ t = C.source i := List.take_append_drop k (C.source i)
    have hv : (C.target i (word i)).length = (p ++ t).length := by
      rw [hpt]
      exact C.target_depth i (word i)
    have hmem := (C.anchor_membership_iff i (word i)).mp (ha i).1
    have hmem' : (quad c)^[C.q*p.length] (wordSection C.φ (p ++ t) C.anchor) ∈
        cylinder C.φ C.P (C.target i (word i)) := by
      rw [hp, hpt]
      exact hmem
    obtain ⟨u, hu, _, hroot⟩ := (actual_equal_depth_ownership c C.q C.φ C.P
      C.branch_maps C.branch_left C.branch_disjoint C.anchor C.anchor_mem
      p t (C.target i (word i)) hv).mp hmem'
    have huH : u.length = C.horizon := hu.trans (hp.trans C.maxStage_time)
    refine ⟨u, huH, hroot, word, ?_, hm⟩
    intro j
    have hku : C.blockTime j ≤ u.length := by rw [huH]; exact C.time_le_horizon j
    have ht := native_continuation_all_block_times c C.q C.φ C.P
      C.branch_maps C.branch_left C.branch_disjoint (C.source j) u (C.blockTime j)
      (C.time_le_depth j) hku C.anchor hroot
    exact ⟨ht.2.2 (C.target j (word j)) (C.target_depth j (word j))
      ((C.anchor_membership_iff j (word j)).mp (ha j).1), (ha j).2⟩
  · rintro ⟨u, huH, hroot, word, hw, hm⟩
    refine ⟨word, ?_, hm⟩
    intro i
    have hku : C.blockTime i ≤ u.length := by rw [huH]; exact C.time_le_horizon i
    have ht := native_continuation_all_block_times c C.q C.φ C.P
      C.branch_maps C.branch_left C.branch_disjoint (C.source i) u (C.blockTime i)
      (C.time_le_depth i) hku C.anchor hroot
    refine ⟨(C.anchor_membership_iff i (word i)).mpr ?_, (hw i).2⟩
    rw [(hw i).1]
    exact ht.2.1

theorem root_continuation_implies_ledger (C : FixedFamilyCorridor B A)
    (h : C.RootContinuationAuthorization) :
    VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION B :=
  native_marked_anchor_implies_ledger B ((marked_anchor_iff_root_continuation C).mpr h)

end FixedFamilyCorridor
end LoopsNativeMarkedAnchorContinuation

