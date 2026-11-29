import Mathlib

/-!
The static part of KKL Proposition 6.9 on the marked inner ideal circle.
The coordinate of a point is the index of its actual open marking atom,
or of the atom immediately following it if it is a marked endpoint.
The type X is the actual ideal boundary, not the geometric carrier.
In particular the full boundary and a punctured boundary are different.
-/

namespace LoopsFormal.KKLBoundedVisits

open Set

structure NativeMarking (X : Type*) (M : ℕ) where
  label : X → Fin M
  endpoint : X → Bool
  atom_exists : ∀ s, ∃ x, label x = s ∧ endpoint x = false
  endpoint_exists : ∀ s, ∃ x, label x = s ∧ endpoint x = true

variable {X : Type*} {M : ℕ}

/-- Actual subset of the marked circle: include the open atoms of the
cyclic run and its interior endpoints, but omit the initial endpoint. -/
def NativeMarking.run (c : NativeMarking X M) (s : Fin M) (k : ℕ) : Set X :=
  {x | ((s.val ≤ (c.label x).val ∧ (c.label x).val < s.val + k) ∨
        (c.label x).val + M < s.val + k) ∧
       (c.endpoint x = false ∨ c.label x ≠ s)}

/-- A.1's connected open multi-interval, in cyclic coordinates. The whole
circle is also allowed at length M, and is not a punctured circle. -/
def NativeMarking.LengthK (c : NativeMarking X M) (k : ℕ) (I : Set X) : Prop :=
  (∃ s : Fin M, I = c.run s k) ∨ (k = M ∧ I = Set.univ)

/-- The actual open marking atom, excluding its marked endpoints. -/
def NativeMarking.atom (c : NativeMarking X M) (i : Fin M) : Set X :=
  {x | c.label x = i ∧ c.endpoint x = false}

/-- KKL A.1's length: count the actual open marking atoms contained in I. -/
noncomputable def NativeMarking.sourceLength (c : NativeMarking X M) (I : Set X) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => c.atom i ⊆ I)).card

theorem atom_subset_run_iff (c : NativeMarking X M) (s i : Fin M) (k : ℕ) :
    c.atom i ⊆ c.run s k ↔
      (s.val ≤ i.val ∧ i.val < s.val+k) ∨ i.val+M < s.val+k := by
  constructor
  · intro h
    obtain ⟨x,hx,ha⟩ := c.atom_exists i
    have hx' : x ∈ c.run s k := h (show x ∈ c.atom i from ⟨hx,ha⟩)
    have hs := hx'.1
    simpa only [hx] using hs
  · intro h x hx
    have hl : c.label x = i := hx.1
    have he : c.endpoint x = false := hx.2
    exact ⟨by simpa only [hl] using h, Or.inl he⟩

/-- Exactly k distinct actual marking atoms occur in a proper cyclic
run of length k, including a run whose two extremities coincide. -/
theorem run_source_length (c : NativeMarking X M) (s : Fin M)
    {k : ℕ} (hkM : k ≤ M) :
    c.sourceLength (c.run s k) = k := by
  classical
  have hsM := s.isLt
  let f (j : Fin k) : Fin M :=
    ⟨if s.val+j.val < M then s.val+j.val else s.val+j.val-M, by
      have hj := j.isLt
      split <;> omega⟩
  have hf : Function.Injective f := by
    intro j l he
    have hj := j.isLt
    have hl := l.isLt
    have h := congrArg Fin.val he
    change (if s.val+j.val < M then s.val+j.val else s.val+j.val-M) =
      (if s.val+l.val < M then s.val+l.val else s.val+l.val-M) at h
    apply Fin.ext
    by_cases h₁ : s.val+j.val < M <;> by_cases h₂ : s.val+l.val < M <;>
      simp only [h₁,h₂,if_true,if_false] at h <;> omega
  have himage : (Finset.univ : Finset (Fin k)).image f =
      Finset.univ.filter (fun i => c.atom i ⊆ c.run s k) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      atom_subset_run_iff]
    constructor
    · rintro ⟨j,rfl⟩
      have hj := j.isLt
      change (s.val ≤ (if s.val+j.val < M then s.val+j.val else s.val+j.val-M) ∧
        (if s.val+j.val < M then s.val+j.val else s.val+j.val-M) < s.val+k) ∨
        (if s.val+j.val < M then s.val+j.val else s.val+j.val-M)+M < s.val+k
      by_cases h : s.val+j.val < M <;> simp only [h,if_true,if_false] <;> omega
    · intro hi
      have hiM := i.isLt
      rcases hi with ⟨h₁,h₂⟩ | h
      · let j : Fin k := ⟨i.val-s.val, by omega⟩
        refine ⟨j, Fin.ext ?_⟩
        change (if s.val+(i.val-s.val) < M then s.val+(i.val-s.val)
          else s.val+(i.val-s.val)-M) = i.val
        split <;> omega
      · let j : Fin k := ⟨i.val+M-s.val, by omega⟩
        refine ⟨j, Fin.ext ?_⟩
        change (if s.val+(i.val+M-s.val) < M then s.val+(i.val+M-s.val)
          else s.val+(i.val+M-s.val)-M) = i.val
        split <;> omega
  unfold NativeMarking.sourceLength
  rw [← himage, Finset.card_image_of_injective _ hf]
  simp

theorem lengthK_has_source_length (c : NativeMarking X M) {k : ℕ}
    (hkM : k ≤ M) {I : Set X} (hi : c.LengthK k I) :
    c.sourceLength I = k := by
  classical
  rcases hi with ⟨s,rfl⟩ | ⟨h,rfl⟩
  · exact run_source_length c s hkM
  · simp [NativeMarking.sourceLength, h]

/-- Lemma 4.8's elementary graph-count step on the actual limb hull.
v1 counts the distinguished vertices including alpha, v2 the other
branch vertices, e the edges. The degree sum bounds v1+3*v2 by 2*e.
The actual side census is (4.10). -/
theorem limb_bound_from_tree_counts (b v1 v2 e r : ℕ)
    (hv : v1 ≤ b+1) (htree : e+1 = v1+v2)
    (hdeg : v1+3*v2 ≤ 2*e) (hside : r ≤ 2*(e+v1-1)) :
    r ≤ 6*b := by
  omega

def goodStarts (M r k : ℕ) : Finset (Fin M) :=
  Finset.univ.filter (fun s => s.val < r ∨ M < s.val + k)

/-- Intersection of the actual subsets, not intersection of formal words. -/
theorem meets_iff_start (c : NativeMarking X M) (hM : 0 < M)
    {r k : ℕ} (hr : 0 < r) (hrM : r ≤ M) (hk : 0 < k) (s : Fin M) :
    (c.run s k ∩ c.run ⟨0,hM⟩ r).Nonempty ↔ s.val < r ∨ M < s.val + k := by
  constructor
  · rintro ⟨x, hx, hy⟩
    change ((s.val ≤ (c.label x).val ∧ (c.label x).val < s.val + k) ∨
      (c.label x).val + M < s.val + k) ∧ _ at hx
    change ((0 ≤ (c.label x).val ∧ (c.label x).val < 0 + r) ∨
      (c.label x).val + M < 0 + r) ∧ _ at hy
    rcases hx.1 with h | h <;> rcases hy.1 with h' | h' <;> omega
  · rintro (h | h)
    · obtain ⟨x, hx, ha⟩ := c.atom_exists s
      refine ⟨x, ?_, ?_⟩
      · simp [NativeMarking.run, hx, ha] <;> omega
      · simp [NativeMarking.run, hx, ha] <;> omega
    · obtain ⟨x, hx, ha⟩ := c.atom_exists ⟨0,hM⟩
      refine ⟨x, ?_, ?_⟩
      · simp [NativeMarking.run, hx, ha] <;> omega
      · simp [NativeMarking.run, hx, ha] <;> omega

/-- The first endpoint distinguishes runs even when they contain all atoms. -/
theorem run_start_injective (c : NativeMarking X M) {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun s : Fin M => c.run s k) := by
  intro s t h
  change c.run s k = c.run t k at h
  by_contra hne
  obtain ⟨x, hx, ha⟩ := c.atom_exists s
  obtain ⟨p, hp, he⟩ := c.endpoint_exists s
  have hxI : x ∈ c.run s k := by
    simp [NativeMarking.run, hx, ha] <;> omega
  have hxJ : x ∈ c.run t k := by rw [← h]; exact hxI
  have hspan : (t.val ≤ s.val ∧ s.val < t.val + k) ∨ s.val + M < t.val + k := by
    have hs := hxJ.1
    simpa only [hx] using hs
  have hpJ : p ∈ c.run t k := by
    exact ⟨by simpa only [hp] using hspan, Or.inr (by simpa only [hp] using hne)⟩
  have hpI : p ∈ c.run s k := by rw [h]; exact hpJ
  have hn := hpI.2
  simp [hp, he] at hn

theorem run_ne_full (c : NativeMarking X M) (s : Fin M) (k : ℕ) :
    c.run s k ≠ Set.univ := by
  intro h
  obtain ⟨p, hp, he⟩ := c.endpoint_exists s
  have hmem : p ∈ c.run s k := by rw [h]; trivial
  have hn := hmem.2
  simp [hp, he] at hn

/-- Counting starts by a direct injection into the r+k-1 possible slots. -/
theorem goodStarts_bound (M r k : ℕ) (hk : 0 < k) :
    (goodStarts M r k).card ≤ r + k - 1 := by
  let f (s : Fin M) : ℕ :=
    if s.val < r then s.val else r + (s.val + k - M - 1)
  have hc : (goodStarts M r k).card ≤ (Finset.range (r+k-1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro s hs
      change s ∈ goodStarts M r k at hs
      have h := (Finset.mem_filter.mp hs).2
      have hv := s.isLt
      change f s ∈ Finset.range (r+k-1)
      rw [Finset.mem_range]
      by_cases hsr : s.val < r <;> simp only [f, hsr, if_true, if_false] <;> omega
    · intro s hs t ht hst
      change s ∈ goodStarts M r k at hs
      change t ∈ goodStarts M r k at ht
      have h₁ := (Finset.mem_filter.mp hs).2
      have h₂ := (Finset.mem_filter.mp ht).2
      apply Fin.ext
      by_cases hsr : s.val < r <;> by_cases htr : t.val < r <;>
        simp only [f, hsr, htr, if_true, if_false] at hst <;> omega
  simpa using hc

/-- Exact count, including wraparound and overlapping start ranges. -/
theorem goodStarts_exact (M r k : ℕ) (hM : 0 < M) (hr : 0 < r)
    (hrM : r ≤ M) (hk : 0 < k) :
    (goodStarts M r k).card = min M (r+k-1) := by
  let B := min M (r+k-1)
  have hBM : B ≤ M := min_le_left _ _
  have hBr : B ≤ r+k-1 := min_le_right _ _
  have hu : (goodStarts M r k).card ≤ M := by
    have h := Finset.card_le_card
      (Finset.subset_univ (goodStarts M r k))
    simpa using h
  have hupper : (goodStarts M r k).card ≤ B :=
    le_min hu (goodStarts_bound M r k hk)
  let g (j : ℕ) : Fin M :=
    ⟨(if j < r then j else M - B + j) % M, Nat.mod_lt _ hM⟩
  have hg (j : ℕ) (hj : j < B) :
      (g j).val = (if j < r then j else M - B + j) := by
    change (if j < r then j else M - B + j) % M = _
    apply Nat.mod_eq_of_lt
    by_cases h : j < r <;> simp only [h, if_true, if_false] <;> omega
  have hl : (Finset.range B).card ≤ (goodStarts M r k).card := by
    apply Finset.card_le_card_of_injOn g
    · intro j hj
      change j ∈ Finset.range B at hj
      have hj' := Finset.mem_range.mp hj
      change g j ∈ goodStarts M r k
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hg j hj']
      by_cases hjr : j < r
      · rw [if_pos hjr]
        exact Or.inl hjr
      · rw [if_neg hjr]
        right
        have hjr' : r ≤ j := Nat.le_of_not_gt hjr
        have hBr' : B < r+k := lt_of_le_of_lt hBr (by omega)
        have hBj : B < j+k := lt_of_lt_of_le hBr' (Nat.add_le_add_right hjr' k)
        calc
          M = M-B+B := (Nat.sub_add_cancel hBM).symm
          _ < M-B+(j+k) := Nat.add_lt_add_left hBj _
          _ = M-B+j+k := (Nat.add_assoc _ _ _).symm
    · intro j hj l hl h
      change j ∈ Finset.range B at hj
      change l ∈ Finset.range B at hl
      have he := congrArg Fin.val h
      rw [hg j (Finset.mem_range.mp hj), hg l (Finset.mem_range.mp hl)] at he
      by_cases hjr : j < r <;> by_cases hlr : l < r <;>
        simp only [hjr, hlr, if_true, if_false] at he <;> omega
  have hlower : B ≤ (goodStarts M r k).card := by simpa using hl
  exact le_antisymm hupper hlower

noncomputable def properCriticalStates (c : NativeMarking X M) (r k : ℕ) :
    Finset (Set X) := by
  classical
  exact (goodStarts M r k).image (fun s => c.run s k)

noncomputable def criticalStates (c : NativeMarking X M) (r k : ℕ) :
    Finset (Set X) := by
  classical
  exact if k = M then insert Set.univ (properCriticalStates c r k)
    else properCriticalStates c r k

/-- The finite collection is exactly the actual length-k subsets meeting
the actual critical limb, in the coordinates of the marking. -/
theorem criticalStates_spec (c : NativeMarking X M) (hM : 0 < M)
    {r k : ℕ} (hr : 0 < r) (hrM : r ≤ M) (hk : 0 < k) (I : Set X) :
    I ∈ criticalStates c r k ↔
      c.LengthK k I ∧ (I ∩ c.run ⟨0,hM⟩ r).Nonempty := by
  classical
  have hbase : I ∈ properCriticalStates c r k ↔
      (∃ s : Fin M, I = c.run s k) ∧ (I ∩ c.run ⟨0,hM⟩ r).Nonempty := by
    unfold properCriticalStates
    constructor
    · intro hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨⟨s,rfl⟩, (meets_iff_start c hM hr hrM hk s).2
        (Finset.mem_filter.mp hs).2⟩
    · rintro ⟨⟨s,rfl⟩, hi⟩
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (meets_iff_start c hM hr hrM hk s).1 hi⟩, rfl⟩
  obtain ⟨x, hx, ha⟩ := c.atom_exists ⟨0,hM⟩
  have hfull : ((Set.univ : Set X) ∩ c.run ⟨0,hM⟩ r).Nonempty := by
    refine ⟨x, Set.mem_univ _, ?_⟩
    simp [NativeMarking.run, hx, ha] <;> omega
  by_cases hkm : k = M
  · rw [criticalStates, if_pos hkm, Finset.mem_insert, hbase]
    constructor
    · rintro (rfl | ⟨hs,hi⟩)
      · exact ⟨Or.inr ⟨hkm,rfl⟩, hfull⟩
      · exact ⟨Or.inl hs,hi⟩
    · rintro ⟨(hs | ⟨_,he⟩),hi⟩
      · exact Or.inr ⟨hs,hi⟩
      · exact Or.inl he
  · rw [criticalStates, if_neg hkm, hbase]
    constructor
    · rintro ⟨hs,hi⟩
      exact ⟨Or.inl hs,hi⟩
    · rintro ⟨(hs | ⟨he,_⟩),hi⟩
      · exact ⟨hs,hi⟩
      · exact False.elim (hkm he)

/-- Exact proper-interval count. Full-boundary saturation adds one state
at length M; it is not confused with any of the M punctured circles. -/
theorem critical_count_exact (c : NativeMarking X M) (hM : 0 < M)
    {r k : ℕ} (hr : 0 < r) (hrM : r ≤ M) (hk : 0 < k) :
    (criticalStates c r k).card = min M (r+k-1) + (if k = M then 1 else 0) := by
  classical
  have hbase : (properCriticalStates c r k).card = min M (r+k-1) := by
    unfold properCriticalStates
    rw [Finset.card_image_of_injective _ (run_start_injective c hk),
      goodStarts_exact M r k hM hr hrM hk]
  have hnot : (Set.univ : Set X) ∉ properCriticalStates c r k := by
    intro h
    unfold properCriticalStates at h
    obtain ⟨s, _, he⟩ := Finset.mem_image.mp h
    exact run_ne_full c s k he
  by_cases hkm : k = M
  · rw [criticalStates, if_pos hkm, Finset.card_insert_of_notMem hnot, hbase, if_pos hkm]
  · simp [criticalStates, hkm, hbase]

/-- Step (i): the source's 6b+k-1 bound on the actual subsets. -/
def CountStep (c : NativeMarking X M) (b r k : ℕ) : Prop :=
  (criticalStates c r k).card ≤ 6*b+k-1

theorem count_step (c : NativeMarking X M) (hM : 0 < M)
    {b r k : ℕ} (hb : 0 < b) (hr : 0 < r) (hrM : r ≤ M)
    (hrb : r ≤ 6*b) (hk : 0 < k) :
    CountStep c b r k := by
  unfold CountStep
  rw [critical_count_exact c hM hr hrM hk]
  by_cases h : k = M
  · rw [if_pos h, h]
    have hmin : min M (r+M-1) ≤ M := min_le_left _ _
    omega
  · rw [if_neg h, Nat.add_zero]
    have hmin : min M (r+k-1) ≤ r+k-1 := min_le_right _ _
    omega

/-- Step (ii): the visit positions and the actual iterate times are
separate. Strict excess is a hypothesis, not a non-strict comparison. -/
def RepetitionStep (c : NativeMarking X M) (hM : 0 < M) (b r k : ℕ) : Prop :=
  ∀ (N n : ℕ) (m : Fin N → ℕ) (I : ℕ → Set X),
    StrictMono m → (∀ j, m j ≤ n) →
    (∀ j, c.LengthK k (I (m j)) ∧
      (I (m j) ∩ c.run ⟨0,hM⟩ r).Nonempty) →
    6*b+k-1 < N →
    ∃ s t : Fin N, s < t ∧ m s < m t ∧ m t ≤ n ∧ I (m s) = I (m t)

theorem repetition_from_count (c : NativeMarking X M) (hM : 0 < M)
    {b r k : ℕ} (hr : 0 < r) (hrM : r ≤ M) (hk : 0 < k)
    (hc : CountStep c b r k) : RepetitionStep c hM b r k := by
  classical
  intro N n m I hm hn hvis hex
  have hcard : (criticalStates c r k).card < (Finset.univ : Finset (Fin N)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hc hex
  obtain ⟨s, _, t, _, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun j => I (m j)) (fun j _ =>
        (criticalStates_spec c hM hr hrM hk _).2 (hvis j))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨s,t,h,hm h,hn t,he⟩
  · exact ⟨t,s,h,hm h,hn s,he.symm⟩

theorem repetition_step (c : NativeMarking X M) (hM : 0 < M)
    {b r k : ℕ} (hb : 0 < b) (hr : 0 < r) (hrM : r ≤ M)
    (hrb : r ≤ 6*b) (hk : 0 < k) : RepetitionStep c hM b r k :=
  repetition_from_count c hM hr hrM hk (count_step c hM hb hr hrM hrb hk)

/-- Step (iii), left as a separate geometric obligation: no nonempty
proper multi-interval is periodic under the actual contour operation. -/
def NoPeriodicityStep (c : NativeMarking X M) (Φ : Set X → Set X) : Prop :=
  ∀ (J : Set X) (k q : ℕ), 0 < k → k ≤ M → 0 < q →
    c.LengthK k J → J ≠ Set.univ → (Φ^[q]) J ≠ J

/-- The actual constant-length visit plateau cannot persist past the
strict threshold if the single remaining no-periodicity step is proved.
This uses a repeat at actual times, not at visit-list positions. -/
theorem plateau_from_steps (c : NativeMarking X M) (hM : 0 < M)
    {b r k : ℕ} (hk : 0 < k) (hkM : k ≤ M)
    (Φ : Set X → Set X) (hrep : RepetitionStep c hM b r k)
    (hperiod : NoPeriodicityStep c Φ)
    (N n : ℕ) (m : Fin N → ℕ) (I : Set X)
    (hm : StrictMono m) (hn : ∀ j, m j ≤ n)
    (hvis : ∀ j, c.LengthK k ((Φ^[m j]) I) ∧
      (((Φ^[m j]) I) ∩ c.run ⟨0,hM⟩ r).Nonempty)
    (hproper : ∀ j, (Φ^[m j]) I ≠ Set.univ)
    (hex : 6*b+k-1 < N) : False := by
  obtain ⟨s,t,_,hst,_,he⟩ :=
    hrep N n m (fun j => (Φ^[j]) I) hm hn hvis hex
  have hdiff : 0 < m t - m s := by omega
  have hreturn : (Φ^[m t - m s]) ((Φ^[m s]) I) = (Φ^[m s]) I := by
    rw [← Function.iterate_add_apply, show m t - m s + m s = m t by omega]
    exact he.symm
  exact hperiod _ k _ hk hkM hdiff (hvis s).1 (hproper s) hreturn

/-- Decomposition in the source visit regime: steps (i) and (ii) hold
without a dynamical premise. Only (iii) is required to exclude the
constant-length proper plateau. -/
theorem bounded_visits_decomposition (c : NativeMarking X M) (hM : 0 < M)
    {b r k : ℕ} (hb : 0 < b) (hr : 0 < r) (hrM : r ≤ M)
    (hrb : r ≤ 6*b) (hk : 0 < k) (hkM : k ≤ M)
    (Φ : Set X → Set X) :
    CountStep c b r k ∧ RepetitionStep c hM b r k ∧
      (NoPeriodicityStep c Φ →
        ∀ (N n : ℕ) (m : Fin N → ℕ) (I : Set X),
          StrictMono m → (∀ j, m j ≤ n) →
          (∀ j, c.LengthK k ((Φ^[m j]) I) ∧
            (((Φ^[m j]) I) ∩ c.run ⟨0,hM⟩ r).Nonempty) →
          (∀ j, (Φ^[m j]) I ≠ Set.univ) →
          6*b+k-1 < N → False) := by
  have hc := count_step c hM hb hr hrM hrb hk
  have hrep := repetition_from_count c hM hr hrM hk hc
  refine ⟨hc,hrep,?_⟩
  intro hp N n m I hm hn hvis hproper hex
  exact plateau_from_steps c hM hk hkM Φ hrep hp N n m I hm hn hvis hproper hex

end LoopsFormal.KKLBoundedVisits
