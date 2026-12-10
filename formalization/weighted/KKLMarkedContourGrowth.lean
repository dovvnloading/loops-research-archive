import Mathlib

/-!
# Finite marked-contour growth and critical visits

Formalizes the finite part of the November 6 interval-growth audit.
The proper-state identifier retains the starting atom even for a punctured
circle. The full circle is a separate (absorbing) state. No identification
with the native non-locally-connected KKL boundary is assumed here.
-/

namespace KKLMarkedContourGrowth

/-- A cyclic length-k run starting at s shares an atom with the run
    of length r starting at zero. -/
def Meets {M : ℕ} (s : ZMod M) (k r : ℕ) : Prop :=
  ∃ i j : ℕ, i < k ∧ j < r ∧ s + (i : ZMod M) = (j : ZMod M)

noncomputable def starts (M k r : ℕ) : Finset (ZMod M) :=
  (Finset.range (r + k - 1)).image
    (fun t : ℕ => (t : ZMod M) - ((k - 1 : ℕ) : ZMod M))

theorem meets_mem_starts {M k r : ℕ} {s : ZMod M}
    (h : Meets s k r) : s ∈ starts M k r := by
  obtain ⟨i, j, hi, hj, he⟩ := h
  unfold starts
  apply Finset.mem_image.mpr
  refine ⟨j + (k - 1 - i), Finset.mem_range.mpr (by omega), ?_⟩
  have hh : i + (k - 1 - i) = k - 1 := by omega
  have hc : (i : ZMod M) + ((k - 1 - i : ℕ) : ZMod M) =
      ((k - 1 : ℕ) : ZMod M) := by
    simpa only [Nat.cast_add] using
      congrArg (fun a : ℕ => (a : ZMod M)) hh
  rw [Nat.cast_add, ← hc, ← he]
  ring

theorem mem_starts_meets {M k r : ℕ} {s : ZMod M}
    (hk : 0 < k) (hr : 0 < r) (h : s ∈ starts M k r) :
    Meets s k r := by
  unfold starts at h
  obtain ⟨t, ht, hs⟩ := Finset.mem_image.mp h
  have ht' := Finset.mem_range.mp ht
  rw [← hs]
  by_cases hle : t ≤ k - 1
  · refine ⟨k - 1 - t, 0, by omega, hr, ?_⟩
    have hh : t + (k - 1 - t) = k - 1 := by omega
    have hc : (t : ZMod M) + ((k - 1 - t : ℕ) : ZMod M) =
        ((k - 1 : ℕ) : ZMod M) := by
      simpa only [Nat.cast_add] using
        congrArg (fun a : ℕ => (a : ZMod M)) hh
    rw [← hc]
    <;> simp only [Nat.cast_zero]
    <;> ring
  · refine ⟨0, t - (k - 1), hk, by omega, ?_⟩
    have hh : (k - 1) + (t - (k - 1)) = t := by omega
    have hc : ((k - 1 : ℕ) : ZMod M) +
        ((t - (k - 1) : ℕ) : ZMod M) = (t : ZMod M) := by
      simpa only [Nat.cast_add] using
        congrArg (fun a : ℕ => (a : ZMod M)) hh
    rw [← hc]
    simp only [Nat.cast_zero]
    ring

theorem starts_card_le (M k r : ℕ) :
    (starts M k r).card ≤ r + k - 1 := by
  unfold starts
  exact Finset.card_image_le.trans (by simp)

/-- Exact count, including punctured-circle intervals of length M. -/
theorem starts_card_exact (M k r : ℕ) (hM : 0 < M) :
    (starts M k r).card = min M (r + k - 1) := by
  let N := r + k - 1
  let f : ℕ → ZMod M := fun t => (t : ZMod M) - ((k - 1 : ℕ) : ZMod M)
  change ((Finset.range N).image f).card = min M N
  have he : (Finset.range N).image f = (Finset.range (min M N)).image f := by
    ext s
    constructor
    · intro hs
      obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hs
      refine Finset.mem_image.mpr ⟨t % M, Finset.mem_range.mpr ?_, ?_⟩
      · exact lt_min (Nat.mod_lt _ hM)
          (lt_of_le_of_lt (Nat.mod_le _ _) (Finset.mem_range.mp ht))
      · simpa only [f, ZMod.natCast_mod] using hts
    · intro hs
      obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp ht) (min_le_right _ _)), hts⟩
  have hinj : Set.InjOn f (↑(Finset.range (min M N)) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < M := lt_of_lt_of_le (Finset.mem_range.mp ha) (min_le_left _ _)
    have hb' : b < M := lt_of_lt_of_le (Finset.mem_range.mp hb) (min_le_left _ _)
    have hcast : (a : ZMod M) = (b : ZMod M) := by
      have hh := congrArg (fun z : ZMod M => z + ((k - 1 : ℕ) : ZMod M)) hab
      simpa [f] using hh
    have hh := congrArg (fun z : ZMod M => z.val) hcast
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hh
  rw [he, Finset.card_image_of_injOn hinj, Finset.card_range]

theorem strict_excess_repeats {M k r n : ℕ} (s : ℕ → ZMod M)
    (hmeet : ∀ i < n, Meets (s i) k r) (hexcess : r + k - 1 < n) :
    ∃ i < n, ∃ j < n, i ≠ j ∧ s i = s j := by
  classical
  by_contra h
  have hi : ∀ i < n, ∀ j < n, s i = s j → i = j := by
    intro i hi j hj hij
    by_contra hne
    exact h ⟨i, hi, j, hj, hne, hij⟩
  have hc := Finset.le_card_of_inj_on_range s
    (fun i hi => meets_mem_starts (hmeet i hi)) hi
  exact (not_lt_of_ge (hc.trans (starts_card_le M k r))) hexcess

/-- Iteration with the order of composition fixed explicitly. -/
def orbit {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => f (orbit f n x)

theorem orbit_add {α : Type*} (f : α → α) (m n : ℕ) (x : α) :
    orbit f (m + n) x = orbit f n (orbit f m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (orbit f (m + n) x) = f (orbit f n (orbit f m x))
    exact congrArg f ih

theorem orbit_proper_backward {α : Type*} (f : α → α) (P : α → Prop)
    (hback : ∀ x, P (f x) → P x) (n : ℕ) (x : α) :
    P (orbit f n x) → P x := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro h
    exact ih (hback (orbit f n x) h)

theorem orbit_proper_prefix {α : Type*} (f : α → α) (P : α → Prop)
    (hback : ∀ x, P (f x) → P x) {i n : ℕ} {x : α}
    (hi : i ≤ n) (hn : P (orbit f n x)) : P (orbit f i x) := by
  have he : i + (n - i) = n := by omega
  rw [← he, orbit_add] at hn
  exact orbit_proper_backward f P hback (n - i) (orbit f i x) hn

theorem orbit_mass_mono {α : Type*} (f : α → α) (P : α → Prop)
    (μ : α → ℝ) (growth : ℝ) (hgrowth : 1 < growth) (hμ : ∀ x, 0 ≤ μ x)
    (hback : ∀ x, P (f x) → P x)
    (hstep : ∀ x, P (f x) → growth * μ x ≤ μ (f x))
    (n : ℕ) (x : α) : P (orbit f n x) → μ x ≤ μ (orbit f n x) := by
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro hn
    have hprev := hback (orbit f n x) hn
    have hle : μ (orbit f n x) ≤ growth * μ (orbit f n x) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hgrowth.le) (hμ (orbit f n x))]
    exact (ih hprev).trans (hle.trans (hstep (orbit f n x) hn))

theorem orbit_mass_strict {α : Type*} (f : α → α) (P : α → Prop)
    (μ : α → ℝ) (growth : ℝ) (hgrowth : 1 < growth) (hμ : ∀ x, 0 ≤ μ x)
    (hback : ∀ x, P (f x) → P x)
    (hstep : ∀ x, P (f x) → growth * μ x ≤ μ (f x))
    {n : ℕ} {x : α} (hn : 0 < n) (hx : 0 < μ x)
    (hp : P (orbit f n x)) : μ x < μ (orbit f n x) := by
  cases n with
  | zero => omega
  | succ n =>
    have hm := orbit_mass_mono f P μ growth hgrowth hμ hback hstep n x
      (hback (orbit f n x) hp)
    have hpos := lt_of_lt_of_le hx hm
    have hs : μ (orbit f n x) < growth * μ (orbit f n x) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hgrowth hpos
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hs (hstep (orbit f n x) hp))

theorem period_multiple {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hq : orbit f q x = x) (n : ℕ) : orbit f (n * q) x = x := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [Nat.succ_mul, orbit_add, ih, hq]

/-- Expansion alone is not enough: the zero-mass escape hypothesis is
    explicitly required. Properness is backwards invariant (full saturation
    is absorbing). -/
theorem no_proper_period {α : Type*} (f : α → α) (P : α → Prop)
    (μ : α → ℝ) (growth : ℝ) (hgrowth : 1 < growth) (hμ : ∀ x, 0 ≤ μ x)
    (hback : ∀ x, P (f x) → P x)
    (hstep : ∀ x, P (f x) → growth * μ x ≤ μ (f x))
    (hzero : ∀ x, P x → μ x = 0 →
      ∃ n, ¬ P (orbit f n x) ∨ 0 < μ (orbit f n x))
    (x : α) (hx : P x) (q : ℕ) (hq : 0 < q) :
    orbit f q x ≠ x := by
  intro hperiod
  by_cases hpos : 0 < μ x
  · have hs := orbit_mass_strict f P μ growth hgrowth hμ hback hstep hq hpos
      (show P (orbit f q x) by rw [hperiod]; exact hx)
    rw [hperiod] at hs
    exact (lt_irrefl _ hs)
  · have hz : μ x = 0 := le_antisymm (le_of_not_gt hpos) (hμ x)
    obtain ⟨n, he⟩ := hzero x hx hz
    let N := (n + 1) * q
    have hN : n ≤ N := by
      dsimp [N]
      calc
        n ≤ n + 1 := by omega
        _ = (n + 1) * 1 := by simp
        _ ≤ (n + 1) * q := Nat.mul_le_mul_left _ (by omega)
    have hpN : orbit f N x = x := period_multiple f hperiod (n + 1)
    have hPN : P (orbit f N x) := by rw [hpN]; exact hx
    have hPn := orbit_proper_prefix f P hback hN hPN
    rcases he with hn | hn
    · exact hn hPn
    · have hadd : n + (N - n) = N := by omega
      have hjoin : orbit f (N - n) (orbit f n x) = x := by
        rw [← orbit_add, hadd, hpN]
      have hm := orbit_mass_mono f P μ growth hgrowth hμ hback hstep
        (N - n) (orbit f n x)
        (show P (orbit f (N - n) (orbit f n x)) by rw [hjoin]; exact hx)
      rw [hjoin, hz] at hm
      exact (not_lt_of_ge hm) hn

/-- Proper nonperiodicity implies no repetition at distinct actual times,
    not merely at distinct positions in a selected list of visits. -/
theorem no_repeat_before {α : Type*} (f : α → α) (P : α → Prop)
    (hback : ∀ x, P (f x) → P x)
    (haper : ∀ x, P x → ∀ q, 0 < q → orbit f q x ≠ x)
    {x : α} {i j n : ℕ} (hi : i < j) (hj : j ≤ n)
    (hn : P (orbit f n x)) : orbit f i x ≠ orbit f j x := by
  intro he
  have hp := orbit_proper_prefix f P hback (show i ≤ n by omega) hn
  have hadd : i + (j - i) = j := by omega
  apply haper (orbit f i x) hp (j - i) (by omega)
  rw [← orbit_add, hadd, ← he]

theorem orbit_length_mono {α : Type*} (f : α → α) (P : α → Prop)
    (len : α → ℕ) (hback : ∀ x, P (f x) → P x)
    (hstep : ∀ x, P (f x) → len x ≤ len (f x))
    (n : ℕ) (x : α) : P (orbit f n x) → len x ≤ len (orbit f n x) := by
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro hp
    exact (ih (hback (orbit f n x) hp)).trans (hstep (orbit f n x) hp)

/-- The corrected growth proposition, with actual encounter times and
    the full-saturation alternative kept separate by the predicate P. -/
theorem critical_visits_force_growth {α : Type*} {M : ℕ}
    (f : α → α) (P : α → Prop) (len : α → ℕ) (start : α → ZMod M)
    (hback : ∀ x, P (f x) → P x)
    (hstep : ∀ x, P (f x) → len x ≤ len (f x))
    (haper : ∀ x, P x → ∀ q, 0 < q → orbit f q x ≠ x)
    (hid : ∀ a b, P a → P b → len a = len b → start a = start b → a = b)
    (x : α) (n r v : ℕ) (visit : ℕ → ℕ)
    (hvisit : ∀ i < v, visit i ≤ n)
    (hinj : ∀ i < v, ∀ j < v, visit i = visit j → i = j)
    (hmeet : ∀ i < v, Meets (start (orbit f (visit i) x))
      (len (orbit f (visit i) x)) r)
    (hexcess : r + len x - 1 < v) :
    ¬ P (orbit f n x) ∨ len x < len (orbit f n x) := by
  classical
  by_cases hn : P (orbit f n x)
  · right
    by_contra hnot
    have hflat : ∀ i, i ≤ n → len (orbit f i x) = len x := by
      intro i hi
      have hp := orbit_proper_prefix f P hback hi hn
      have hlo := orbit_length_mono f P len hback hstep i x hp
      have hadd : i + (n - i) = n := by omega
      have hjoin : orbit f (n - i) (orbit f i x) = orbit f n x := by
        rw [← orbit_add, hadd]
      have hhi := orbit_length_mono f P len hback hstep (n - i)
        (orbit f i x) (show P (orbit f (n - i) (orbit f i x)) by rw [hjoin]; exact hn)
      rw [hjoin] at hhi
      omega
    have hmeet' : ∀ i < v, Meets (start (orbit f (visit i) x)) (len x) r := by
      intro i hi
      simpa only [hflat (visit i) (hvisit i hi)] using hmeet i hi
    obtain ⟨i, hi, j, hj, hne, hs⟩ :=
      strict_excess_repeats (fun i => start (orbit f (visit i) x)) hmeet' hexcess
    have hvi : visit i ≤ n := hvisit i hi
    have hvj : visit j ≤ n := hvisit j hj
    have hp := orbit_proper_prefix f P hback hvi hn
    have hp' := orbit_proper_prefix f P hback hvj hn
    have he := hid _ _ hp hp' ((hflat _ hvi).trans (hflat _ hvj).symm) hs
    have hne' : visit i ≠ visit j := fun hh => hne (hinj i hi j hj hh)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact no_repeat_before f P hback haper hlt hvj hn he
    · exact no_repeat_before f P hback haper hlt hvi hn he.symm
  · exact Or.inl hn

/-- The cumulative number of candidate starts, summed over lengths 1..K. -/
def slotCount (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => slotCount r K + (r + K)

noncomputable def shortStates (M r : ℕ) : ℕ → Finset (ℕ × ZMod M)
  | 0 => ∅
  | K + 1 => shortStates M r K ∪
      (starts M (K + 1) r).image (fun s => (K + 1, s))

theorem mem_shortStates {M r k K : ℕ} {s : ZMod M}
    (hk : 0 < k) (hK : k ≤ K) (hm : Meets s k r) :
    (k, s) ∈ shortStates M r K := by
  induction K with
  | zero => omega
  | succ K ih =>
    rw [shortStates]
    apply Finset.mem_union.mpr
    by_cases h : k ≤ K
    · exact Or.inl (ih h)
    · have he : k = K + 1 := by omega
      subst k
      exact Or.inr (Finset.mem_image.mpr ⟨s, meets_mem_starts hm, rfl⟩)

theorem shortStates_card_le (M r K : ℕ) :
    (shortStates M r K).card ≤ slotCount r K := by
  induction K with
  | zero => simp [shortStates, slotCount]
  | succ K ih =>
    rw [shortStates, slotCount]
    have hc : ((starts M (K + 1) r).image (fun s => (K + 1, s))).card ≤
        r + K := by
      have hh := Finset.card_image_le (s := starts M (K + 1) r)
        (f := fun s => (K + 1, s))
      have hcount := starts_card_le M (K + 1) r
      omega
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih hc)

theorem slotCount_twice (r K : ℕ) :
    2 * slotCount r K + K = K * (2 * r + K) := by
  induction K with
  | zero => simp [slotCount]
  | succ K ih =>
    simp only [slotCount, Nat.succ_eq_add_one]
    nlinarith

theorem kkl_slotCount (b : ℕ) (hb : 0 < b) :
    slotCount (6 * b) (12 * b - 1) = (12 * b - 1)^2 := by
  let K := 12 * b - 1
  change slotCount (6 * b) K = K^2
  have hK : 2 * (6 * b) = K + 1 := by dsimp [K]; omega
  have h := slotCount_twice (6 * b) K
  rw [hK] at h
  nlinarith

/-- On a constant-length plateau each enlargement is equality, so the
    positive-time maps compose to an actual orbit segment. -/
theorem plateau_orbit {α : Type*} (f : α → α) (x : ℕ → α)
    (len : α → ℕ) (d : ℕ → ℕ) (n : ℕ)
    (hmono : ∀ i j, i ≤ j → j < n → len (x i) ≤ len (x j))
    (hpos : ∀ i, i + 1 < n → 0 < d i)
    (heqstep : ∀ i, i + 1 < n → len (x i) = len (x (i + 1)) →
      orbit f (d i) (x i) = x (i + 1))
    {i j : ℕ} (hij : i < j) (hj : j < n) (he : len (x i) = len (x j)) :
    ∃ t, 0 < t ∧ orbit f t (x i) = x j := by
  have aux : ∀ a, i + a < n → len (x i) = len (x (i + a)) →
      ∃ t, (0 < a → 0 < t) ∧ orbit f t (x i) = x (i + a) := by
    intro a
    induction a with
    | zero =>
      intro _ _
      exact ⟨0, by omega, by simp [orbit]⟩
    | succ a ih =>
      intro hbound hlen
      change i + a + 1 < n at hbound
      change len (x i) = len (x (i + a + 1)) at hlen
      have hlo := hmono i (i + a) (by omega) (by omega)
      have hhi := hmono (i + a) (i + a + 1) (by omega) hbound
      have he1 : len (x i) = len (x (i + a)) := by omega
      have he2 : len (x (i + a)) = len (x (i + a + 1)) := by omega
      obtain ⟨t, _, ht⟩ := ih (by omega) he1
      refine ⟨t + d (i + a), ?_, ?_⟩
      · intro _
        have hh := hpos (i + a) (by omega)
        omega
      · rw [orbit_add, ht, heqstep (i + a) (by omega) he2]
        rw [Nat.add_assoc]
  have hidx : i + (j - i) = j := by omega
  obtain ⟨t, ht, hte⟩ := aux (j - i) (by omega) (by rw [hidx]; exact he)
  exact ⟨t, ht (by omega), by rwa [hidx] at hte⟩

/-- Bound variable-time visits allowing arbitrary enlargement, provided
    equal-length enlargement is equality. The latter is the endpoint-aware
    rigidity of proper marked intervals, not of their bare atom sets. -/
theorem critical_chain_bound {α : Type*} {M : ℕ}
    (f : α → α) (P : α → Prop) (len : α → ℕ) (start : α → ZMod M)
    (haper : ∀ x, P x → ∀ q, 0 < q → orbit f q x ≠ x)
    (hid : ∀ a b, P a → P b → len a = len b → start a = start b → a = b)
    (x : ℕ → α) (d : ℕ → ℕ) (n r K : ℕ)
    (hp : ∀ i < n, P (x i))
    (hlen : ∀ i < n, 0 < len (x i) ∧ len (x i) ≤ K)
    (hmeet : ∀ i < n, Meets (start (x i)) (len (x i)) r)
    (hmono : ∀ i j, i ≤ j → j < n → len (x i) ≤ len (x j))
    (hpos : ∀ i, i + 1 < n → 0 < d i)
    (heqstep : ∀ i, i + 1 < n → len (x i) = len (x (i + 1)) →
      orbit f (d i) (x i) = x (i + 1)) :
    n ≤ slotCount r K := by
  have hmem : ∀ i < n, (len (x i), start (x i)) ∈ shortStates M r K :=
    fun i hi => mem_shortStates (hlen i hi).1 (hlen i hi).2 (hmeet i hi)
  have hinj : ∀ i < n, ∀ j < n,
      (len (x i), start (x i)) = (len (x j), start (x j)) → i = j := by
    intro i hi j hj he
    have hl := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    have hstate := hid _ _ (hp i hi) (hp j hj) hl hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨t, ht, hte⟩ := plateau_orbit f x len d n hmono hpos heqstep hlt hj hl
      exact haper (x i) (hp i hi) t ht (hte.trans hstate.symm)
    · obtain ⟨t, ht, hte⟩ := plateau_orbit f x len d n hmono hpos heqstep hlt hi hl.symm
      exact haper (x j) (hp j hj) t ht (hte.trans hstate)
  exact (Finset.le_card_of_inj_on_range (fun i => (len (x i), start (x i)))
    hmem hinj).trans (shortStates_card_le M r K)

theorem kkl_published_bound_exceeds_slots (b : ℕ) (hb : 0 < b) :
    slotCount (6 * b) (12 * b - 1) + 1 < 216 * b^2 := by
  rw [kkl_slotCount b hb]
  have hK : 12 * b - 1 ≤ 12 * b := Nat.sub_le _ _
  have hsq := Nat.mul_le_mul hK hK
  have hb2 : 0 < b^2 := pow_pos hb _
  nlinarith


/-- A proper cyclic run retains its omitted endpoint when its length is M.
    The whole circle is represented separately, e.g. by Option.none. -/
structure ProperRun (M : ℕ) where
  start : ZMod M
  length : ℕ
  positive : 0 < length
  bounded : length ≤ M

def Contained {M : ℕ} (s t : ProperRun M) : Prop :=
  ∃ d : ℕ, s.start = t.start + (d : ZMod M) ∧ d + s.length ≤ t.length

theorem properRun_eq {M : ℕ} {s t : ProperRun M}
    (hs : s.start = t.start) (hl : s.length = t.length) : s = t := by
  cases s with
  | mk ss sl sp sb =>
    cases t with
    | mk ts tl tp tb =>
      change ss = ts at hs
      change sl = tl at hl
      subst ts
      subst tl
      rfl

theorem contained_length {M : ℕ} {s t : ProperRun M}
    (h : Contained s t) : s.length ≤ t.length := by
  obtain ⟨d, _, hd⟩ := h
  omega

theorem contained_same_length {M : ℕ} {s t : ProperRun M}
    (h : Contained s t) (he : s.length = t.length) : s = t := by
  obtain ⟨d, hs, hd⟩ := h
  have hz : d = 0 := by omega
  apply properRun_eq _ he
  simpa [hz] using hs

theorem distinct_punctures_not_contained {M : ℕ} {s t : ProperRun M}
    (hs : s.length = M) (ht : t.length = M) (hne : s.start ≠ t.start) :
    ¬ Contained s t := by
  intro hc
  exact hne (congrArg ProperRun.start (contained_same_length hc (hs.trans ht.symm)))

/-- In the normalized cyclic list of vertex gate counts starting at a leaf,
    either the last count is one (the critical degree-two step has an extra
    preimage), or some noncritical step goes from one gate to two.
    Actual gate cardinalities and the geometric birth implication remain inputs. -/
theorem gate_birth_event (a : ℕ → ℕ) (p : ℕ) (hstart : a 0 = 1)
    (hb : ∀ i ≤ p, 0 < a i ∧ a i ≤ 2) :
    a p = 1 ∨ ∃ j < p, a j = 1 ∧ a (j + 1) = 2 := by
  have aux : ∀ n ≤ p, 1 < a n →
      ∃ j < n, a j = 1 ∧ a (j + 1) = 2 := by
    intro n
    induction n with
    | zero => intro _ hn; omega
    | succ n ih =>
      intro hn hval
      by_cases he : a n = 1
      · have hcap := (hb (n + 1) hn).2
        exact ⟨n, by omega, he, by omega⟩
      · have hpositive := (hb n (by omega)).1
        obtain ⟨j, hj, hj1, hj2⟩ := ih (by omega) (by omega)
        exact ⟨j, by omega, hj1, hj2⟩
  by_cases he : a p = 1
  · exact Or.inl he
  · have hpositive := (hb p le_rfl).1
    exact Or.inr (aux p le_rfl (by omega))

/-- Every persistently proper zero-weight state advances by one phase.
    One phase with a certified birth therefore gives escape within one cycle.
    This separates the arithmetic clock from the native geometric gate birth. -/
theorem zero_escape_from_phase_event {α : Type*} {p : ℕ} (hp : 0 < p)
    (f : α → α) (P : α → Prop) (μ : α → ℝ)
    (phase : α → ZMod p) (event : ZMod p)
    (hμ : ∀ x, 0 ≤ μ x)
    (hphase : ∀ x, P x → μ x = 0 → P (f x) → μ (f x) = 0 →
      phase (f x) = phase x + 1)
    (hbirth : ∀ x, P x → μ x = 0 → phase x = event →
      ¬ P (f x) ∨ 0 < μ (f x))
    (x : α) : ∃ n ≤ p, ¬ P (orbit f n x) ∨ 0 < μ (orbit f n x) := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  by_contra h
  have hkeep : ∀ n ≤ p, P (orbit f n x) ∧ μ (orbit f n x) = 0 := by
    intro n hn
    have hproper : P (orbit f n x) := by
      by_contra hbad
      exact h ⟨n, hn, Or.inl hbad⟩
    have hnot : ¬ 0 < μ (orbit f n x) := fun hpos => h ⟨n, hn, Or.inr hpos⟩
    exact ⟨hproper, le_antisymm (le_of_not_gt hnot) (hμ _)⟩
  have hclock : ∀ n ≤ p, phase (orbit f n x) = phase x + (n : ZMod p) := by
    intro n
    induction n with
    | zero => intro _; simp [orbit]
    | succ n ih =>
      intro hn
      have hcur := hkeep n (by omega)
      have hnext := hkeep (n + 1) hn
      have hh := hphase (orbit f n x) hcur.1 hcur.2 hnext.1 hnext.2
      change phase (orbit f (n + 1) x) = _ at hh
      rw [hh, ih (by omega), Nat.cast_succ, add_assoc]
  let k := (event - phase x).val
  have hk : k < p := ZMod.val_lt _
  have hhit : phase (orbit f k x) = event := by
    rw [hclock k hk.le]
    change phase x + ((event - phase x).val : ZMod p) = event
    rw [ZMod.natCast_zmod_val]
    ring
  have hcur := hkeep k hk.le
  have he := hbirth (orbit f k x) hcur.1 hcur.2 hhit
  exact h ⟨k + 1, by omega, he⟩

/-- The mass and cyclic-gate mechanisms together discharge the abstract
    nonperiodicity hypothesis; a global spectral radius alone cannot do so. -/
theorem no_period_with_gate_event {α : Type*} {p : ℕ} (hp : 0 < p)
    (f : α → α) (P : α → Prop) (μ : α → ℝ) (growth : ℝ)
    (phase : α → ZMod p) (event : ZMod p)
    (hgrowth : 1 < growth) (hμ : ∀ x, 0 ≤ μ x)
    (hback : ∀ x, P (f x) → P x)
    (hstep : ∀ x, P (f x) → growth * μ x ≤ μ (f x))
    (hphase : ∀ x, P x → μ x = 0 → P (f x) → μ (f x) = 0 →
      phase (f x) = phase x + 1)
    (hbirth : ∀ x, P x → μ x = 0 → phase x = event →
      ¬ P (f x) ∨ 0 < μ (f x))
    (x : α) (hx : P x) (q : ℕ) (hq : 0 < q) :
    orbit f q x ≠ x := by
  have hzero : ∀ x, P x → μ x = 0 →
      ∃ n, ¬ P (orbit f n x) ∨ 0 < μ (orbit f n x) := by
    intro y _ _
    obtain ⟨n, _, hn⟩ :=
      zero_escape_from_phase_event hp f P μ phase event hμ hphase hbirth y
    exact ⟨n, hn⟩
  exact no_proper_period f P μ growth hgrowth hμ hback hstep hzero x hx q hq

end KKLMarkedContourGrowth
