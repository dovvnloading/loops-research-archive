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


/-! ## Complete word substitution: a stronger finite certificate

In a complete positively oriented contour substitution, every atom has a
nonempty ordered image word. When a target interval is proper its trace is
the concatenation of all those words, with multiplicity. This condition
must be established geometrically before applying the results below.
-/

/-- Simultaneous ordered substitution, retaining every occurrence. -/
def wordStep {A : Type*} (σ : A → List A) (w : List A) : List A :=
  w.flatMap σ

theorem wordStep_append {A : Type*} (σ : A → List A) (u v : List A) :
    wordStep σ (u ++ v) = wordStep σ u ++ wordStep σ v := by
  induction u with
  | nil => simp [wordStep]
  | cons a u ih =>
    change σ a ++ wordStep σ (u ++ v) = (σ a ++ wordStep σ u) ++ wordStep σ v
    rw [ih, List.append_assoc]

theorem wordOrbit_append {A : Type*} (σ : A → List A) (n : ℕ) (u v : List A) :
    orbit (wordStep σ) n (u ++ v) =
      orbit (wordStep σ) n u ++ orbit (wordStep σ) n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wordStep σ (orbit (wordStep σ) n (u ++ v)) =
      wordStep σ (orbit (wordStep σ) n u) ++ wordStep σ (orbit (wordStep σ) n v)
    rw [ih, wordStep_append]

theorem wordOrbit_cons {A : Type*} (σ : A → List A) (n : ℕ) (a : A) (w : List A) :
    orbit (wordStep σ) n (a :: w) =
      orbit (wordStep σ) n [a] ++ orbit (wordStep σ) n w :=
  wordOrbit_append σ n [a] w

theorem wordStep_length_ge {A : Type*} (σ : A → List A)
    (hne : ∀ a, 0 < (σ a).length) (w : List A) :
    w.length ≤ (wordStep σ w).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    change (a :: w).length ≤ (σ a ++ wordStep σ w).length
    simp only [List.length_cons, List.length_append]
    have ha := hne a
    omega

theorem wordOrbit_length_ge {A : Type*} (σ : A → List A)
    (hne : ∀ a, 0 < (σ a).length) (n : ℕ) (w : List A) :
    w.length ≤ (orbit (wordStep σ) n w).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact ih.trans (wordStep_length_ge σ hne (orbit (wordStep σ) n w))

theorem singleton_of_length_one {A : Type*} (w : List A) (h : w.length = 1) :
    ∃ a, w = [a] := by
  cases w with
  | nil => simp at h
  | cons a w =>
    cases w with
    | nil => exact ⟨a, rfl⟩
    | cons b w => simp at h

/-- No positive-word cancellation is possible: a periodic nonempty word
    forces a periodic singleton, of the same (not necessarily least) period. -/
theorem periodic_word_forces_singleton {A : Type*} (σ : A → List A)
    (hne : ∀ a, 0 < (σ a).length) (w : List A) (hw : 0 < w.length) (q : ℕ)
    (hper : orbit (wordStep σ) q w = w) :
    ∃ a, orbit (wordStep σ) q [a] = [a] := by
  cases w with
  | nil => simp at hw
  | cons a w =>
    have hlen := congrArg List.length hper
    rw [wordOrbit_cons, List.length_append, List.length_cons] at hlen
    have htail := wordOrbit_length_ge σ hne q w
    have hhead := wordOrbit_length_ge σ hne q [a]
    change 1 ≤ (orbit (wordStep σ) q [a]).length at hhead
    have hone : (orbit (wordStep σ) q [a]).length = 1 := by omega
    obtain ⟨b, hb⟩ := singleton_of_length_one _ hone
    rw [wordOrbit_cons, hb] at hper
    change b :: orbit (wordStep σ) q w = a :: w at hper
    have hba : b = a := (List.cons.inj hper).1
    exact ⟨a, hb.trans (congrArg (fun c => [c]) hba)⟩

/-- A finite alphabet with no periodic singleton must grow every singleton
    within one alphabet cardinality, not merely eventually. -/
theorem singleton_growth_by_card {A : Type*} [Fintype A] (σ : A → List A)
    (hne : ∀ a, 0 < (σ a).length)
    (haper : ∀ a : A, ∀ q : ℕ, 0 < q → orbit (wordStep σ) q [a] ≠ [a])
    (a : A) : 2 ≤ (orbit (wordStep σ) (Fintype.card A) [a]).length := by
  classical
  let N := Fintype.card A
  change 2 ≤ (orbit (wordStep σ) N [a]).length
  by_contra hnot
  have hlen : ∀ i ≤ N, (orbit (wordStep σ) i [a]).length = 1 := by
    intro i hi
    have hlo := wordOrbit_length_ge σ hne i [a]
    change 1 ≤ (orbit (wordStep σ) i [a]).length at hlo
    have hhi := wordOrbit_length_ge σ hne (N - i) (orbit (wordStep σ) i [a])
    rw [← orbit_add, show i + (N - i) = N by omega] at hhi
    omega
  let pick : ℕ → A := fun i => (orbit (wordStep σ) i [a]).headD a
  have hsingle : ∀ i < N + 1, orbit (wordStep σ) i [a] = [pick i] := by
    intro i hi
    obtain ⟨b, hb⟩ := singleton_of_length_one _ (hlen i (by omega))
    simp [pick, hb]
  have hstrict : ∀ i j, i < j → j < N + 1 → pick i ≠ pick j := by
    intro i j hij hj he
    have hi : i < N + 1 := by omega
    apply haper (pick i) (j - i) (by omega)
    calc
      orbit (wordStep σ) (j - i) [pick i] =
          orbit (wordStep σ) (i + (j - i)) [a] := by
            rw [orbit_add, hsingle i hi]
      _ = [pick i] := by
        rw [show i + (j - i) = j by omega, hsingle j hj, he]
  have hinj : ∀ i < N + 1, ∀ j < N + 1, pick i = pick j → i = j := by
    intro i hi j hj he
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hstrict i j hlt hj he
    · exact hstrict j i hlt hi he.symm
  have hm : ∀ i < N + 1, pick i ∈ (Finset.univ : Finset A) :=
    fun _ _ => Finset.mem_univ _
  have hc := Finset.le_card_of_inj_on_range pick hm hinj
  rw [Finset.card_univ] at hc
  change N + 1 ≤ N at hc
  omega

/-- Conversely the cardinality-time growth test excludes every positive
    singleton period. Thus the test is finite and both necessary and sufficient. -/
theorem singleton_cycle_free_iff_card_growth {A : Type*} [Fintype A]
    (σ : A → List A) (hne : ∀ a, 0 < (σ a).length) :
    (∀ a : A, ∀ q : ℕ, 0 < q → orbit (wordStep σ) q [a] ≠ [a]) ↔
      (∀ a : A, 2 ≤ (orbit (wordStep σ) (Fintype.card A) [a]).length) := by
  constructor
  · intro h a
    exact singleton_growth_by_card σ hne h a
  · intro h a q hq hper
    let N := Fintype.card A
    let t := (N + 1) * q
    have hNt : N ≤ t := by
      dsimp [t]
      calc
        N ≤ N + 1 := by omega
        _ = (N + 1) * 1 := by simp
        _ ≤ (N + 1) * q := Nat.mul_le_mul_left _ (by omega)
    have he : orbit (wordStep σ) t [a] = [a] :=
      period_multiple (wordStep σ) hper (N + 1)
    have hm := wordOrbit_length_ge σ hne (t - N) (orbit (wordStep σ) N [a])
    rw [← orbit_add, show N + (t - N) = t by omega, he] at hm
    have hg := h a
    change 2 ≤ (orbit (wordStep σ) N [a]).length at hg
    change (orbit (wordStep σ) N [a]).length ≤ 1 at hm
    omega

/-- A uniform lower bound for singleton image lengths adds across any word;
    it does not collapse repeated letters to a set. -/
theorem wordOrbit_length_mul {A : Type*} (σ : A → List A) (n C : ℕ)
    (h : ∀ a, C ≤ (orbit (wordStep σ) n [a]).length) (w : List A) :
    C * w.length ≤ (orbit (wordStep σ) n w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordOrbit_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have ha := h a
    omega

theorem wordOrbit_length_doubling {A : Type*} (σ : A → List A) (n : ℕ)
    (h : ∀ a, 2 ≤ (orbit (wordStep σ) n [a]).length) (q : ℕ) (w : List A) :
    2^q * w.length ≤ (orbit (wordStep σ) (q * n) w).length := by
  induction q with
  | zero => simp [orbit]
  | succ q ih =>
    rw [Nat.succ_mul, orbit_add, pow_succ]
    calc
      (2^q * 2) * w.length = 2 * (2^q * w.length) := by ac_rfl
      _ ≤ 2 * (orbit (wordStep σ) (q * n) w).length := Nat.mul_le_mul_left _ ih
      _ ≤ (orbit (wordStep σ) n (orbit (wordStep σ) (q * n) w)).length :=
        wordOrbit_length_mul σ n 2 h _

/-- A proper contour orbit has the complete word substitution trace, provided
    the one-step geometric identification holds on every proper image. -/
theorem proper_trace_orbit {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → trace (f x) = wordStep σ (trace x))
    (n : ℕ) (x : S) (hp : P (orbit f n x)) :
    trace (orbit f n x) = orbit (wordStep σ) n (trace x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P (f (orbit f n x)) at hp
    change trace (f (orbit f n x)) = wordStep σ (orbit (wordStep σ) n (trace x))
    rw [htrace _ hp, ih (hback _ hp)]

/-- An atom-level finite certificate suffices for proper-contour nonperiodicity.
    No separate Perron--Frobenius mass on arbitrary intervals is needed. -/
theorem no_period_from_word_certificate {S A : Type*} [Fintype A]
    (f : S → S) (P : S → Prop) (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → trace (f x) = wordStep σ (trace x))
    (hpositive : ∀ x, P x → 0 < (trace x).length)
    (hne : ∀ a, 0 < (σ a).length)
    (hcard : ∀ a, 2 ≤ (orbit (wordStep σ) (Fintype.card A) [a]).length)
    (x : S) (hx : P x) (q : ℕ) (hq : 0 < q) :
    orbit f q x ≠ x := by
  intro he
  have hp : P (orbit f q x) := by rw [he]; exact hx
  have ht := proper_trace_orbit f P trace σ hback htrace q x hp
  rw [he] at ht
  obtain ⟨a, ha⟩ := periodic_word_forces_singleton σ hne (trace x)
    (hpositive x hx) q ht.symm
  exact (singleton_cycle_free_iff_card_growth σ hne).mpr hcard a q hq ha

/-- Quantitative saturation: once the exponential lower bound exceeds the
    maximal proper trace length, the orbit cannot remain proper. -/
theorem saturation_from_word_certificate {S A : Type*} [Fintype A]
    (f : S → S) (P : S → Prop) (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → trace (f x) = wordStep σ (trace x))
    (M : ℕ) (hbound : ∀ x, P x → (trace x).length ≤ M)
    (hcard : ∀ a, 2 ≤ (orbit (wordStep σ) (Fintype.card A) [a]).length)
    (x : S) (q : ℕ) (hexcess : M < 2^q * (trace x).length) :
    ¬ P (orbit f (q * Fintype.card A) x) := by
  intro hp
  have ht := proper_trace_orbit f P trace σ hback htrace (q * Fintype.card A) x hp
  have hg := wordOrbit_length_doubling σ (Fintype.card A) hcard q (trace x)
  rw [← ht] at hg
  exact (not_lt_of_ge (hg.trans (hbound _ hp))) hexcess

/-- The containment formulation of the visit chain does not have to assume
    plateau equality: nondecrease and equality follow from the actual
    proper-image containment witnesses. -/
theorem properRun_chain_bound {S : Type*} {M : ℕ}
    (f : S → S) (P : S → Prop) (run : S → ProperRun M)
    (hback : ∀ x, P (f x) → P x)
    (hstep : ∀ x, P (f x) → (run x).length ≤ (run (f x)).length)
    (haper : ∀ x, P x → ∀ q, 0 < q → orbit f q x ≠ x)
    (hinjective : ∀ a b, P a → P b → run a = run b → a = b)
    (x : ℕ → S) (d : ℕ → ℕ) (n r K : ℕ)
    (hp : ∀ i < n, P (x i))
    (hlen : ∀ i < n, (run (x i)).length ≤ K)
    (hmeet : ∀ i < n, Meets (run (x i)).start (run (x i)).length r)
    (hpos : ∀ i, i + 1 < n → 0 < d i)
    (hcontain : ∀ i, i + 1 < n →
      P (orbit f (d i) (x i)) ∧
      Contained (run (orbit f (d i) (x i))) (run (x (i + 1)))) :
    n ≤ slotCount r K := by
  let len : S → ℕ := fun y => (run y).length
  have hlocal : ∀ i, i + 1 < n → len (x i) ≤ len (x (i + 1)) := by
    intro i hi
    obtain ⟨hproper, hc⟩ := hcontain i hi
    exact (orbit_length_mono f P len hback hstep (d i) (x i) hproper).trans
      (contained_length hc)
  have hmono : ∀ i j, i ≤ j → j < n → len (x i) ≤ len (x j) := by
    intro i j hij hj
    induction j with
    | zero =>
      have he : i = 0 := by omega
      rw [he]
    | succ j ih =>
      by_cases he : i = j + 1
      · rw [he]
      · have hle : i ≤ j := by omega
        exact (ih hle (by omega)).trans (hlocal j hj)
  have heq : ∀ i, i + 1 < n → len (x i) = len (x (i + 1)) →
      orbit f (d i) (x i) = x (i + 1) := by
    intro i hi he
    obtain ⟨hproper, hc⟩ := hcontain i hi
    have hlo := orbit_length_mono f P len hback hstep (d i) (x i) hproper
    have hhi : len (orbit f (d i) (x i)) ≤ len (x (i + 1)) := contained_length hc
    have hlenEq : len (orbit f (d i) (x i)) = len (x (i + 1)) := by omega
    exact hinjective _ _ hproper (hp _ hi) (contained_same_length hc hlenEq)
  exact critical_chain_bound f P len (fun y => (run y).start) haper
    (fun a b ha hb hl hs => hinjective a b ha hb (properRun_eq hs hl))
    x d n r K hp (fun i hi => ⟨(run (x i)).positive, hlen i hi⟩)
    hmeet hmono hpos heq


/-! ## Endpoint-birth tolerant substitution

The exact word identity above is stronger than necessary. Additional atoms
can be born at internal marked endpoints when a larger interval is
saturated. It is sufficient that the required atom images occur, in order
and without losing multiplicity, as a sublist of the complete proper trace.
-/

theorem wordStep_sublist {A : Type*} (σ : A → List A) {u v : List A}
    (h : List.Sublist u v) : List.Sublist (wordStep σ u) (wordStep σ v) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    change List.Sublist (wordStep σ _) (σ a ++ wordStep σ _)
    exact ih.trans (List.sublist_append_right (σ a) _)
  | cons_cons a _ ih =>
    change List.Sublist (σ a ++ wordStep σ _) (σ a ++ wordStep σ _)
    exact ih.append_left (σ a)

/-- The mandatory iterated word embeds in the actual complete trace, even
    if saturation creates additional atoms at intermediate marks. -/
theorem proper_trace_sublist_orbit {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → List.Sublist (wordStep σ (trace x)) (trace (f x)))
    (n : ℕ) (x : S) (hp : P (orbit f n x)) :
    List.Sublist (orbit (wordStep σ) n (trace x)) (trace (orbit f n x)) := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    change P (f (orbit f n x)) at hp
    change List.Sublist (wordStep σ (orbit (wordStep σ) n (trace x)))
      (trace (f (orbit f n x)))
    exact (wordStep_sublist σ (ih (hback _ hp))).trans (htrace _ hp)

theorem proper_trace_length_nondecrease {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → List.Sublist (wordStep σ (trace x)) (trace (f x)))
    (hne : ∀ a, 0 < (σ a).length)
    (n : ℕ) (x : S) (hp : P (orbit f n x)) :
    (trace x).length ≤ (trace (orbit f n x)).length :=
  (wordOrbit_length_ge σ hne n (trace x)).trans
    (proper_trace_sublist_orbit f P trace σ hback htrace n x hp).length_le

/-- A shorter, instance-specific certificate time L is allowed; the
    cardinality-time theorem supplies a uniform choice when no cycles exist. -/
theorem saturation_from_subword_certificate {S A : Type*}
    (f : S → S) (P : S → Prop) (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → List.Sublist (wordStep σ (trace x)) (trace (f x)))
    (M L : ℕ) (hbound : ∀ x, P x → (trace x).length ≤ M)
    (hgrowth : ∀ a, 2 ≤ (orbit (wordStep σ) L [a]).length)
    (x : S) (q : ℕ) (hexcess : M < 2^q * (trace x).length) :
    ¬ P (orbit f (q * L) x) := by
  intro hp
  have hsub := (proper_trace_sublist_orbit f P trace σ hback htrace (q * L) x hp).length_le
  have hg := wordOrbit_length_doubling σ L hgrowth q (trace x)
  exact (not_lt_of_ge (hg.trans (hsub.trans (hbound _ hp)))) hexcess

/-- Proper nonperiodicity survives extra ordered births; equality of traces
    is not needed. Repetition would make the mandatory exponential lower
    bound exceed the length of the repeated trace. -/
theorem no_period_from_subword_certificate {S A : Type*}
    (f : S → S) (P : S → Prop) (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → List.Sublist (wordStep σ (trace x)) (trace (f x)))
    (hpositive : ∀ x, P x → 0 < (trace x).length)
    (L : ℕ) (hgrowth : ∀ a, 2 ≤ (orbit (wordStep σ) L [a]).length)
    (x : S) (hx : P x) (q : ℕ) (hq : 0 < q) :
    orbit f q x ≠ x := by
  intro he
  have hret : orbit f (q * L) x = x := by
    rw [Nat.mul_comm]
    exact period_multiple f he L
  have hp : P (orbit f (q * L) x) := by rw [hret]; exact hx
  have hsub := (proper_trace_sublist_orbit f P trace σ hback htrace (q * L) x hp).length_le
  have hg := (wordOrbit_length_doubling σ L hgrowth q (trace x)).trans hsub
  rw [hret] at hg
  have hpow : 1 < (2 : ℕ)^q := by
    cases q with
    | zero => omega
    | succ q =>
      rw [pow_succ]
      have hpos : 0 < (2 : ℕ)^q := pow_pos (by decide) _
      omega
  have hgt : (trace x).length < 2^q * (trace x).length := by
    simpa only [one_mul] using (mul_lt_mul_of_pos_right hpow (hpositive x hx))
  exact (not_lt_of_ge hg) hgt


/-! ## Multiplicity-only certificates and context-dependent local ranks

For the quantitative growth argument, cyclic order is stronger than
necessary. Distinct required occurrences must survive, but their order
can be forgotten in the numerical estimate. A single fixed substitution
is also stronger than necessary if each one-child transition decreases
a common bounded rank.
-/

theorem subperm_length_bound {A : Type*} {u v : List A}
    (h : List.Subperm u v) : u.length ≤ v.length := by
  obtain ⟨w, hperm, hsub⟩ := List.subperm_iff.mp h
  rw [← hperm.length_eq]
  exact hsub.length_le

theorem wordStep_subperm {A : Type*} (σ : A → List A) {u v : List A}
    (h : List.Subperm u v) : List.Subperm (wordStep σ u) (wordStep σ v) := by
  obtain ⟨w, hperm, hsub⟩ := List.subperm_iff.mp h
  refine List.subperm_iff.mpr ⟨wordStep σ w, ?_, wordStep_sublist σ hsub⟩
  exact hperm.flatMap_right σ

/-- The exact numerical acceptance test is a count for every atom label,
    not a set-inclusion test which could reuse an occurrence. -/
theorem occurrence_domination_iff_counts {A : Type*} [DecidableEq A]
    (u v : List A) : List.Subperm u v ↔ ∀ a, u.count a ≤ v.count a :=
  List.subperm_iff_count

/-- Local certificates may use distinct physical occurrence tags, even if
    several tags have the same atom label. Forgetting tags preserves the
    multiplicity inequality, without assuming their global cyclic order. -/
theorem tagged_occurrences_subperm {T A : Type*} (label : T → A)
    (required actual : List T) (hn : required.Nodup)
    (hinc : ∀ t ∈ required, t ∈ actual) :
    List.Subperm (required.map label) (actual.map label) := by
  have h : List.Subperm required actual := hn.subperm hinc
  obtain ⟨w, hperm, hsub⟩ := List.subperm_iff.mp h
  exact List.subperm_iff.mpr ⟨w.map label, hperm.map label, hsub.map label⟩

theorem proper_trace_subperm_orbit {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → List.Subperm (wordStep σ (trace x)) (trace (f x)))
    (n : ℕ) (x : S) (hp : P (orbit f n x)) :
    List.Subperm (orbit (wordStep σ) n (trace x)) (trace (orbit f n x)) := by
  induction n with
  | zero => exact List.Subperm.refl _
  | succ n ih =>
    change P (f (orbit f n x)) at hp
    change List.Subperm (wordStep σ (orbit (wordStep σ) n (trace x)))
      (trace (f (orbit f n x)))
    exact (wordStep_subperm σ (ih (hback _ hp))).trans (htrace _ hp)

theorem saturation_from_multiplicity_certificate {S A : Type*}
    (f : S → S) (P : S → Prop) (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → List.Subperm (wordStep σ (trace x)) (trace (f x)))
    (M L : ℕ) (hbound : ∀ x, P x → (trace x).length ≤ M)
    (hgrowth : ∀ a, 2 ≤ (orbit (wordStep σ) L [a]).length)
    (x : S) (q : ℕ) (hexcess : M < 2^q * (trace x).length) :
    ¬ P (orbit f (q * L) x) := by
  intro hp
  have hsub := subperm_length_bound (proper_trace_subperm_orbit f P trace σ
    hback htrace (q * L) x hp)
  have hg := wordOrbit_length_doubling σ L hgrowth q (trace x)
  exact (not_lt_of_ge (hg.trans (hsub.trans (hbound _ hp)))) hexcess

theorem no_period_from_multiplicity_certificate {S A : Type*}
    (f : S → S) (P : S → Prop) (trace : S → List A) (σ : A → List A)
    (hback : ∀ x, P (f x) → P x)
    (htrace : ∀ x, P (f x) → List.Subperm (wordStep σ (trace x)) (trace (f x)))
    (hpositive : ∀ x, P x → 0 < (trace x).length)
    (L : ℕ) (hgrowth : ∀ a, 2 ≤ (orbit (wordStep σ) L [a]).length)
    (x : S) (hx : P x) (q : ℕ) (hq : 0 < q) :
    orbit f q x ≠ x := by
  intro he
  have hret : orbit f (q * L) x = x := by
    rw [Nat.mul_comm]
    exact period_multiple f he L
  have hp : P (orbit f (q * L) x) := by rw [hret]; exact hx
  have hsub := subperm_length_bound (proper_trace_subperm_orbit f P trace σ
    hback htrace (q * L) x hp)
  have hg := (wordOrbit_length_doubling σ L hgrowth q (trace x)).trans hsub
  rw [hret] at hg
  have hpow : 1 < (2 : ℕ)^q := by
    cases q with
    | zero => omega
    | succ q =>
      rw [pow_succ]
      have hpos : 0 < (2 : ℕ)^q := pow_pos (by decide) _
      omega
  have hgt : (trace x).length < 2^q * (trace x).length := by
    simpa only [one_mul] using (mul_lt_mul_of_pos_right hpow (hpositive x hx))
  exact (not_lt_of_ge hg) hgt

/-- The finite branching-time test supplies a rank, bounded by L, on
    singleton edges. This rank is the first time the atom branches. -/
theorem exists_rank_from_growth {A : Type*} (σ : A → List A) (L : ℕ)
    (hL : ∀ a, 2 ≤ (orbit (wordStep σ) L [a]).length) :
    ∃ rank : A → ℕ, (∀ a, rank a ≤ L) ∧
      (∀ a b, σ a = [b] → rank b < rank a) := by
  classical
  have hex : ∀ a : A, ∃ n : ℕ, 2 ≤ (orbit (wordStep σ) n [a]).length :=
    fun a => ⟨L, hL a⟩
  let rank : A → ℕ := fun a => Nat.find (hex a)
  have hspec : ∀ a, 2 ≤ (orbit (wordStep σ) (rank a) [a]).length :=
    fun a => Nat.find_spec (hex a)
  refine ⟨rank, fun a => Nat.find_min' (hex a) (hL a), ?_⟩
  intro a b hab
  have hpos : 0 < rank a := by
    by_contra hh
    have hz : rank a = 0 := by omega
    have hs := hspec a
    rw [hz] at hs
    simp [orbit] at hs
  have hr : 1 + (rank a - 1) = rank a := by omega
  have hfirst : orbit (wordStep σ) 1 [a] = [b] := by
    simp [orbit, wordStep, hab]
  have hs := hspec a
  rw [← hr, orbit_add, hfirst] at hs
  have hmin : rank b ≤ rank a - 1 := Nat.find_min' (hex b) hs
  omega

/-- A uniformly bounded singleton rank is a cheap branching certificate.
    The word may be evaluated only along its singleton prefix. -/
theorem singleton_growth_from_rank {A : Type*} (σ : A → List A)
    (hne : ∀ a, 0 < (σ a).length) (rank : A → ℕ)
    (hstep : ∀ a b, σ a = [b] → rank b < rank a)
    (a : A) (R : ℕ) (hr : rank a ≤ R) :
    2 ≤ (orbit (wordStep σ) (R + 1) [a]).length := by
  induction R generalizing a with
  | zero =>
    change 2 ≤ (wordStep σ [a]).length
    have he : wordStep σ [a] = σ a := by simp [wordStep]
    rw [he]
    by_contra hh
    have ha := hne a
    obtain ⟨b, hb⟩ := singleton_of_length_one (σ a) (by omega)
    have hs := hstep a b hb
    omega
  | succ R ih =>
    by_cases hbranch : 2 ≤ (σ a).length
    · have hfirst : orbit (wordStep σ) 1 [a] = σ a := by simp [orbit, wordStep]
      have hm := wordOrbit_length_ge σ hne (R + 1) (σ a)
      have ht : 1 + (R + 1) = R.succ + 1 := by omega
      rw [← ht, orbit_add, hfirst]
      exact hbranch.trans hm
    · have ha := hne a
      obtain ⟨b, hb⟩ := singleton_of_length_one (σ a) (by omega)
      have hs := hstep a b hb
      have hfirst : orbit (wordStep σ) 1 [a] = [b] := by
        simp [orbit, wordStep, hb]
      have ht : 1 + (R + 1) = R.succ + 1 := by omega
      rw [← ht, orbit_add, hfirst]
      exact ih b (by omega)

/-- Mass of a letter lies in [R+1,2R+1]. One-child rank descent gives
    at least one unit of gain, and two children also give at least one. -/
def rankWeight {A : Type*} (R : ℕ) (rank : A → ℕ) (a : A) : ℕ :=
  R + 1 + (R - rank a)

def rankMass {A : Type*} (R : ℕ) (rank : A → ℕ) (w : List A) : ℕ :=
  (w.map (rankWeight R rank)).sum

theorem rankMass_bounds {A : Type*} (R : ℕ) (rank : A → ℕ) (w : List A) :
    (R + 1) * w.length ≤ rankMass R rank w ∧
      rankMass R rank w ≤ (2 * R + 1) * w.length := by
  induction w with
  | nil => simp [rankMass]
  | cons a w ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have ha : R + 1 ≤ rankWeight R rank a ∧ rankWeight R rank a ≤ 2*R+1 := by
      unfold rankWeight
      omega
    simp only [rankMass, List.map_cons, List.sum_cons] at *
    simp only [List.length_cons, Nat.mul_succ]
    omega

theorem rankMass_append {A : Type*} (R : ℕ) (rank : A → ℕ) (u v : List A) :
    rankMass R rank (u ++ v) = rankMass R rank u + rankMass R rank v := by
  simp [rankMass]

theorem rankMass_subperm {A : Type*} (R : ℕ) (rank : A → ℕ) {u v : List A}
    (h : List.Subperm u v) : rankMass R rank u ≤ rankMass R rank v := by
  obtain ⟨w, hperm, hsub⟩ := List.subperm_iff.mp h
  obtain ⟨extra, hextra⟩ := hsub.exists_perm_append
  have he1 : rankMass R rank w = rankMass R rank v :=
    (hperm.map (rankWeight R rank)).sum_nat
  have he2 : rankMass R rank w = rankMass R rank (u ++ extra) :=
    (hextra.map (rankWeight R rank)).sum_nat
  rw [rankMass_append] at he2
  omega

/-- A local image block need not come from a fixed substitution. It must
    contain at least two children, or one child with smaller rank. -/
def RankedBlock {A : Type*} (rank : A → ℕ) (a : A) (bs : List A) : Prop :=
  2 ≤ bs.length ∨ ∃ b, bs = [b] ∧ rank b < rank a

theorem ranked_block_gain {A : Type*} (R : ℕ) (rank : A → ℕ)
    (hr : ∀ a, rank a ≤ R) (a : A) (bs : List A)
    (h : RankedBlock rank a bs) :
    rankWeight R rank a + 1 ≤ rankMass R rank bs := by
  rcases h with hbranch | ⟨b, rfl, hdescent⟩
  · have hlo := (rankMass_bounds R rank bs).1
    have hm := Nat.mul_le_mul_left (R + 1) hbranch
    have ht : (R + 1) * 2 = 2 * R + 2 := by omega
    rw [ht] at hm
    unfold rankWeight
    omega
  · have ha := hr a
    have hb := hr b
    simp [rankMass, rankWeight]
    omega

/-- Every occurrence of a source atom is charged a separate block. The
    flattened blocks need only be a sub-permutation of the target trace;
    extra endpoint births and a rearrangement of occurrences are allowed. -/
theorem ranked_blocks_gain {A : Type*} (R : ℕ) (rank : A → ℕ)
    (hr : ∀ a, rank a ≤ R) {src : List A} {blocks : List (List A)}
    (h : List.Forall₂ (RankedBlock rank) src blocks) :
    rankMass R rank src + src.length ≤ rankMass R rank blocks.flatten := by
  induction h with
  | nil => simp [rankMass]
  | @cons a bs src blocks hhead htail ih =>
    have ha := ranked_block_gain R rank hr a bs hhead
    rw [List.flatten_cons, rankMass_append]
    simp only [rankMass, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem ranked_blocks_target_gain {A : Type*} (R : ℕ) (rank : A → ℕ)
    (hr : ∀ a, rank a ≤ R) {src target : List A} {blocks : List (List A)}
    (h : List.Forall₂ (RankedBlock rank) src blocks)
    (hcover : List.Subperm blocks.flatten target) :
    rankMass R rank src + src.length ≤ rankMass R rank target :=
  (ranked_blocks_gain R rank hr h).trans (rankMass_subperm R rank hcover)

theorem ranked_blocks_length_ge {A : Type*} (rank : A → ℕ)
    {src : List A} {blocks : List (List A)}
    (h : List.Forall₂ (RankedBlock rank) src blocks) :
    src.length ≤ blocks.flatten.length := by
  induction h with
  | nil => simp
  | @cons a bs src blocks hhead htail ih =>
    have hn : 0 < bs.length := by
      rcases hhead with hb | ⟨b, rfl, _⟩
      · omega
      · simp
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- All context-dependent proper transitions need only admit local ranked
    blocks, and all blocks must be charged without reuse. -/
def RankedTransition {A : Type*} (rank : A → ℕ) (src target : List A) : Prop :=
  ∃ blocks : List (List A),
    List.Forall₂ (RankedBlock rank) src blocks ∧ List.Subperm blocks.flatten target

theorem ranked_transition_length_ge {A : Type*} (rank : A → ℕ) {src target : List A}
    (h : RankedTransition rank src target) : src.length ≤ target.length := by
  obtain ⟨blocks, hb, hc⟩ := h
  exact (ranked_blocks_length_ge rank hb).trans (subperm_length_bound hc)

/-- This assembles disjoint local occurrence tags into a transition
    certificate. The tag-to-label map may identify distinct sheets. -/
theorem ranked_transition_from_tags {T A : Type*} (rank : A → ℕ)
    (label : T → A) (src : List A) (blocks : List (List T)) (actual : List T)
    (hb : List.Forall₂ (RankedBlock rank) src (blocks.map (List.map label)))
    (hd : blocks.flatten.Nodup) (hi : ∀ t ∈ blocks.flatten, t ∈ actual) :
    RankedTransition rank src (actual.map label) := by
  refine ⟨blocks.map (List.map label), hb, ?_⟩
  have he : (blocks.map (List.map label)).flatten = blocks.flatten.map label := by
    induction blocks with
    | nil => rfl
    | cons b bs ih => simp [ih]
  rw [he]
  exact tagged_occurrences_subperm label blocks.flatten actual hd hi

theorem ranked_transition_gain {A : Type*} (R : ℕ) (rank : A → ℕ)
    (hr : ∀ a, rank a ≤ R) {src target : List A}
    (h : RankedTransition rank src target) :
    rankMass R rank src + src.length ≤ rankMass R rank target := by
  obtain ⟨blocks, hb, hc⟩ := h
  exact ranked_blocks_target_gain R rank hr hb hc

/-- The rank mass increases by at least one per proper time step. This
    holds for arbitrary context-dependent local witnesses, without a
    globally deterministic atom-word substitution. -/
theorem ranked_orbit_gain {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (R : ℕ) (rank : A → ℕ)
    (hr : ∀ a, rank a ≤ R)
    (hback : ∀ x, P (f x) → P x)
    (hpositive : ∀ x, P x → 0 < (trace x).length)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (n : ℕ) (x : S) (hp : P (orbit f n x)) :
    rankMass R rank (trace x) + n ≤ rankMass R rank (trace (orbit f n x)) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    change P (f (orbit f n x)) at hp
    change rankMass R rank (trace x) + (n + 1) ≤
      rankMass R rank (trace (f (orbit f n x)))
    have hprev := hback _ hp
    have hg := ranked_transition_gain R rank hr (hlocal _ hp)
    have hn := hpositive _ hprev
    have hm := ih hprev
    omega

theorem no_period_from_ranked_transitions {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (R : ℕ) (rank : A → ℕ)
    (hr : ∀ a, rank a ≤ R)
    (hback : ∀ x, P (f x) → P x)
    (hpositive : ∀ x, P x → 0 < (trace x).length)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (x : S) (hx : P x) (q : ℕ) (hq : 0 < q) : orbit f q x ≠ x := by
  intro he
  have hp : P (orbit f q x) := by rw [he]; exact hx
  have hg := ranked_orbit_gain f P trace R rank hr hback hpositive hlocal q x hp
  rw [he] at hg
  omega

/-- Explicit finite stopping bound for context-dependent ranked images.
    The initial rank mass can be subtracted from the capacity. -/
theorem saturation_from_ranked_transitions {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (R : ℕ) (rank : A → ℕ)
    (hr : ∀ a, rank a ≤ R)
    (hback : ∀ x, P (f x) → P x)
    (hpositive : ∀ x, P x → 0 < (trace x).length)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (M : ℕ) (hbound : ∀ x, P x → (trace x).length ≤ M)
    (x : S) (n : ℕ) (hexcess : (2 * R + 1) * M < rankMass R rank (trace x) + n) :
    ¬ P (orbit f n x) := by
  intro hp
  have hg := ranked_orbit_gain f P trace R rank hr hback hpositive hlocal n x hp
  have hcap := (rankMass_bounds R rank (trace (orbit f n x))).2
  have hm := Nat.mul_le_mul_left (2 * R + 1) (hbound _ hp)
  exact (not_lt_of_ge (hg.trans (hcap.trans hm))) hexcess

/-- With the native run identity and containment supplied, local ranked
    blocks discharge both nonperiodicity and monotone length in the
    variable-time critical visit theorem. -/
theorem ranked_properRun_chain_bound {S A : Type*} {M : ℕ}
    (f : S → S) (P : S → Prop) (run : S → ProperRun M) (trace : S → List A)
    (R : ℕ) (rank : A → ℕ) (hr : ∀ a, rank a ≤ R)
    (hback : ∀ x, P (f x) → P x)
    (hlenTrace : ∀ x, P x → (trace x).length = (run x).length)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (hinjective : ∀ a b, P a → P b → run a = run b → a = b)
    (x : ℕ → S) (d : ℕ → ℕ) (n r K : ℕ)
    (hp : ∀ i < n, P (x i))
    (hlen : ∀ i < n, (run (x i)).length ≤ K)
    (hmeet : ∀ i < n, Meets (run (x i)).start (run (x i)).length r)
    (hpos : ∀ i, i + 1 < n → 0 < d i)
    (hcontain : ∀ i, i + 1 < n →
      P (orbit f (d i) (x i)) ∧
      Contained (run (orbit f (d i) (x i))) (run (x (i + 1)))) :
    n ≤ slotCount r K := by
  have hpositive : ∀ y, P y → 0 < (trace y).length := by
    intro y hy
    rw [hlenTrace y hy]
    exact (run y).positive
  have hstep : ∀ y, P (f y) → (run y).length ≤ (run (f y)).length := by
    intro y hy
    have hh := ranked_transition_length_ge rank (hlocal y hy)
    rw [hlenTrace y (hback y hy), hlenTrace (f y) hy] at hh
    exact hh
  exact properRun_chain_bound f P run hback hstep
    (no_period_from_ranked_transitions f P trace R rank hr hback hpositive hlocal)
    hinjective x d n r K hp hlen hmeet hpos hcontain


/-! ## Deriving the rank from the edge/vertex mechanism

Only unary blocks require a rank certificate. For edge atoms, the number
of strictly heavier atoms decreases with a strictly increasing edge
score. For vertex atoms, the remaining time to the mandatory birth
phase decreases with each unary vertex step. A transition from vertex
to edge is also a rank descent. This is a finite reduction of the
edge/vertex requirements, not a construction of the native prime ends.
-/

noncomputable def higherScoreRank {A : Type*} [Fintype A]
    (score : A → ℝ) (a : A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b => score a < score b)).card

theorem higherScoreRank_le_card {A : Type*} [Fintype A]
    (score : A → ℝ) (a : A) : higherScoreRank score a ≤ Fintype.card A := by
  classical
  unfold higherScoreRank
  exact (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ

theorem higherScoreRank_strict {A : Type*} [Fintype A]
    (score : A → ℝ) {a b : A} (h : score a < score b) :
    higherScoreRank score b < higherScoreRank score a := by
  classical
  unfold higherScoreRank
  apply Finset.card_lt_card
  have hs : (Finset.univ.filter (fun c : A => score b < score c)) ⊆
      Finset.univ.filter (fun c : A => score a < score c) := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hc).2⟩
  apply (Finset.ssubset_iff_of_subset hs).mpr
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
    fun hb => (lt_irrefl _) (Finset.mem_filter.mp hb).2⟩

/-- Remaining time to a vertex birth event strictly decreases at every
    unary vertex step prior to that event, including modular wraparound. -/
theorem phase_distance_decreases {p : ℕ} (hp : 0 < p)
    (event phase : ZMod p) (h : phase ≠ event) :
    (event - (phase + 1)).val < (event - phase).val := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hpos : 0 < (event - phase).val := by
    by_contra hn
    have hz : (event - phase).val = 0 := by omega
    exact h (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)).symm
  have hcast : (((event - phase).val - 1 : ℕ) : ZMod p) =
      event - (phase + 1) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  have hv := congrArg (fun z : ZMod p => z.val) hcast
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by
    have hb := ZMod.val_lt (event - phase)
    omega)] at hv
  omega

/-- A finite common rank exists for any allowed unary relation satisfying
    the edge-score and vertex-phase criteria. Branching blocks impose no
    restrictions on their individual child ranks. -/
theorem edge_vertex_unary_rank {A : Type*} [Fintype A] {p : ℕ} (hp : 0 < p)
    (edge : A → Prop) (score : A → ℝ) (phase : A → ZMod p) (event : ZMod p)
    (unary : A → A → Prop)
    (hedge : ∀ a b, unary a b → edge a → edge b ∧ score a < score b)
    (hvertex : ∀ a b, unary a b → ¬ edge a → ¬ edge b →
      phase a ≠ event ∧ phase b = phase a + 1) :
    ∃ rank : A → ℕ, (∀ a, rank a ≤ Fintype.card A + p) ∧
      (∀ a b, unary a b → rank b < rank a) := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let rank : A → ℕ := fun a =>
    if edge a then higherScoreRank score a
    else Fintype.card A + 1 + (event - phase a).val
  refine ⟨rank, ?_, ?_⟩
  · intro a
    by_cases ha : edge a
    · simp only [rank, if_pos ha]
      have hcard := higherScoreRank_le_card score a
      omega
    · simp only [rank, if_neg ha]
      have hd := ZMod.val_lt (event - phase a)
      omega
  · intro a b hab
    by_cases ha : edge a
    · obtain ⟨hb, hs⟩ := hedge a b hab ha
      simpa only [rank, if_pos ha, if_pos hb] using higherScoreRank_strict score hs
    · by_cases hb : edge b
      · simp only [rank, if_neg ha, if_pos hb]
        have hcard := higherScoreRank_le_card score b
        omega
      · obtain ⟨hne, heq⟩ := hvertex a b hab ha hb
        simp only [rank, if_neg ha, if_neg hb, heq]
        have hd := phase_distance_decreases hp event (phase a) hne
        omega

/-- The native-facing local certificate separates branching from unary
    transitions. In the latter case only the specified unary relation is
    required; it need not be functional. -/
def UnaryOrBranch {A : Type*} (unary : A → A → Prop) (a : A) (bs : List A) : Prop :=
  2 ≤ bs.length ∨ ∃ b, bs = [b] ∧ unary a b

theorem unary_blocks_ranked {A : Type*} (unary : A → A → Prop) (rank : A → ℕ)
    (h : ∀ a b, unary a b → rank b < rank a) {src : List A} {blocks : List (List A)}
    (hb : List.Forall₂ (UnaryOrBranch unary) src blocks) :
    List.Forall₂ (RankedBlock rank) src blocks := by
  induction hb with
  | nil => exact List.Forall₂.nil
  | @cons a bs src blocks hhead htail ih =>
    apply List.Forall₂.cons _ ih
    rcases hhead with hh | ⟨b, he, hu⟩
    · exact Or.inl hh
    · exact Or.inr ⟨b, he, h a b hu⟩

/-! ## Sharp branching deadline under context dependence

For a remaining horizon d, assign weight two to atoms of rank < d,
and weight one to all other atoms. A legal local block has child
deadline mass at d at least its parent's mass at d+1. Iterating this
one-step inequality backwards from the final time proves actual length
doubling within R+1 steps without selecting an atom genealogy.
-/

def deadlineWeight {A : Type*} (rank : A → ℕ) (d : ℕ) (a : A) : ℕ :=
  if rank a < d then 2 else 1

def deadlineMass {A : Type*} (rank : A → ℕ) (d : ℕ) (w : List A) : ℕ :=
  (w.map (deadlineWeight rank d)).sum

theorem deadlineMass_append {A : Type*} (rank : A → ℕ) (d : ℕ) (u v : List A) :
    deadlineMass rank d (u ++ v) = deadlineMass rank d u + deadlineMass rank d v := by
  simp [deadlineMass]

theorem deadlineMass_subperm {A : Type*} (rank : A → ℕ) (d : ℕ) {u v : List A}
    (h : List.Subperm u v) : deadlineMass rank d u ≤ deadlineMass rank d v := by
  obtain ⟨w, hperm, hsub⟩ := List.subperm_iff.mp h
  obtain ⟨extra, hextra⟩ := hsub.exists_perm_append
  have he1 : deadlineMass rank d w = deadlineMass rank d v :=
    (hperm.map (deadlineWeight rank d)).sum_nat
  have he2 : deadlineMass rank d w = deadlineMass rank d (u ++ extra) :=
    (hextra.map (deadlineWeight rank d)).sum_nat
  rw [deadlineMass_append] at he2
  omega

theorem deadlineMass_ge_length {A : Type*} (rank : A → ℕ) (d : ℕ) (w : List A) :
    w.length ≤ deadlineMass rank d w := by
  induction w with
  | nil => simp [deadlineMass]
  | cons a w ih =>
    have ha : 1 ≤ deadlineWeight rank d a := by
      unfold deadlineWeight
      split <;> omega
    simp only [deadlineMass, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem deadlineMass_zero {A : Type*} (rank : A → ℕ) (w : List A) :
    deadlineMass rank 0 w = w.length := by
  induction w with
  | nil => simp [deadlineMass]
  | cons a w ih =>
    change deadlineWeight rank 0 a + deadlineMass rank 0 w = w.length + 1
    simp [deadlineWeight, ih, Nat.add_comm]

theorem deadlineMass_full {A : Type*} (rank : A → ℕ) (R : ℕ)
    (hr : ∀ a, rank a ≤ R) (w : List A) :
    deadlineMass rank (R + 1) w = 2 * w.length := by
  induction w with
  | nil => simp [deadlineMass]
  | cons a w ih =>
    change deadlineWeight rank (R + 1) a + deadlineMass rank (R + 1) w =
      2 * (w.length + 1)
    have ha : rank a < R + 1 := by have hh := hr a; omega
    rw [ih]
    simp only [deadlineWeight, if_pos ha]
    omega

theorem deadline_block_gain {A : Type*} (rank : A → ℕ) (d : ℕ)
    (a : A) (bs : List A) (h : RankedBlock rank a bs) :
    deadlineWeight rank (d + 1) a ≤ deadlineMass rank d bs := by
  rcases h with hb | ⟨b, rfl, hs⟩
  · have hm := deadlineMass_ge_length rank d bs
    have ha : deadlineWeight rank (d + 1) a ≤ 2 := by
      unfold deadlineWeight
      split <;> omega
    omega
  · simp only [deadlineMass, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    unfold deadlineWeight
    split <;> split <;> omega

theorem deadline_blocks_gain {A : Type*} (rank : A → ℕ) (d : ℕ)
    {src : List A} {blocks : List (List A)}
    (h : List.Forall₂ (RankedBlock rank) src blocks) :
    deadlineMass rank (d + 1) src ≤ deadlineMass rank d blocks.flatten := by
  induction h with
  | nil => simp [deadlineMass]
  | @cons a bs src blocks hhead htail ih =>
    have ha := deadline_block_gain rank d a bs hhead
    rw [List.flatten_cons, deadlineMass_append]
    change deadlineWeight rank (d + 1) a + deadlineMass rank (d + 1) src ≤ _
    omega

theorem deadline_transition_gain {A : Type*} (rank : A → ℕ) (d : ℕ)
    {src target : List A} (h : RankedTransition rank src target) :
    deadlineMass rank (d + 1) src ≤ deadlineMass rank d target := by
  obtain ⟨blocks, hb, hc⟩ := h
  exact (deadline_blocks_gain rank d hb).trans (deadlineMass_subperm rank d hc)

theorem deadline_orbit_gain {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (rank : A → ℕ)
    (hback : ∀ x, P (f x) → P x)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (n d : ℕ) (x : S) (hp : P (orbit f n x)) :
    deadlineMass rank (d + n) (trace x) ≤ deadlineMass rank d (trace (orbit f n x)) := by
  induction n generalizing d with
  | zero => simp [orbit]
  | succ n ih =>
    change P (f (orbit f n x)) at hp
    change deadlineMass rank (d + (n + 1)) (trace x) ≤
      deadlineMass rank d (trace (f (orbit f n x)))
    rw [show d + (n + 1) = (d + 1) + n by omega]
    exact (ih (d + 1) (hback _ hp)).trans (deadline_transition_gain rank d (hlocal _ hp))

/-- Every proper trace doubles in at most R+1 iterations, even with
    context-dependent blocks, births and arbitrary ordering. -/
theorem ranked_length_doubles {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (R : ℕ) (rank : A → ℕ) (hr : ∀ a, rank a ≤ R)
    (hback : ∀ x, P (f x) → P x)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (x : S) (hp : P (orbit f (R + 1) x)) :
    2 * (trace x).length ≤ (trace (orbit f (R + 1) x)).length := by
  have hg := deadline_orbit_gain f P trace rank hback hlocal (R + 1) 0 x hp
  rw [Nat.zero_add, deadlineMass_full rank R hr, deadlineMass_zero] at hg
  exact hg

theorem ranked_length_doubles_iterated {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (R : ℕ) (rank : A → ℕ) (hr : ∀ a, rank a ≤ R)
    (hback : ∀ x, P (f x) → P x)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (q : ℕ) (x : S) (hp : P (orbit f (q * (R + 1)) x)) :
    2^q * (trace x).length ≤ (trace (orbit f (q * (R + 1)) x)).length := by
  induction q with
  | zero => simp [orbit]
  | succ q ih =>
    rw [Nat.succ_mul, orbit_add] at hp ⊢
    have hprev := orbit_proper_backward f P hback (R + 1)
      (orbit f (q * (R + 1)) x) hp
    have hg := ranked_length_doubles f P trace R rank hr hback hlocal
      (orbit f (q * (R + 1)) x) hp
    rw [pow_succ]
    calc
      (2^q * 2) * (trace x).length = 2 * (2^q * (trace x).length) := by ac_rfl
      _ ≤ 2 * (trace (orbit f (q * (R + 1)) x)).length :=
        Nat.mul_le_mul_left _ (ih hprev)
      _ ≤ _ := hg

theorem ranked_exponential_saturation {S A : Type*} (f : S → S) (P : S → Prop)
    (trace : S → List A) (R : ℕ) (rank : A → ℕ) (hr : ∀ a, rank a ≤ R)
    (hback : ∀ x, P (f x) → P x)
    (hlocal : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)))
    (M : ℕ) (hbound : ∀ x, P x → (trace x).length ≤ M)
    (q : ℕ) (x : S) (hexcess : M < 2^q * (trace x).length) :
    ¬ P (orbit f (q * (R + 1)) x) := by
  intro hp
  exact (not_lt_of_ge
    ((ranked_length_doubles_iterated f P trace R rank hr hback hlocal q x hp).trans
      (hbound _ hp))) hexcess

/-- Combined finite result: derive the rank from unary edge/vertex
    conditions, then apply the sharp exponential stopping criterion.
    All local blocks are context-dependent, and all their occurrence
    claims must hold jointly in the actual proper target trace. -/
theorem edge_vertex_exponential_saturation {S A : Type*} [Fintype A] {p : ℕ}
    (hp : 0 < p) (edge : A → Prop) (score : A → ℝ)
    (phase : A → ZMod p) (event : ZMod p) (unary : A → A → Prop)
    (hedge : ∀ a b, unary a b → edge a → edge b ∧ score a < score b)
    (hvertex : ∀ a b, unary a b → ¬ edge a → ¬ edge b →
      phase a ≠ event ∧ phase b = phase a + 1)
    (f : S → S) (P : S → Prop) (trace : S → List A)
    (hback : ∀ x, P (f x) → P x)
    (hlocal : ∀ x, P (f x) → ∃ blocks : List (List A),
      List.Forall₂ (UnaryOrBranch unary) (trace x) blocks ∧
      List.Subperm blocks.flatten (trace (f x)))
    (M : ℕ) (hbound : ∀ x, P x → (trace x).length ≤ M)
    (q : ℕ) (x : S) (hexcess : M < 2^q * (trace x).length) :
    ¬ P (orbit f (q * (Fintype.card A + p + 1)) x) := by
  obtain ⟨rank, hr, hd⟩ := edge_vertex_unary_rank hp edge score phase event unary hedge hvertex
  have hl : ∀ x, P (f x) → RankedTransition rank (trace x) (trace (f x)) := by
    intro y hy
    obtain ⟨blocks, hb, hc⟩ := hlocal y hy
    exact ⟨blocks, unary_blocks_ranked unary rank hd hb, hc⟩
  exact ranked_exponential_saturation f P trace _ rank hr hback hl M hbound q x hexcess

end KKLMarkedContourGrowth
