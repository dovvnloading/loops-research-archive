import Mathlib

/-!
# Fiber-local maximality for the canonical contour path test

The new input is locality of the *whole relative-winding support* of
each unique proper restriction, not locality of its two endpoints alone.
For canonical localizations the written proof derives this using the
exterior covering's infinite multiplicity and the two collapsed angular
coordinates in the saturated Kiwi model.  The tests below are indexed by
actual singleton restrictions, not by arbitrary pairs of marked atoms.

The formal result proves lower containment for every inclusion-maximal
admissible set, without assuming greatestness, connectedness, marking
refinement, exact pullback equality, or a monotone choice of maximal sets.
The geometric covering square and eventual model saturation are from the
November 24 archive.
-/

namespace LoopsFormal.KKLNonLCFiberLocalMaximality

open Set

variable {A B A₀ B₀ W : Type*}

/-- The actual singleton path test, represented by the projected closed
interval between the lifted endpoints of each of its two proper paths.
The geometry in NOTE.md proves that subordination is equivalent to
containment of this support, including winding and coincident endpoints. -/
def Admissible (source : W → Set B) (target : W → Set A)
    (X : Set A) (Y : Set B) : Prop :=
  ∀ w, source w ⊆ Y → target w ⊆ X

/-- Inclusion-maximal, not greatest. -/
def MaximalAdmissible (source : W → Set B) (target : W → Set A)
    (X : Set A) (Y : Set B) : Prop :=
  Admissible source target X Y ∧
    ∀ Z, Admissible source target X Z → Y ⊆ Z → Z ⊆ Y

/-- Both lifted support intervals stay in their respective model-access
fibers, and the source host maps to the target host by the nested
dendrite collapse. -/
def FiberLocal (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀) : Prop :=
  ∀ w, ∃ b : B₀, source w ⊆ mB ⁻¹' ({b} : Set B₀) ∧
    target w ⊆ mA ⁻¹' ({r b} : Set A₀)

/-- Equal lifted endpoint values force equality on the entire lifted
segment, with either orientation of the proper path. -/
theorem monotone_equal_on_span (f : ℝ → ℝ) (hf : Monotone f)
    (u v : ℝ) (he : f u = f v) (t : ℝ)
    (ht : t ∈ Set.Icc (min u v) (max u v)) : f t = f u := by
  by_cases h : u ≤ v
  · have htu : u ≤ t := by simpa only [min_eq_left h] using ht.1
    have htv : t ≤ v := by simpa only [max_eq_right h] using ht.2
    have h₁ := hf htu
    have h₂ := hf htv
    rw [← he] at h₂
    exact le_antisymm h₂ h₁
  · have h' : v ≤ u := le_of_lt (lt_of_not_ge h)
    have htv : v ≤ t := by simpa only [min_eq_right h'] using ht.1
    have htu : t ≤ u := by simpa only [max_eq_left h'] using ht.2
    have h₁ := hf htv
    have h₂ := hf htu
    rw [← he] at h₁
    exact le_antisymm h₂ h₁

/-- The projected winding-sensitive support lies in a single model
access fiber, not just its two endpoint accesses. -/
theorem projected_span_in_fiber {C D : Type*}
    (m : C → D) (proj : ℝ → C) (proj₀ : ℝ → D)
    (F : ℝ → ℝ) (hMon : Monotone F)
    (hLift : ∀ t, m (proj t) = proj₀ (F t))
    (u v : ℝ) (hEnd : F u = F v) (b : D)
    (hb : proj₀ (F u) = b) :
    proj '' Set.Icc (min u v) (max u v) ⊆ m ⁻¹' ({b} : Set D) := by
  rintro _ ⟨t, ht, rfl⟩
  change m (proj t) = b
  rw [hLift t, monotone_equal_on_span F hMon u v hEnd t ht, hb]

/-- The exact admissibility predicate decomposes into its separate
physical model-access fibers. This does not assert that maximal sets
must be unions of entire fibers. -/
theorem admissible_iff_fiberwise
    (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀)
    (hLocal : FiberLocal source target mA mB r)
    (X : Set A) (Y : Set B) :
    Admissible source target X Y ↔
      ∀ b : B₀, Admissible source target X (Y ∩ mB ⁻¹' ({b} : Set B₀)) := by
  constructor
  · intro h b w hw
    exact h w (fun x hx => (hw hx).1)
  · intro h w hw
    obtain ⟨b, hs, _⟩ := hLocal w
    exact h b w (fun x hx => ⟨hw hx, hs hx⟩)

/-- A complete good model block can be adjoined to *any* admissible set,
not just to the geometric candidate or to a connected interval.
This is the missing implication from admissibility to lower comparison
when the printed definition uses inclusion-maximality. -/
theorem safe_block_union
    (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀)
    (hLocal : FiberLocal source target mA mB r)
    (S : Set A₀) (X : Set A) (Y : Set B)
    (hX : mA ⁻¹' S ⊆ X) (hY : Admissible source target X Y) :
    Admissible source target X (Y ∪ mB ⁻¹' (r ⁻¹' S)) := by
  intro w hw
  obtain ⟨b, hs, ht⟩ := hLocal w
  by_cases hb : r b ∈ S
  · intro a ha
    apply hX
    have he : mA a = r b := ht ha
    change mA a ∈ S
    rw [he]
    exact hb
  · apply hY w
    intro x hx
    rcases hw hx with hy | hblock
    · exact hy
    · exfalso
      apply hb
      have he : mB x = b := hs hx
      change r (mB x) ∈ S at hblock
      rwa [he] at hblock

/-- Every maximal pullback contains the geometric model block, even if
extra nongeometric points are present and a greatest pullback does not
exist. Neither monotonicity of the chosen maximal sets nor their
connectedness is a premise. -/
theorem every_maximal_contains_block
    (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀)
    (hLocal : FiberLocal source target mA mB r)
    (S : Set A₀) (X : Set A) (Y : Set B)
    (hX : mA ⁻¹' S ⊆ X) (hY : MaximalAdmissible source target X Y) :
    mB ⁻¹' (r ⁻¹' S) ⊆ Y := by
  have h := hY.2 (Y ∪ mB ⁻¹' (r ⁻¹' S))
    (safe_block_union source target mA mB r hLocal S X Y hX hY.1)
    (fun _ hx => Or.inl hx)
  intro b hb
  exact h (Or.inr hb)

/-- A host outside the census of singleton tests is unconstrained:
every maximal admissible set contains its *entire* physical fiber,
independently of the target subset. -/
theorem untested_fibers_forced
    (source : W → Set B) (target : W → Set A)
    (mB : B → B₀) (E : Set B₀)
    (hHosts : ∀ w, ∃ b ∈ E, source w ⊆ mB ⁻¹' ({b} : Set B₀))
    (X : Set A) (Y : Set B)
    (hY : MaximalAdmissible source target X Y) :
    mB ⁻¹' Eᶜ ⊆ Y := by
  have hAdm : Admissible source target X (Y ∪ mB ⁻¹' Eᶜ) := by
    intro w hw
    obtain ⟨b, hb, hs⟩ := hHosts w
    apply hY.1 w
    intro x hx
    rcases hw hx with hy | hbad
    · exact hy
    · exfalso
      have he : mB x = b := hs hx
      have hn : mB x ∉ E := hbad
      exact hn (he.symm ▸ hb)
  have hMax := hY.2 _ hAdm (fun _ hx => Or.inl hx)
  intro x hx
  exact hMax (Or.inr hx)

/-- A single genuine physical access above an untested model host
outside the candidate block witnesses failure of exact factorization.
The note obtains such hosts by second countability of the model
dendrite and surjectivity of its nested contour collapse. -/
theorem geometric_block_ne_maximal
    (source : W → Set B) (target : W → Set A)
    (mB : B → B₀) (r : B₀ → A₀) (E : Set B₀)
    (hHosts : ∀ w, ∃ b ∈ E, source w ⊆ mB ⁻¹' ({b} : Set B₀))
    (S : Set A₀) (X : Set A) (Y : Set B)
    (hY : MaximalAdmissible source target X Y)
    (b : B₀) (hb : b ∉ E) (hrb : r b ∉ S)
    (x : B) (hx : mB x = b) :
    x ∈ Y ∧ x ∉ mB ⁻¹' (r ⁻¹' S) := by
  constructor
  · apply untested_fibers_forced source target mB E hHosts X Y hY
    change mB x ∉ E
    simpa only [hx] using hb
  · intro h
    change r (mB x) ∈ S at h
    exact hrb (by simpa only [hx] using h)

/-- All maximal pullbacks, even of disjoint marked atoms, share
every untested physical fiber. -/
theorem maximal_pullbacks_share_untested
    (source : W → Set B) (target : W → Set A)
    (mB : B → B₀) (E : Set B₀)
    (hHosts : ∀ w, ∃ b ∈ E, source w ⊆ mB ⁻¹' ({b} : Set B₀))
    (X₁ X₂ : Set A) (Y₁ Y₂ : Set B)
    (h₁ : MaximalAdmissible source target X₁ Y₁)
    (h₂ : MaximalAdmissible source target X₂ Y₂) :
    mB ⁻¹' Eᶜ ⊆ Y₁ ∩ Y₂ := by
  intro x hx
  exact ⟨untested_fibers_forced source target mB E hHosts X₁ Y₁ h₁ hx,
    untested_fibers_forced source target mB E hHosts X₂ Y₂ h₂ hx⟩

/-- The complete image equality for the model covering is the archived
equal-degree prime-end covering transport, not an asserted equality
for the immersion. Combining it with arbitrary maximality gives a
one-step lower comparison on the actual inner circles. -/
theorem every_maximal_push_contains_model
    (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀)
    (g : B → A) (g₀ : B₀ → A₀)
    (hLocal : FiberLocal source target mA mB r)
    (hCover : ∀ Z : Set B₀, g '' (mB ⁻¹' Z) = mA ⁻¹' (g₀ '' Z))
    (S : Set A₀) (X : Set A) (Y : Set B)
    (hX : mA ⁻¹' S ⊆ X) (hY : MaximalAdmissible source target X Y) :
    mA ⁻¹' (g₀ '' (r ⁻¹' S)) ⊆ g '' Y := by
  rw [← hCover (r ⁻¹' S)]
  exact Set.image_mono (every_maximal_contains_block source target mA mB r
    hLocal S X Y hX hY)

/-- Comparison is valid along *arbitrary choices* of maximal pullback
at each step, and even when intermediate actual sets are disconnected.
The actual step premise says precisely that the covering pushes the
chosen maximal pullback into the next actual state. -/
theorem arbitrary_maximal_orbit_contains_model
    (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀)
    (g : B → A) (g₀ : B₀ → A₀)
    (hLocal : FiberLocal source target mA mB r)
    (hCover : ∀ Z : Set B₀, g '' (mB ⁻¹' Z) = mA ⁻¹' (g₀ '' Z))
    (X : ℕ → Set A) (Y : ℕ → Set B) (I : ℕ → Set A₀)
    (hStart : mA ⁻¹' (I 0) ⊆ X 0)
    (hStep : ∀ n, MaximalAdmissible source target (X n) (Y n) ∧
      g '' (Y n) ⊆ X (n+1))
    (hModel : ∀ n, I (n+1) = g₀ '' (r ⁻¹' (I n))) :
    ∀ n, mA ⁻¹' (I n) ⊆ X n := by
  intro n
  induction n with
  | zero => exact hStart
  | succ n ih =>
    rw [hModel n]
    exact (every_maximal_push_contains_model source target mA mB r
      g g₀ hLocal hCover (I n) (X n) (Y n) ih (hStep n).1).trans (hStep n).2

/-- Once the archived model saturates, the actual inner contour must be
full at every sufficiently late step. No appeal to an outer circle,
vacuous full-boundary pullback, or global PF expansion is made. -/
theorem inner_saturation_of_maximal_orbit
    (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀)
    (g : B → A) (g₀ : B₀ → A₀)
    (hLocal : FiberLocal source target mA mB r)
    (hCover : ∀ Z : Set B₀, g '' (mB ⁻¹' Z) = mA ⁻¹' (g₀ '' Z))
    (X : ℕ → Set A) (Y : ℕ → Set B) (I : ℕ → Set A₀)
    (hStart : mA ⁻¹' (I 0) ⊆ X 0)
    (hStep : ∀ n, MaximalAdmissible source target (X n) (Y n) ∧
      g '' (Y n) ⊆ X (n+1))
    (hModel : ∀ n, I (n+1) = g₀ '' (r ⁻¹' (I n)))
    (hSaturation : ∃ N, ∀ n ≥ N, I n = univ) :
    ∃ N, ∀ n ≥ N, X n = univ := by
  obtain ⟨N, hN⟩ := hSaturation
  refine ⟨N, fun n hn => ?_⟩
  have h := arbitrary_maximal_orbit_contains_model source target mA mB r
    g g₀ hLocal hCover X Y I hStart hStep hModel n
  rw [hN n hn] at h
  ext a
  constructor
  · intro _
    exact Set.mem_univ a
  · intro _
    exact h (Set.mem_univ (mA a))

/-- In particular, even a periodic choice of maximal subsets cannot
produce a proper periodic inner interval. This uses only eventual
saturation of the *model*, not the sought physical no-return theorem. -/
theorem no_proper_periodic_maximal_orbit
    (source : W → Set B) (target : W → Set A)
    (mA : A → A₀) (mB : B → B₀) (r : B₀ → A₀)
    (g : B → A) (g₀ : B₀ → A₀)
    (hLocal : FiberLocal source target mA mB r)
    (hCover : ∀ Z : Set B₀, g '' (mB ⁻¹' Z) = mA ⁻¹' (g₀ '' Z))
    (X : ℕ → Set A) (Y : ℕ → Set B) (I : ℕ → Set A₀)
    (hStart : mA ⁻¹' (I 0) ⊆ X 0)
    (hStep : ∀ n, MaximalAdmissible source target (X n) (Y n) ∧
      g '' (Y n) ⊆ X (n+1))
    (hModel : ∀ n, I (n+1) = g₀ '' (r ⁻¹' (I n)))
    (hSaturation : ∃ N, ∀ n ≥ N, I n = univ)
    (period : ℕ) (hPositive : 0 < period)
    (hPeriodic : ∀ n, X (n + period) = X n) :
    X 0 = univ := by
  obtain ⟨N, hN⟩ := inner_saturation_of_maximal_orbit source target mA mB r
    g g₀ hLocal hCover X Y I hStart hStep hModel hSaturation
  have hMul : ∀ k : ℕ, X (k * period) = X 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, hPeriodic (k * period), ih]
  have hLe : N ≤ (N+1) * period := by
    have hh := Nat.mul_le_mul_left (N+1) (show 1 ≤ period by omega)
    exact Nat.le_trans (Nat.le_succ N) (by simpa using hh)
  exact (hMul (N+1)).symm.trans (hN _ hLe)

end LoopsFormal.KKLNonLCFiberLocalMaximality
