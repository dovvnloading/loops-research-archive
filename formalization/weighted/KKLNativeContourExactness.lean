import Mathlib

/-!
# External exactness on a native nested contour

The physical realization is the nested-dendrite prime-end collapse in the
accompanying NOTE.md, not a postulated no-periodicity condition.

E is the external prime-end circle of K, B the contour of the complete
preimage T', and A the contour of T.  The two maps from E are collapse
maps for nested continua; q collapses T' to T, and g is the degree-two
boundary covering.  The source path argument gives containment in the
actual native action, so equality with a finite substitution is unnecessary.
-/

namespace LoopsFormal.KKLNativeContourExactness

open Set Function

/-- Topological exactness, in the form imported for the external circle
of a connected polynomial-like map. -/
def OpenExact {E : Type*} [TopologicalSpace E] (D : E → E) : Prop :=
  ∀ U : Set E, IsOpen U → U.Nonempty → ∃ n : ℕ, (D^[n]) '' U = univ

/-- Pushforward of the whole inverse image under the geometric collapse. -/
def contourImage {A B : Type*} (q g : B → A) (J : Set A) : Set A :=
  g '' (q ⁻¹' J)

/-- The two naturality identities transport a single exterior angle through
the source contour. No injectivity of the landing map is needed. -/
theorem exterior_angle_one_step {A B E : Type*}
    (R : E → A) (R' : E → B) (q g : B → A) (D : E → E)
    (hNest : ∀ x, q (R' x) = R x)
    (hDyn : ∀ x, g (R' x) = R (D x))
    (J : Set A) (x : E) (hx : R x ∈ J) :
    R (D x) ∈ contourImage q g J := by
  refine ⟨R' x, ?_, hDyn x⟩
  change q (R' x) ∈ J
  rwa [hNest x]

/-- A genuine exterior angle orbit is carried by any contour orbit
containing its native collapsed preimage at each step. -/
theorem exterior_angle_orbit {A B E : Type*}
    (R : E → A) (R' : E → B) (q g : B → A) (D : E → E)
    (hNest : ∀ x, q (R' x) = R x)
    (hDyn : ∀ x, g (R' x) = R (D x))
    (I : ℕ → Set A)
    (hStep : ∀ n, contourImage q g (I n) ⊆ I (n + 1))
    (x : E) (hx : R x ∈ I 0) (n : ℕ) :
    R ((D^[n]) x) ∈ I n := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hStep n (exterior_angle_one_step R R' q g D hNest hDyn
      (I n) ((D^[n]) x) ih)

/-- Exactness of the ambient Julia prime-end circle gives saturation of
the actual carrier contour.  The inverse image of an open carrier arc
is nonempty open, even when it consists of angles landing off T. -/
theorem contour_eventual_full {A B E : Type*}
    [TopologicalSpace A] [TopologicalSpace E]
    (R : E → A) (R' : E → B) (q g : B → A) (D : E → E)
    (hR : Continuous R) (hOnto : Surjective R)
    (hNest : ∀ x, q (R' x) = R x)
    (hDyn : ∀ x, g (R' x) = R (D x))
    (hExact : OpenExact D)
    (I : ℕ → Set A)
    (hOpen : IsOpen (I 0)) (hNonempty : (I 0).Nonempty)
    (hStep : ∀ n, contourImage q g (I n) ⊆ I (n + 1)) :
    ∃ n, I n = univ := by
  have hU : (R ⁻¹' I 0).Nonempty := by
    obtain ⟨a, ha⟩ := hNonempty
    obtain ⟨x, hx⟩ := hOnto a
    refine ⟨x, ?_⟩
    change R x ∈ I 0
    rwa [hx]
  obtain ⟨n, hn⟩ := hExact (R ⁻¹' I 0) (hR.isOpen_preimage _ hOpen) hU
  refine ⟨n, ?_⟩
  ext a
  simp only [mem_univ, iff_true]
  obtain ⟨v, hv⟩ := hOnto a
  have hmem : v ∈ (D^[n]) '' (R ⁻¹' I 0) := by rw [hn]; trivial
  obtain ⟨x, hx, he⟩ := hmem
  have h := exterior_angle_orbit R R' q g D hNest hDyn I hStep x hx n
  rwa [he, hv] at h

/-- The full contour is absorbing for every action containing the image
of the full inverse contour under the onto boundary covering. -/
theorem contour_full_absorbing {A B : Type*}
    (q g : B → A) (hCover : Surjective g)
    (I J : Set A) (hStep : contourImage q g I ⊆ J)
    (hI : I = univ) : J = univ := by
  ext a
  simp only [mem_univ, iff_true]
  apply hStep
  obtain ⟨y, hy⟩ := hCover a
  refine ⟨y, ?_, hy⟩
  change q y ∈ I
  rw [hI]
  trivial

/-- The dynamical conclusion of the new native exterior-collapse proof.
Unlike the earlier finite interval proof this does not assume
nonperiodicity of the interval action. -/
theorem native_no_periodic_contour {A B E : Type*}
    [TopologicalSpace A] [TopologicalSpace E]
    (R : E → A) (R' : E → B) (q g : B → A) (D : E → E)
    (hR : Continuous R) (hOnto : Surjective R) (hCover : Surjective g)
    (hNest : ∀ x, q (R' x) = R x)
    (hDyn : ∀ x, g (R' x) = R (D x))
    (hExact : OpenExact D)
    (Phi : Set A → Set A) (J : Set A)
    (hOpen : IsOpen J) (hNonempty : J.Nonempty) (hProper : J ≠ univ)
    (hStep : ∀ n, contourImage q g ((Phi^[n]) J) ⊆ ((Phi^[n+1]) J))
    (period : ℕ) (hPeriod : 0 < period) :
    (Phi^[period]) J ≠ J := by
  intro hp
  let I : ℕ → Set A := fun n => (Phi^[n]) J
  obtain ⟨n, hn⟩ := contour_eventual_full R R' q g D hR hOnto hNest hDyn
    hExact I (by simpa [I] using hOpen) (by simpa [I] using hNonempty) hStep
  have hAll : ∀ k : ℕ, I (n+k) = univ := by
    intro k
    induction k with
    | zero => simpa using hn
    | succ k ih =>
      exact contour_full_absorbing q g hCover (I (n+k)) (I (n+k+1))
        (hStep (n+k)) ih
  have hMultiple : ∀ k : ℕ, (Phi^[k*period]) J = J := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]
  have hLe : n ≤ (n+1)*period := by
    have h := Nat.mul_le_mul_left (n+1) (show 1 ≤ period by omega)
    exact Nat.le_trans (Nat.le_succ n) (by simpa using h)
  have hEnd := hAll ((n+1)*period-n)
  rw [show n+((n+1)*period-n) = (n+1)*period by omega] at hEnd
  change (Phi^[(n+1)*period]) J = univ at hEnd
  rw [hMultiple (n+1)] at hEnd
  exact hProper hEnd

end LoopsFormal.KKLNativeContourExactness
