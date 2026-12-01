import Mathlib

/-!
# Native physical stationary marked-component incidence

Statement pin only. The analytic data live in the complex plane.
See the contribution note for the exact source correspondence and the
remaining non-LC carrier identification boundary.
-/

namespace KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE

open Set Function Filter Topology
open Classical
noncomputable section

/-- A conformal disk in the plane, by a biholomorphic disk coordinate. -/
def IsConformalDisk (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∃ h : ℂ → ℂ,
    BijOn h (Metric.ball (0 : ℂ) 1) U ∧
    DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0

/-- A Jordan disk as the image of the unit disk by a plane homeomorphism. -/
def IsJordanDisk (U : Set ℂ) : Prop :=
  ∃ h : ℂ ≃ₜ ℂ, h '' Metric.ball (0 : ℂ) 1 = U

/-- Holomorphic proper degree two, with the single branch point.
Compact preimages are relative to the source disk. -/
def IsDoubleBranchedCover (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ MapsTo f U V ∧
  (∀ C : Set ℂ, IsCompact C → C ⊆ V → IsCompact (U ∩ f ⁻¹' C)) ∧
  ∃ c ∈ U, deriv f c = 0 ∧
    (∀ x ∈ U, deriv f x = 0 ↔ x = c) ∧
    (U ∩ f ⁻¹' {f c} = {c}) ∧
    ∀ y ∈ V, y ≠ f c →
      ∃ x₁ x₂ : ℂ, x₁ ≠ x₂ ∧ U ∩ f ⁻¹' {y} = {x₁, x₂}

/-- An actual quadratic-like map on relatively compact Jordan disks. -/
def IsQuadraticLike (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  IsJordanDisk U ∧ IsJordanDisk V ∧ IsCompact (closure U) ∧
  closure U ⊆ V ∧ IsDoubleBranchedCover f U V

/-- The nonescaping set; values of the total extension outside U play no role. -/
def filledJulia (f : ℂ → ℂ) (U : Set ℂ) : Set ℂ :=
  {z | ∀ n : ℕ, (f^[n]) z ∈ U}

/-- The actual embedded map f ∘ iota⁻¹ on the restriction image.
The inverse is chosen only on W where iota is a bijection. -/
def inducedMap (f iota : ℂ → ℂ) (W : Set ℂ) (z : ℂ) : ℂ :=
  if h : ∃ x ∈ W, iota x = z then f (Classical.choose h) else 0

/-- The actual pair (f, iota) between conformal disks, with an embedded
same-filled quadratic-like restriction g on A ⊂ B. K is defined by
nonescape for that restriction, not supplied as independent data. -/
def IsPsiQuadraticLike (f iota : ℂ → ℂ) (U V W A B : Set ℂ) : Prop :=
  let g := inducedMap f iota W
  IsConformalDisk U ∧ IsConformalDisk V ∧ IsDoubleBranchedCover f U V ∧
  MapsTo iota U V ∧ DifferentiableOn ℂ iota U ∧
  (∀ x ∈ U, deriv iota x ≠ 0) ∧
  IsOpen W ∧ W ⊆ U ∧ BijOn iota W A ∧
  IsQuadraticLike g A B ∧ B ⊆ V ∧
  IsCompact (filledJulia g A) ∧ IsConnected (filledJulia g A) ∧
  IsConnected (filledJulia g A)ᶜ ∧
  IsCompact (U ∩ f ⁻¹' filledJulia g A) ∧
  IsConnected (U ∩ f ⁻¹' filledJulia g A) ∧
  IsConnected (U ∩ f ⁻¹' filledJulia g A)ᶜ ∧
  U ∩ iota ⁻¹' filledJulia g A = U ∩ f ⁻¹' filledJulia g A ∧
  U ∩ f ⁻¹' filledJulia g A ⊆ W

/-- The unique critical point of the embedded quadratic-like restriction. -/
def criticalPoint (g : ℂ → ℂ) (A : Set ℂ) : ℂ :=
  if h : ∃ c ∈ A, deriv g c = 0 then Classical.choose h else 0

/-- The period-P return is the actual iterate, on disks on which all
intermediate iterates are defined, with connected critical filled set. -/
def IsRenormalizationReturn (g : ℂ → ℂ) (A B R S : Set ℂ) (P : ℕ) : Prop :=
  1 < P ∧ S ⊆ B ∧
  (∀ x ∈ R, ∀ j < P, (g^[j]) x ∈ A) ∧
  IsQuadraticLike (g^[P]) R S ∧
  IsConnected (filledJulia (g^[P]) R) ∧
  criticalPoint g A ∈ filledJulia (g^[P]) R

/-- The i-th small filled Julia set of the actual critical return. -/
def smallJulia (g : ℂ → ℂ) (R : Set ℂ) (P i : ℕ) : Set ℂ :=
  (g^[i]) '' filledJulia (g^[P]) R

/-- Union of the P actual small filled Julia sets. -/
def primitiveCycle (g : ℂ → ℂ) (R : Set ℂ) (P : ℕ) : Set ℂ :=
  ⋃ i : Fin P, smallJulia g R P i.val

/-- Primeness excludes every shorter quadratic-like renormalization;
primitivity is disjointness of all P physical phase continua. -/
def IsPrimePrimitiveReturn (g : ℂ → ℂ) (A B R S : Set ℂ) (P : ℕ) : Prop :=
  IsRenormalizationReturn g A B R S P ∧
  (∀ m : ℕ, 1 < m → m < P →
    ¬ ∃ R' S' : Set ℂ, IsRenormalizationReturn g A B R' S' m) ∧
  ∀ i j : Fin P, i ≠ j → Disjoint (smallJulia g R P i.val) (smallJulia g R P j.val)

/-- Every periodic point in the actual filled set has repelling multiplier. -/
def PeriodicallyRepelling (g : ℂ → ℂ) (A : Set ℂ) : Prop :=
  ∀ z ∈ filledJulia g A, ∀ n : ℕ, 0 < n → (g^[n]) z = z →
    1 < ‖deriv (g^[n]) z‖

/-- The disconnecting fixed point alpha_F of the filled continuum. -/
def alphaFixedPoint (g : ℂ → ℂ) (A : Set ℂ) : ℂ :=
  if h : ∃ z ∈ filledJulia g A, g z = z ∧
    ¬ IsConnected (filledJulia g A \ {z})
  then Classical.choose h else 0

/-- Actual punctured-filled-set component containing the j-th critical orbit point.
Under rotation 1/q these are precisely the source's labelled limbs, j < q. -/
def limb (g : ℂ → ℂ) (A : Set ℂ) (j : ℕ) : Set ℂ :=
  connectedComponentIn (filledJulia g A \ {alphaFixedPoint g A}) ((g^[j]) (criticalPoint g A))

/-- An actual conformal exterior coordinate of the full planar continuum,
with infinity mapped to infinity. Rotations of the coordinate are harmless. -/
def IsExteriorChart (K : Set ℂ) (h : ℂ → ℂ) : Prop :=
  BijOn h {z : ℂ | 1 < ‖z‖} Kᶜ ∧
  DifferentiableOn ℂ h {z : ℂ | 1 < ‖z‖} ∧
  (∀ z : ℂ, 1 < ‖z‖ → deriv h z ≠ 0) ∧
  ∀ r : ℝ, ∃ s : ℝ, ∀ z : ℂ, s < ‖z‖ → r < ‖h z‖

/-- Unit direction parametrized in turns. -/
def angleDirection (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- The physical ray of the exterior coordinate. -/
def externalRay (h : ℂ → ℂ) (t : ℝ) : Set ℂ :=
  h '' {z : ℂ | ∃ r : ℝ, 1 < r ∧ z = (r : ℂ) * angleDirection t}

/-- The ray has exactly the indicated point in its boundary accumulation set. -/
def RayLandsAt (K : Set ℂ) (h : ℂ → ℂ) (t : ℝ) (x : ℂ) : Prop :=
  closure (externalRay h t) ∩ K = {x}

/-- The closure of the physical exterior sector between two ordered rays. -/
def closedSector (h : ℂ → ℂ) (a b : ℝ) : Set ℂ :=
  closure (h '' {z : ℂ | ∃ r t : ℝ,
    1 < r ∧ a < t ∧ t < b ∧ z = (r : ℂ) * angleDirection t})

/-- The q actual limbs are in positive circular order, starting at the
critical limb. The noncritical limbs are advanced by one. The rays
at alpha witness circular order, rather than labelling an arbitrary cycle. -/
def IsRotationOne (g : ℂ → ℂ) (A : Set ℂ) (q : ℕ) : Prop :=
  2 ≤ q ∧
  alphaFixedPoint g A ∈ filledJulia g A ∧
  g (alphaFixedPoint g A) = alphaFixedPoint g A ∧
  ¬ IsConnected (filledJulia g A \ {alphaFixedPoint g A}) ∧
  (∀ j < q, (limb g A j).Nonempty) ∧
  (∀ i j : Fin q, i ≠ j → Disjoint (limb g A i.val) (limb g A j.val)) ∧
  (⋃ j : Fin q, limb g A j.val) = filledJulia g A \ {alphaFixedPoint g A} ∧
  g '' limb g A 0 = filledJulia g A ∧
  (∀ j : ℕ, 0 < j → j < q →
    BijOn g (limb g A j) (limb g A ((j + 1) % q))) ∧
  ∃ h : ℂ → ℂ, IsExteriorChart (filledJulia g A) h ∧
    ∃ a : ℕ → ℝ, a q = a 0 + 1 ∧
      (∀ j < q, a j < a (j + 1)) ∧
      (∀ j < q, RayLandsAt (filledJulia g A) h (a j) (alphaFixedPoint g A)) ∧
      ∀ j < q, limb g A j ⊆ closedSector h (a j) (a (j + 1))

/-- All three conditions of KKL's parabolic b-boundedness in the
rotation-1/q category. Signed limb indices are read modulo q. -/
def IsParabolicallyBounded (g : ℂ → ℂ) (A R : Set ℂ) (P b q : ℕ) : Prop :=
  1 ≤ b ∧ IsRotationOne g A q ∧
  (∀ j < q, ({i : ℕ | i < P ∧ smallJulia g R P i ⊆ limb g A j}).ncard ≤ b) ∧
  ∀ i < P, smallJulia g R P i ⊆ limb g A 0 →
    g '' smallJulia g R P i ⊆
      ⋃ j ∈ {j : ℕ | j < q ∧ (j ≤ b ∨ q - j ≤ b)}, limb g A j

/-- A periodic or preperiodic point of the induced physical dynamics. -/
def HasFiniteOrbit (g : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ m n : ℕ, m < n ∧ (g^[m]) z = (g^[n]) z

/-- Concrete separation by two exterior rays landing together at a
finite-orbit point. This uses actual plane components, not a supplied
equivalence relation. See NOTE for the non-LC identification boundary. -/
def RayCutSeparates (g : ℂ → ℂ) (K : Set ℂ) (x y : ℂ) : Prop :=
  ∃ (h : ℂ → ℂ) (a b : ℝ) (p : ℂ),
    IsExteriorChart K h ∧ 0 ≤ a ∧ a < b ∧ b < 1 ∧ p ∈ K ∧
    HasFiniteOrbit g p ∧ RayLandsAt K h a p ∧ RayLandsAt K h b p ∧
    let cut := externalRay h a ∪ externalRay h b ∪ {p}
    x ∉ cut ∧ y ∉ cut ∧ y ∉ connectedComponentIn cutᶜ x

/-- The least physical compact carrier S of the actual small Julia cycle.
See the 2026-11-26 predecessor-lift audit, Lemma 2.2. -/
def leastPhysicalCarrier (g : ℂ → ℂ) (A R : Set ℂ) (P : ℕ) : Set ℂ :=
  ⋂₀ {T : Set ℂ | IsCompact T ∧ IsConnected T ∧
    primitiveCycle g R P ⊆ T ∧ T ⊆ filledJulia g A}

/-- The least connected physical hull in the LC case. In the non-LC
case use an intrinsic saturated-hull construction from actual ray cuts.
The source identification of this latter construction with KKL's
particular lifted Hubbard continuum is NOT established (see NOTE). -/
def HubbardCarrierCandidate (g : ℂ → ℂ) (A R : Set ℂ) (P : ℕ) : Set ℂ :=
  let K := filledJulia g A
  let C := primitiveCycle g R P
  if LocallyConnectedSpace K then
    ⋂₀ {T : Set ℂ | IsConnected T ∧ C ⊆ T ∧ T ⊆ K}
  else
    ⋂₀ {T : Set ℂ | IsCompact T ∧ IsConnected T ∧ C ⊆ T ∧ T ⊆ K ∧
      ∀ x ∈ T, ∀ y ∈ K, ¬ RayCutSeparates g K x y → y ∈ T}

/-- Q_0 is the critical return set. Each next Q is its entire inverse
in the critical limb, which is the source's univalent inverse branch. -/
def selectedSmallJulia (g : ℂ → ℂ) (A R : Set ℂ) (P : ℕ) : ℕ → Set ℂ
  | 0 => smallJulia g R P 0
  | n + 1 => limb g A 0 ∩ g ⁻¹' selectedSmallJulia g A R P n

/-- L_0^0 is the critical-limb part of the carrier. At every positive
depth take the whole component of the full filled-set inverse that
contains Q_n. The union over its points is the unique such component
when the proved canonical-selection lemma applies. -/
def selectedPredecessor (g : ℂ → ℂ) (A R : Set ℂ) (P : ℕ) : ℕ → Set ℂ
  | 0 => HubbardCarrierCandidate g A R P ∩ limb g A 0
  | n + 1 =>
    ⋃ x ∈ selectedSmallJulia g A R P (n + 1),
      connectedComponentIn
        (filledJulia g A ∩ g ⁻¹' selectedPredecessor g A R P n) x

/-- The depth-b physical contact implication. No LC, model-lift or
full-preimage hypothesis. The non-LC carrier definition still needs the
source identification disclosed in the contribution note. -/
def Statement : Prop :=
  ∀ (f iota : ℂ → ℂ) (U V W A B R S : Set ℂ) (P b q : ℕ),
    let g := inducedMap f iota W
    IsPsiQuadraticLike f iota U V W A B →
    IsPrimePrimitiveReturn g A B R S P →
    PeriodicallyRepelling g A →
    IsParabolicallyBounded g A R P b q →
    b < q →
    (selectedPredecessor g A R P b ∩ HubbardCarrierCandidate g A R P).Nonempty →
    ∃ i : Fin P, (smallJulia g R P i.val ∩ selectedPredecessor g A R P b).Nonempty

/-- Definitional unfolding only; no incidence theorem is proved. -/
theorem statement_def : Statement ↔
  ∀ (f iota : ℂ → ℂ) (U V W A B R S : Set ℂ) (P b q : ℕ),
    let g := inducedMap f iota W
    IsPsiQuadraticLike f iota U V W A B →
    IsPrimePrimitiveReturn g A B R S P →
    PeriodicallyRepelling g A →
    IsParabolicallyBounded g A R P b q →
    b < q →
    (selectedPredecessor g A R P b ∩ HubbardCarrierCandidate g A R P).Nonempty →
    ∃ i : Fin P, (smallJulia g R P i.val ∩ selectedPredecessor g A R P b).Nonempty := Iff.rfl

end
end KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE
