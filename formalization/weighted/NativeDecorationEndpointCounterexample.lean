import DecorationCriticalCycle
import Mathlib.Analysis.Normed.Group.AddCircle

/-! The closed selected pullbacks of the physical quadratic puzzle, and
failure of whole-trace cofinality on the constant left address.

## Ledger provenance of the analytic inputs

* `DOUADY_HUBBARD_QL_EXTERNAL_PRIME_END_EXACTNESS` (imported):
  terminal_dense_obstacle_and_submulticurve_replacement.md, Lemmas 3.1--3.2,
  explicitly uses the global Bottcher coordinate of the connected polynomial
  and its power identity (3.5). `PRIME_END_RETURN` (proved), virtual_block_quotient.md,
  Lemma 7.4, supplies the exterior prime-end circle in the Riemann chart.
  Thus hψ, hcover and hconj express those chart properties in angle/log-height
  coordinates (for the second quadratic iterate). No landing or local
  connectivity premise is implicit in them.
* `KL_DECORATION_ESCAPE_PUZZLE` (imported), source-lock KL08 kingdom.tex
  lines 21--54, 90--118, 133--155, and
  `FIRST_DECORATION_SCALE_ESCAPE_ATLAS` (proved), Theorem 4.1(1,4,5):
  the marked ray/equipotential pieces and native incidence, with positive
  height H. In hfirst the specific finite specialization q=2,n=1 is the
  source-realized 3/9 real Misiurewicz tip, as calculated in the merged
  research/independent_audits/decoration_end_cofinality_20261126/NOTE.md
  section 5 using the earlier November 6 ray-tree and terminal-child audits.
  The exact numerical specialization is not a separately named ledger row
  and its analytic realization is not a Lean existential theorem here.
  It is a finite instance of the imported puzzle, not an invocation of an
  open all-depth sector theorem.
* `DIRECT_DECORATION_PULLBACK_COMPACTIFICATION` (proved),
  virtual_cantor_pullback_compactification.md sections 3,5, Theorem 7.1:
  hroot, hsub, himage, hinj and hLP are the closed selected branch and
  word-image identities. The proof derives the actual selected-preimage
  recursion from them. `CRITICAL_BASE_CYCLE_EXCLUSION` (proved) supplies
  the source terminal-cycle datum through the compactification's dependency.

The auxiliary physical_cofinal_iff has an extra conditional all-depth htrace:
its native construction belongs to the still-open
`DIRECT_DECORATION_END_PRIME_END_COFINALITY`. Neither endpoint theorem
uses it. The remaining purely formal source-instantiation gap (the exact
parameter/marked puzzle/chart existence as Lean data rather than imported
analytic geometry) has no separate ledger row; it belongs to the source
realization part of this same open target if required in the kernel.
-/

namespace NativeDecorationEndpointCounterexample

open Set Metric QuadraticEscape LoopsDecorationCriticalCycle

noncomputable section

/-- The selected inverse branch, not an arbitrary inverse component of
the closed parent. The source pieces L and R are the closed KL pieces. -/
def selected (L R : Set ℂ) (b : Bool) : Set ℂ :=
  if b then R else L

def cylinder (c : ℂ) (q : ℕ) (P L R : Set ℂ) : List Bool → Set ℂ
  | [] => P
  | b :: w => selected L R b ∩ orbit c q ⁻¹' cylinder c q P L R w

/-- The definition is forced by the source word image, first-letter
containment and degree-one restriction. In particular it is the actual
closed puzzle cylinder, with its boundary retained. -/
theorem cylinder_eq_native (c : ℂ) (q : ℕ) (P L R : Set ℂ)
    (Q : List Bool → Set ℂ) (hroot : Q [] = P)
    (hsub : ∀ b w, Q (b::w) ⊆ selected L R b)
    (himage : ∀ b w, orbit c q '' Q (b::w) = Q w)
    (hinj : ∀ b, InjOn (orbit c q) (selected L R b))
    (w : List Bool) : cylinder c q P L R w = Q w := by
  induction w with
  | nil => exact hroot.symm
  | cons b w ih =>
    change selected L R b ∩ orbit c q ⁻¹' cylinder c q P L R w = Q (b::w)
    rw [ih]
    apply Subset.antisymm
    · rintro z ⟨hz, hz'⟩
      have hzmap : orbit c q z ∈ orbit c q '' Q (b::w) := by
        rw [himage b w]
        exact hz'
      obtain ⟨y, hy, he⟩ := hzmap
      have h : y = z := hinj b (hsub b w hy) hz he
      simpa only [h] using hy
    · intro z hz
      refine ⟨hsub b w hz, ?_⟩
      change orbit c q z ∈ Q w
      rw [← himage b w]
      exact ⟨z, hz, rfl⟩

/-- Exterior traces are defined directly in physical coordinates. This is
the whole-trace forward part of ordinary prime-end cofinality, not a
condition on angular diameters or a chosen sector. -/
def ForwardCofinal (c : ℂ) (ψ : UnitAddCircle × ℝ → ℂ)
    (Q : ℕ → Set ℂ) (θ : UnitAddCircle) : Prop :=
  ∀ ε > 0, ∃ n, Q n \ filledLocus c ⊆ ψ '' PrimeEndSectorFilters.wedge θ ε

def PhysicalCofinal (c : ℂ) (ψ : UnitAddCircle × ℝ → ℂ)
    (Q : ℕ → Set ℂ) (θ : UnitAddCircle) : Prop :=
  ForwardCofinal c ψ Q θ ∧
  (∀ n, ∃ ε > 0, ψ '' PrimeEndSectorFilters.wedge θ ε ⊆ Q n \ filledLocus c)

/-- Agreement with the repository's existing angular-height filter when
an exact chart trace identity is available. The counterexample below
does not need to assume such an identity at any deeper level. -/
theorem physical_cofinal_iff (c : ℂ) (ψ : UnitAddCircle × ℝ → ℂ)
    (Q : ℕ → Set ℂ) (A : ℕ → Set UnitAddCircle) (H : ℕ → ℝ)
    (θ : UnitAddCircle) (hψ : InjOn ψ {p | 0 < p.2})
    (htrace : ∀ n, Q n \ filledLocus c = ψ '' PrimeEndSectorFilters.trace (A n) (H n)) :
    PhysicalCofinal c ψ Q θ ↔ PrimeEndSectorFilters.Cofinal A H θ := by
  constructor
  · rintro ⟨hf, hr⟩
    constructor
    · intro ε he
      obtain ⟨n, hn⟩ := hf ε he
      refine ⟨n, ?_⟩
      intro p hp
      have hm : ψ p ∈ Q n \ filledLocus c := by
        rw [htrace n]
        exact ⟨p, hp, rfl⟩
      obtain ⟨u, hu, h⟩ := hn hm
      have hp' : u = p := hψ hu.2.1 hp.2.1 h
      simpa only [hp'] using hu
    · intro n
      obtain ⟨ε, he, hs⟩ := hr n
      refine ⟨ε, he, ?_⟩
      intro p hp
      have hm : ψ p ∈ Q n \ filledLocus c := hs ⟨p, hp, rfl⟩
      rw [htrace n] at hm
      obtain ⟨u, hu, h⟩ := hm
      have hp' : u = p := hψ hu.2.1 hp.2.1 h
      simpa only [hp'] using hu
  · rintro ⟨hf, hr⟩
    constructor
    · intro ε he
      obtain ⟨n, hn⟩ := hf ε he
      refine ⟨n, ?_⟩
      rw [htrace n]
      exact image_mono hn
    · intro n
      obtain ⟨ε, he, hn⟩ := hr n
      refine ⟨ε, he, ?_⟩
      rw [htrace n]
      exact image_mono hn

def lowerRay : UnitAddCircle := ((1/3 : ℝ) : UnitAddCircle)
def upperRay : UnitAddCircle := ((2/3 : ℝ) : UnitAddCircle)

theorem lowerRay_fixed : (4 : ℕ) • lowerRay = lowerRay := by
  unfold lowerRay
  rw [← AddCircle.coe_nsmul]
  have h : (4 : ℕ) • (1/3 : ℝ) = 1/3 + 1 := by norm_num [nsmul_eq_mul]
  rw [h]
  exact AddCircle.coe_add_period (1 : ℝ) (1/3)

theorem upperRay_fixed : (4 : ℕ) • upperRay = upperRay := by
  unfold upperRay
  rw [← AddCircle.coe_nsmul]
  have h : (4 : ℕ) • (2/3 : ℝ) = 2/3 + 2 := by norm_num [nsmul_eq_mul]
  have hh : (2/3 : ℝ) + 2 = (2/3 + 1) + 1 := by ring
  rw [h, hh, AddCircle.coe_add_period, AddCircle.coe_add_period]

theorem endpoint_distance : dist lowerRay upperRay = 1/3 := by
  rw [dist_eq_norm, lowerRay, upperRay, ← AddCircle.coe_sub]
  have h : |(1/3 : ℝ) - 2/3| ≤ |(1 : ℝ)| / 2 := by norm_num
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).2 h]
  norm_num

/-- The exact two angular components of the physical first left piece at
the ambient q=2, n=1 real tip, including its two dividing-point rays. -/
def firstLeftAngles : Set UnitAddCircle :=
  (fun t : ℝ => (t : UnitAddCircle)) '' Icc (7/24 : ℝ) (1/3) ∪
  (fun t : ℝ => (t : UnitAddCircle)) '' Icc (2/3 : ℝ) (17/24)

theorem lowerRay_firstLeft : lowerRay ∈ firstLeftAngles := by
  left
  exact ⟨1/3, ⟨by norm_num, le_rfl⟩, rfl⟩

theorem upperRay_firstLeft : upperRay ∈ firstLeftAngles := by
  right
  exact ⟨2/3, ⟨le_rfl, by norm_num⟩, rfl⟩

/-- Exact physical heights of a repeated left ray (a common initial
height cap suffices; no shrinking estimate for the puzzle is needed). -/
def cap (H : ℝ) : ℕ → ℝ
  | 0 => H
  | m+1 => cap H m / 4

theorem cap_pos (H : ℝ) (hH : 0 < H) (m : ℕ) : 0 < cap H m := by
  induction m with
  | zero => exact hH
  | succ m ih => exact div_pos ih (by norm_num)

theorem cap_le (H : ℝ) (hH : 0 < H) (m : ℕ) : cap H m ≤ H := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change cap H m / 4 ≤ H
    linarith [cap_pos H hH m]

/-- The physical recurrence itself retains a fixed ray at every prefix
of the constant-left address, with explicit positive heights. -/
theorem all_left_ray (c : ℂ) (P L R : Set ℂ)
    (ψ : UnitAddCircle × ℝ → ℂ)
    (hconj : ∀ θ h, 0 < h → orbit c 2 (ψ (θ,h)) = ψ ((4 : ℕ) • θ,4*h))
    (hLP : L ⊆ P) (θ : UnitAddCircle) (hfixed : (4 : ℕ) • θ = θ)
    (H : ℝ) (hH : 0 < H)
    (hray : ∀ h, 0 < h → h ≤ H → ψ (θ,h) ∈ L) :
    ∀ m h, 0 < h → h ≤ cap H m →
      ψ (θ,h) ∈ cylinder c 2 P L R (List.replicate m false) := by
  intro m
  induction m with
  | zero =>
    intro h hh hb
    exact hLP (hray h hh hb)
  | succ m ih =>
    intro h hh hb
    have hsmall : 4*h ≤ cap H m := by
      change h ≤ cap H m / 4 at hb
      linarith
    change ψ (θ,h) ∈ L ∩ orbit c 2 ⁻¹' cylinder c 2 P L R (List.replicate m false)
    refine ⟨hray h hh (hb.trans (cap_le H hH (m+1))), ?_⟩
    change orbit c 2 (ψ (θ,h)) ∈ cylinder c 2 P L R (List.replicate m false)
    rw [hconj θ h hh, hfixed]
    exact ih (4*h) (by positivity) hsmall

/-- The two exact physical rays from the first KL left piece are
simultaneously in every actual native cylinder on the all-left address.
Only first-level source data (KL_DECORATION_ESCAPE_PUZZLE and
FIRST_DECORATION_SCALE_ESCAPE_ATLAS) and the closed-pullback theorem
(DIRECT_DECORATION_PULLBACK_COMPACTIFICATION) are inputs. -/
theorem actual_tip_all_left_rays (c : ℂ) (P L R : Set ℂ)
    (Q : List Bool → Set ℂ) (hroot : Q [] = P)
    (hsub : ∀ b w, Q (b::w) ⊆ selected L R b)
    (himage : ∀ b w, orbit c 2 '' Q (b::w) = Q w)
    (hinj : ∀ b, InjOn (orbit c 2) (selected L R b))
    (hLP : L ⊆ P)
    (ψ : UnitAddCircle × ℝ → ℂ)
    (hconj : ∀ θ h, 0 < h → orbit c 2 (ψ (θ,h)) = ψ ((4 : ℕ) • θ,4*h))
    (H : ℝ) (hH : 0 < H)
    (hfirst : L \ filledLocus c = ψ '' PrimeEndSectorFilters.trace firstLeftAngles H)
    (m : ℕ) (h : ℝ) (hh : 0 < h) (hb : h ≤ cap H m) :
    ψ (lowerRay,h) ∈ Q (List.replicate m false) ∧
    ψ (upperRay,h) ∈ Q (List.replicate m false) := by
  have hg (θ : UnitAddCircle) (hθ : θ ∈ firstLeftAngles) (t : ℝ)
      (ht : 0 < t) (htH : t ≤ H) : ψ (θ,t) ∈ L := by
    have hm : ψ (θ,t) ∈ L \ filledLocus c := by
      rw [hfirst]
      exact ⟨(θ,t), ⟨hθ,ht,htH⟩, rfl⟩
    exact hm.1
  rw [← cylinder_eq_native c 2 P L R Q hroot hsub himage hinj]
  exact ⟨all_left_ray c P L R ψ hconj hLP lowerRay lowerRay_fixed H hH
      (hg lowerRay lowerRay_firstLeft) m h hh hb,
    all_left_ray c P L R ψ hconj hLP upperRay upperRay_fixed H hH
      (hg upperRay upperRay_firstLeft) m h hh hb⟩

/-- Counterexample to even the forward half of the literal ledger claim.
The separation is between two different external prime ends, not between
their planar landing points. No angular sector chain at any depth is a
hypothesis, and the physical traces are those of the given native Q.
Ledger input provenance: DOUADY_HUBBARD_QL_EXTERNAL_PRIME_END_EXACTNESS,
PRIME_END_RETURN, KL_DECORATION_ESCAPE_PUZZLE, FIRST_DECORATION_SCALE_ESCAPE_ATLAS,
and DIRECT_DECORATION_PULLBACK_COMPACTIFICATION, as detailed above. -/
theorem actual_tip_all_left_not_cofinal (c : ℂ) (P L R : Set ℂ)
    (Q : List Bool → Set ℂ) (hroot : Q [] = P)
    (hsub : ∀ b w, Q (b::w) ⊆ selected L R b)
    (himage : ∀ b w, orbit c 2 '' Q (b::w) = Q w)
    (hinj : ∀ b, InjOn (orbit c 2) (selected L R b))
    (hLP : L ⊆ P)
    (ψ : UnitAddCircle × ℝ → ℂ)
    (hψ : InjOn ψ {p | 0 < p.2})
    (hcover : ψ '' {p | 0 < p.2} = (filledLocus c)ᶜ)
    (hconj : ∀ θ h, 0 < h → orbit c 2 (ψ (θ,h)) = ψ ((4 : ℕ) • θ,4*h))
    (H : ℝ) (hH : 0 < H)
    (hfirst : L \ filledLocus c = ψ '' PrimeEndSectorFilters.trace firstLeftAngles H) :
    ∀ θ, ¬ ForwardCofinal c ψ (fun m => Q (List.replicate m false)) θ := by
  intro θ hf
  obtain ⟨m, hm⟩ := hf (1/6) (by norm_num)
  let h := cap H m
  have hh : 0 < h := cap_pos H hH m
  obtain ⟨ha,hb⟩ := actual_tip_all_left_rays c P L R Q hroot hsub himage hinj
    hLP ψ hconj H hH hfirst m h hh le_rfl
  have hout (a : UnitAddCircle) : ψ (a,h) ∉ filledLocus c := by
    change ψ (a,h) ∈ (filledLocus c)ᶜ
    rw [← hcover]
    exact ⟨(a,h), hh, rfl⟩
  have ha' : ψ (lowerRay,h) ∈ ψ '' PrimeEndSectorFilters.wedge θ (1/6) :=
    hm ⟨ha, hout lowerRay⟩
  have hb' : ψ (upperRay,h) ∈ ψ '' PrimeEndSectorFilters.wedge θ (1/6) :=
    hm ⟨hb, hout upperRay⟩
  obtain ⟨u,hu,he⟩ := ha'
  obtain ⟨v,hv,hf'⟩ := hb'
  have hu' : u = (lowerRay,h) := hψ hu.2.1 hh he
  have hv' : v = (upperRay,h) := hψ hv.2.1 hh hf'
  rw [hu'] at hu
  rw [hv'] at hv
  have hda : dist lowerRay θ < 1/6 := hu.1
  have hdb : dist upperRay θ < 1/6 := hv.1
  have ht := dist_triangle lowerRay θ upperRay
  rw [endpoint_distance, dist_comm θ upperRay] at ht
  linarith

end
end NativeDecorationEndpointCounterexample
