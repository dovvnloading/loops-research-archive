import TelescopeCollarRecognition
import TelescopeConformalInverse
import StationaryFiberDynamics

/-!
# The basin premise for literal virtual Julia carriers

Dudko's virtual hulls are in the actual Julia set and contain a finite
critical-orbit segment. Even one such marked orbit point rules out a
finite attracting or parabolic cycle of every positive return iterate.
The Fatou basin theorem is a named external premise, not a declaration
of a new foundational principle. No carrier saturation or collar is used.
-/

namespace LoopsTelescopeNativeBasin

open Set Function
open QuadraticEscape LoopsStationaryFiberDynamics
open LoopsSaturatedTelescope LoopsTelescopeCollar LoopsTelescopeConformalInverse

noncomputable section

/-- Complete invariance of the actual filled set at an arbitrary clock. -/
theorem orbit_filled_mem_iff (c z : ℂ) (n : ℕ) :
    orbit c n z ∈ quadraticFilled c ↔ z ∈ quadraticFilled c := by
  change escape c (orbit c n z) = 0 ↔ escape c z = 0
  rw [escape_iterate]
  have h : (2 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [h]

/-- Both directions use the actual open, continuous polynomial iterate. -/
theorem orbit_interior_mem_iff (c z : ℂ) (n : ℕ) :
    orbit c n z ∈ interior (quadraticFilled c) ↔
      z ∈ interior (quadraticFilled c) := by
  constructor
  · intro hz
    have ho : IsOpen (orbit c n ⁻¹' interior (quadraticFilled c)) :=
      isOpen_interior.preimage (quadratic_orbit_continuous c n)
    have hs : orbit c n ⁻¹' interior (quadraticFilled c) ⊆ quadraticFilled c :=
      fun w hw => (orbit_filled_mem_iff c w n).mp (interior_subset hw)
    exact interior_maximal hs ho hz
  · intro hz
    have ho : IsOpen (orbit c n '' interior (quadraticFilled c)) :=
      orbit_open c n _ isOpen_interior
    have hs : orbit c n '' interior (quadraticFilled c) ⊆ quadraticFilled c := by
      rintro _ ⟨w, hw, rfl⟩
      exact (orbit_filled_mem_iff c w n).mpr (interior_subset hw)
    exact interior_maximal hs ho ⟨z, hz, rfl⟩

/-- The Julia boundary, not merely boundedness of the orbit, is
completely invariant. -/
theorem orbit_julia_mem_iff (c z : ℂ) (n : ℕ) :
    orbit c n z ∈ frontier (quadraticFilled c) ↔
      z ∈ frontier (quadraticFilled c) := by
  rw [frontier, (quadratic_filled_compact c).isClosed.closure_eq]
  simp only [mem_diff, orbit_filled_mem_iff, orbit_interior_mem_iff]

/-- Every critical point of every positive physical iterate lies off the
interior once even one postcritical mark lies in the Julia set. -/
theorem marked_julia_no_interior_return_critical (c : ℂ) (k : ℕ)
    (hk : orbit c k 0 ∈ frontier (quadraticFilled c)) (m : ℕ) (z : ℂ)
    (hz : z ∈ interior (quadraticFilled c)) :
    deriv (orbit c m) z ≠ 0 := by
  have hzero : (0 : ℂ) ∉ interior (quadraticFilled c) := by
    have h0 := (orbit_julia_mem_iff c 0 k).mp hk
    rw [frontier, (quadratic_filled_compact c).isClosed.closure_eq] at h0
    exact h0.2
  apply (orbit_deriv_ne_zero_iff c z m).mpr
  intro j hj hj0
  have hji := (orbit_interior_mem_iff c z j).mpr hz
  rw [hj0] at hji
  exact hzero hji

/-- For a positive return clock m: an attracting multiplier, or a
root-of-unity multiplier at a periodic point of the return.
The latter is the parabolic case for a polynomial of degree at least two. -/
def AttractingOrParabolic (c : ℂ) (m : ℕ) (p : ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ orbit c (m*k) p = p ∧
    (‖deriv (orbit c (m*k)) p‖ < 1 ∨
      ∃ q : ℕ, 0 < q ∧ (deriv (orbit c (m*k)) p)^q = 1)

/-- The consequence of the imported FATOU_PARABOLIC_BASIN_CRITICAL_CYCLE
used here: a finite attracting or parabolic periodic cycle of f_c
has a finite critical point in an immediate basin, hence in the
interior of the bounded-orbit set. Written as an explicit premise. -/
def FatouBasinCriticalCycle (c : ℂ) : Prop :=
  ∀ p : ℂ, AttractingOrParabolic c 1 p →
    ∃ z ∈ interior (quadraticFilled c), deriv (orbit c 1) z = 0

/-- The basin requirement of the physical cyclic-collar recognition
theorem holds for every positive iterate, on the source's literal
Julia-carrier critical-mark premise. This is independent of all
component, obstacle, and relative-cover hypotheses. -/
theorem marked_julia_no_attracting_or_parabolic (c : ℂ) (k : ℕ)
    (hk : orbit c k 0 ∈ frontier (quadraticFilled c))
    (hFatou : FatouBasinCriticalCycle c) (m : ℕ) (hm : 0 < m) (p : ℂ) :
    ¬ AttractingOrParabolic c m p := by
  rintro ⟨s, hs, hp, hmult⟩
  have hphysical : AttractingOrParabolic c 1 p := by
    refine ⟨m*s, Nat.mul_pos hm hs, ?_, ?_⟩
    · simpa only [one_mul] using hp
    · simpa only [one_mul] using hmult
  obtain ⟨z, hz, hcritical⟩ := hFatou p hphysical
  exact marked_julia_no_interior_return_critical c k hk 1 z hz hcritical

/-- Source-minimal literal virtual-carrier cycle record. The carriers
are actual subsets of the quadratic Julia boundary, and the marked
critical-orbit point is an actual orbit value. Neither saturation nor
geometric realization of any relative cover is a field of this record. -/
structure JuliaCycle (c : ℂ) where
  length : ℕ
  positive : 0 < length
  carrier : ℕ → Set ℂ
  clock : ℕ → ℕ
  clock_pos : ∀ j < length, 0 < clock j
  closed : carrier length = carrier 0
  compact : ∀ j ≤ length, IsCompact (carrier j)
  connected : ∀ j ≤ length, IsConnected (carrier j)
  nondegenerate : ∀ j ≤ length, ∃ x ∈ carrier j, ∃ y ∈ carrier j, x ≠ y
  inJulia : ∀ j ≤ length, carrier j ⊆ frontier (quadraticFilled c)
  criticalMark : ∃ j ≤ length, ∃ k : ℕ, orbit c k 0 ∈ carrier j

/-- The strong, basin-free version of S2, for all positive return clocks.
In particular it applies to the sum of the positive stage clocks. -/
def NativeS2 {c : ℂ} (_C : JuliaCycle c) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ p : ℂ, ¬ AttractingOrParabolic c m p

/-- The only external premise is the imported Fatou basin theorem.
Every literal virtual cycle supplies a Julia-critical mark by its
source description; none of S1, S3, or S4 is a hypothesis. -/
theorem native_s2 {c : ℂ} (C : JuliaCycle c)
    (hFatou : FatouBasinCriticalCycle c) : NativeS2 C := by
  obtain ⟨j, hj, k, hk⟩ := C.criticalMark
  exact marked_julia_no_attracting_or_parabolic c k (C.inJulia j hj hk) hFatou

end
end LoopsTelescopeNativeBasin
