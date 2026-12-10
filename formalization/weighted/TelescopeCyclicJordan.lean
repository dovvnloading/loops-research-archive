import TelescopeCyclicMargins
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Jordan geometry and selected return of the actual cyclic pullbacks

The only documentary input in this module is the explicit quadratic
specialization of QUADRATIC_JORDAN_BASE_CHANGE_DICHOTOMY. It is not a
cyclic construction hypothesis: it is a single-map pullback theorem.
All cyclic containments and all stage labels are derived.
-/

namespace LoopsCyclicJordan

open Set Function Metric Topology
open QuadraticEscape LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsTelescopeRamification LoopsQuadraticCylinderCensus
open LoopsCyclicMargins

open scoped BigOperators
noncomputable section

/-- A Jordan disk includes a chart of its ordinary closure, not merely
a conformal chart of its interior or its prime-end compactification. -/
def JordanDisk (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsPreconnected D ∧ IsCompact (closure D) ∧
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ closure D,
      ∀ z, (e z : ℂ) ∈ D ↔ (z : ℂ) ∈ ball 0 1

/-- Precisely the one-step consequence of the ledger's proved
QUADRATIC_JORDAN_BASE_CHANGE_DICHOTOMY (Theorem 9.1).
Apply the recorded theorem to the quadratic on a large centered disk
mapping onto a disk centered at its critical value. This explicit
premise records a written theorem, not a new trust assumption. -/
def QuadraticJordanBaseChange : Prop :=
  ∀ (c : ℂ) (D : Set ℂ) (x : ℂ),
    JordanDisk D → (c ∈ D ∨ c ∉ closure D) →
    orbit c 1 x ∈ D →
    JordanDisk (connectedComponentIn (orbit c 1 ⁻¹' D) x)

theorem round_jordan_disk {r : ℝ} (hr : 0 < r) :
    JordanDisk (ball (0 : ℂ) r) := by
  have hcl : closure (ball (0 : ℂ) r) = closedBall 0 r := closure_ball 0 hr.ne'
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ) hrC
  have he : e '' closedBall (0 : ℂ) 1 = closedBall 0 r := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hw' := mem_closedBall_zero_iff.mp hw
      rw [mem_closedBall_zero_iff]
      change ‖(r : ℂ)*w‖ ≤ r
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left hw' hr.le
    · intro hz
      have hz' := mem_closedBall_zero_iff.mp hz
      refine ⟨z/(r : ℂ), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr]
        exact (div_le_one hr).mpr hz'
      · change (r : ℂ) * (z/(r : ℂ)) = z
        field_simp
  refine ⟨isOpen_ball, (convex_ball _ _).isPreconnected,
    hcl.symm ▸ isCompact_closedBall _ _,
    (e.image _).trans (Homeomorph.setCongr (he.trans hcl.symm)), ?_⟩
  intro z
  change (r : ℂ)*(z : ℂ) ∈ ball 0 r ↔ (z : ℂ) ∈ ball 0 1
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hr.le
    linarith
  · intro h
    simpa using mul_lt_mul_of_pos_left h hr

theorem suffix_step_image (c : ℂ) {n j : ℕ} (hj : j < n) {V : Set ℂ}
    (ho : IsOpen V) (hv : orbit c n 0 ∈ V) :
    orbit c 1 '' suffixCore c n V j = suffixCore c n V (j+1) := by
  rw [suffix_step c hj hv]
  apply orbit_component_image c 1 _ (suffix_open c n (j+1) ho)
    isPreconnected_connectedComponentIn
  rw [← quadratic_orbit_add c j 1 0]
  exact suffix_anchor_mem c (by omega) hv

/-- Every postcritical suffix target avoids the physical critical
value except the first. This excludes the critical value from a
larger open neighborhood, so it also excludes it from the smaller
closed stage disks. -/
theorem suffix_later_target_avoids_critical (c : ℂ) {n j : ℕ}
    (hj : 0 < j) (hjn : j < n) {V : Set ℂ}
    (ho : IsOpen V) (hv : orbit c n 0 ∈ V)
    (hsign : ∀ z ∈ suffixCore c n V 0, ∀ w ∈ suffixCore c n V 0,
      orbit c n z = orbit c n w → z = w ∨ z = -w) :
    c ∉ suffixCore c n V (j+1) := by
  intro hc
  rw [← suffix_step_image c hjn ho hv] at hc
  obtain ⟨z,hz,he⟩ := hc
  have he' : z^2+c=c := he
  have hsq' : z^2 = 0 := add_right_cancel (show z^2 + c = 0 + c by
    simpa only [zero_add] using he')
  have hsq : z*z=0 := by simpa only [pow_two] using hsq'
  have hz0 : z=0 := (mul_eq_zero.mp hsq).elim id id
  have hi := suffix_injective_of_signed c hj hjn.le ho hv hsign
  have hcrit := orbit_injOn_no_critical_visits c (n-j) _
    (suffix_open c n j ho) hi z hz 0 (by omega)
  exact hcrit (by simpa [orbit] using hz0)

theorem suffix_small_jordan (J : QuadraticJordanBaseChange)
    (c : ℂ) {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hv : orbit c n 0 ∈ ball 0 ρ)
    (hsign : ∀ z ∈ suffixCore c n (ball 0 R) 0,
      ∀ w ∈ suffixCore c n (ball 0 R) 0,
        orbit c n z = orbit c n w → z = w ∨ z = -w)
    (k : ℕ) (hk : k ≤ n) :
    JordanDisk (suffixCore c n (ball 0 ρ) (n-k)) := by
  have hvR : orbit c n 0 ∈ ball 0 R := ball_subset_ball hρR.le hv
  induction k with
  | zero =>
    rw [Nat.sub_zero, suffix_terminal c n (convex_ball _ _).isPreconnected hv]
    exact round_jordan_disk hρ
  | succ k ih =>
    let j := n-(k+1)
    have hj : j < n := by dsimp [j]; omega
    have hindex : j+1 = n-k := by dsimp [j]; omega
    have hnext : JordanDisk (suffixCore c n (ball 0 ρ) (j+1)) := by
      rw [hindex]
      exact ih (by omega)
    have hcrit : c ∈ suffixCore c n (ball 0 ρ) (j+1) ∨
        c ∉ closure (suffixCore c n (ball 0 ρ) (j+1)) := by
      by_cases h0 : j=0
      · left
        have ha := suffix_anchor_mem c (show j+1 ≤ n by omega) hv
        simpa [h0, orbit] using ha
      · right
        have havoid := suffix_later_target_avoids_critical c (Nat.pos_of_ne_zero h0)
          hj isOpen_ball hvR hsign
        have hsub := suffix_closure_subset c (show j+1 ≤ n by omega)
          isClosed_closedBall ball_subset_closedBall hv
        exact fun hz => havoid ((suffix_mono c n (j+1) (closedBall_subset_ball hρR)) (hsub hz))
    have ha : orbit c 1 (orbit c j 0) ∈ suffixCore c n (ball 0 ρ) (j+1) := by
      rw [← quadratic_orbit_add c j 1 0]
      exact suffix_anchor_mem c (by omega) hv
    change JordanDisk (suffixCore c n (ball 0 ρ) j)
    rw [suffix_step c hj hv]
    exact J c _ _ hnext hcrit ha

/-- All the actual cyclic source and target disks are Jordan. This
upgrades the strict compact margins to ordinary closure embeddings. -/
theorem cyclic_jordan_geometry (J : QuadraticJordanBaseChange)
    (c : ℂ) {n : ℕ} {r R δ : ℝ} (h : ClosingReturn c n r R)
    (hδ : 0 < δ) (hbudget : r + δ*(n : ℝ) < R) :
    (∀ j ≤ n, JordanDisk (cyclicB c n r δ j)) ∧
    (∀ j < n, JordanDisk (cyclicA c n r δ j)) := by
  rcases h with ⟨hn,hr,hR,hv,hclose,hsign⟩
  have hjordan (j k : ℕ) (hj : j ≤ n) :
      JordanDisk (suffixCore c n (ball 0 (cyclicRadius n r δ k)) j) := by
    have hlow := cyclic_radius_lower n k (r := r) hδ.le
    have hup := (cyclic_radius_upper n k hδ.le).trans_lt hbudget
    have he := suffix_small_jordan J c (hr.trans_le hlow) hup
      (ball_subset_ball hlow hv) hsign (n-j) (Nat.sub_le _ _)
    rwa [show n-(n-j)=j by omega] at he
  constructor
  · intro j hj
    by_cases h0 : j=0
    · simp only [cyclicB, if_pos h0]
      exact round_jordan_disk hr
    · simp only [cyclicB, if_neg h0]
      exact hjordan j j hj
  · intro j hj
    exact hjordan j (j+1) hj.le

/-- The full physical terminal pullback at the smaller radius is the
selected component in the larger return, with exact degree two.
No local-degree count is substituted for a full target fiber count. -/
theorem cyclic_endpoint_degree (c : ℂ) {n : ℕ} {r R : ℝ}
    (h : ClosingReturn c n r R) :
    let U := suffixCore c n (ball 0 r) 0
    orbit c n '' U = ball 0 r ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 r →
      IsCompact (U ∩ orbit c n ⁻¹' K)) ∧
    ∀ v ∈ ball (0 : ℂ) r,
      (∑ z ∈ localFiber c n U v, analyticOrderNatAt (fun w => orbit c n w-v) z) = 2 := by
  rcases h with ⟨hn,hr,hR,hv,hclose,hsign⟩
  let V := ball (0 : ℂ) r
  let B := suffixCore c n V 0
  let D := suffixCore c n V 1
  have hD : D = connectedComponentIn (orbit c (n-1) ⁻¹' V) c := by
    simp [D, suffixCore, orbit]
  have hB : B = connectedComponentIn ((fun w : ℂ => w^2+c) ⁻¹' D) 0 := by
    simpa [B, D, orbit] using suffix_step c (j:=0) hn hv
  have hA : B = connectedComponentIn (orbit c 0 ⁻¹' B) 0 := by
    have h0 : (0 : ℂ) ∈ B := by
      simpa [B, orbit] using suffix_anchor_mem c (show 0 ≤ n by omega) hv
    change B = connectedComponentIn (id ⁻¹' B) 0
    rw [preimage_id]
    exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn h0 Subset.rfl)
      (connectedComponentIn_subset _ _)
  have hc : orbit c (n-1) c ∈ V := by
    have ha := suffix_anchor_image c (show 1 ≤ n by omega)
    rw [show orbit c 1 0 = c by simp [orbit]] at ha
    rwa [ha]
  have hi : InjOn (orbit c (n-1)) D :=
    (suffix_injective_of_signed c (j:=1) (by omega) (by omega) isOpen_ball
      (ball_subset_ball hR.le hv) hsign).mono
      (suffix_mono c n 1 (ball_subset_ball hR.le))
  have hp : InjOn (orbit c 0) B := by
    change InjOn id B
    exact fun _ _ _ _ h => h
  have H := selected_saturated_return_full_degree c 0 (n-1) B B D V 0 rfl
    isOpen_ball (convex_ball _ _).isPreconnected hc hD hB hA hp hi
  have hn' : 0+1+(n-1)=n := by omega
  rw [hn'] at H
  exact H.2

end
end LoopsCyclicJordan
