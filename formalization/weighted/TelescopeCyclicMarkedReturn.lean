import TelescopeCyclicCarrierGeometry
import TelescopePeripheralConstruction

/-!
# Critical route and finite physical markings for the trapped return class

The compact carriers and the critical labels in this file are defined
from the actual quadratic polynomial.  The full route domain, not just
one chosen point in it, is identified with the selected return component.
-/

namespace LoopsCyclicMarkedReturn

open Set Function Metric Topology
open QuadraticEscape LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsTelescopeRamification LoopsQuadraticCylinderCensus
open LoopsCyclicMargins LoopsCyclicJordan LoopsCyclicExhaustion
open LoopsCyclicCarrierGeometry
open LimitingCrestQuadraticReturn ThreeReturnCollar ThreeReturnPhysical
open UniformThreeReturn UniformThreeReturnRenormalization

open scoped BigOperators
noncomputable section

def deepEndpoint (c : ℂ) (n : ℕ) (r : ℝ) (k : ℕ) : Set ℂ :=
  suffixCore c n (returnDisk c n r k) 0

def physicalRoute (c : ℂ) (n : ℕ) (r δ : ℝ) (k : ℕ) : Set ℂ :=
  {z | ∀ j < n, orbit c j z ∈ deepA c n r δ k j}

/-- Every admissible point of the chronological stage composition is
in the actual selected endpoint component, and conversely. In the
reverse direction the signed fiber theorem eliminates the possibility
of an overlooked extra inverse component. -/
theorem physicalRoute_eq_endpoint (J : QuadraticJordanBaseChange)
    (c : ℂ) {n : ℕ} {r R δ : ℝ} (h : TrappedClosingReturn c n r R)
    (hδ : 0 < δ) (hbudget : r+δ*(n:ℝ)<R) (k : ℕ) :
    physicalRoute c n r δ k = deepEndpoint c n r k := by
  let V := returnDisk c n r k
  let T := deepEndpoint c n r k
  have hn := h.1.1
  have hrR := h.1.2.2.1.le
  obtain ⟨ho,hpre,hsub,htrap⟩ := returnDisk_data c h le_rfl hrR k
  have hv : orbit c n 0 ∈ V := by simpa using htrap 1
  have hT : T = connectedComponentIn (orbit c n ⁻¹' V) 0 := suffix_zero c n V
  have hbig : T ⊆ suffixCore c n (ball 0 R) 0 :=
    suffix_mono c n 0 hsub
  have honto : orbit c n '' T = V := by
    rw [hT]
    exact orbit_component_image c n V ho hpre 0 hv
  have hneg : MapsTo (fun z:ℂ => -z) T T := by
    rw [hT]
    exact return_component_neg c hn V hv
  have hgeom := deep_cyclic_geometry J c h hδ hbudget k
  apply Subset.antisymm
  · intro z hz
    have hzfirst := hz 0 hn
    have hzR : z ∈ suffixCore c n (ball 0 R) 0 := by
      apply suffix_mono c n 0 _ (show z ∈ deepA c n r δ k 0 by simpa [orbit] using hzfirst)
      have hrad := (cyclic_radius_upper n 1 hδ.le).trans hbudget.le
      exact (returnDisk_data c h (cyclic_radius_lower n 1 hδ.le) hrad k).2.2.1
    have hlast := hz (n-1) (by omega)
    have hj := (hgeom.2.2 (n-1) (by omega)).2.2.2.2
    have hzV : orbit c n z ∈ V := by
      have hm : orbit c 1 (orbit c (n-1) z) ∈ deepB c n r δ k (n-1+1) := by
        rw [← hj]
        exact ⟨orbit c (n-1) z,hlast,rfl⟩
      rwa [← quadratic_orbit_add c (n-1) 1 z,
        show n-1+1=n by omega,hgeom.1,deepB,if_pos rfl] at hm
    rw [← honto] at hzV
    obtain ⟨w,hw,he⟩ := hzV
    rcases h.1.2.2.2.2.2 w (hbig hw) z hzR he with hwz | hwz
    · exact hwz ▸ hw
    · have heq : -w=z := by rw [hwz,neg_neg]
      exact heq ▸ hneg hw
  · intro z hz j hj
    have hp : orbit c j z ∈ suffixCore c n V j := by
      rw [← suffix_prefix_image c hj.le ho hv]
      exact ⟨z,hz,rfl⟩
    exact suffix_mono c n j
      (returnDisk_mono_radius c n (cyclic_radius_lower n (j+1) hδ.le) k) hp

/-- The return on the entire endpoint is proper and of total analytic
degree two over every point of its actual Jordan target. -/
theorem deep_endpoint_full_degree (c : ℂ) {n : ℕ} {r R : ℝ}
    (h : TrappedClosingReturn c n r R) (k : ℕ) :
    let V := returnDisk c n r k
    let T := deepEndpoint c n r k
    orbit c n '' T = V ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ V →
      IsCompact (T ∩ orbit c n ⁻¹' K)) ∧
    ∀ v ∈ V,
      (∑ z ∈ localFiber c n T v, analyticOrderNatAt (fun w => orbit c n w-v) z) = 2 := by
  let V := returnDisk c n r k
  let B := deepEndpoint c n r k
  let D := suffixCore c n V 1
  have hn := h.1.1
  obtain ⟨ho,hpre,hsub,htrap⟩ := returnDisk_data c h le_rfl h.1.2.2.1.le k
  have hv : orbit c n 0 ∈ V := by simpa using htrap 1
  have hD : D = connectedComponentIn (orbit c (n-1) ⁻¹' V) c := by
    simp [D,suffixCore,orbit]
  have hB : B = connectedComponentIn ((fun w : ℂ => w^2+c) ⁻¹' D) 0 := by
    simpa [B,deepEndpoint,D,orbit] using suffix_step c (j:=0) hn hv
  have hA : B = connectedComponentIn (orbit c 0 ⁻¹' B) 0 := by
    have h0 : (0:ℂ) ∈ B := by
      simpa [B,deepEndpoint,orbit] using suffix_anchor_mem c (Nat.zero_le n) hv
    change B=connectedComponentIn (id ⁻¹' B) 0
    rw [preimage_id]
    exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn h0 Subset.rfl)
      (connectedComponentIn_subset _ _)
  have hc : orbit c (n-1) c ∈ V := by
    have ha := suffix_anchor_image c (show 1≤n by omega)
    rw [show orbit c 1 0=c by simp [orbit]] at ha
    rwa [ha]
  have hi : InjOn (orbit c (n-1)) D :=
    (suffix_injective_of_signed c (j:=1) (by omega) (by omega) isOpen_ball
      (hsub hv) h.1.2.2.2.2.2).mono (suffix_mono c n 1 hsub)
  have hp : InjOn (orbit c 0) B := by
    change InjOn id B
    exact fun _ _ _ _ he => he
  have H := selected_saturated_return_full_degree c 0 (n-1) B B D V 0 rfl
    ho hpre hc hD hB hA hp hi
  have htime : 0+1+(n-1)=n := by omega
  rw [htime] at H
  exact H.2

/-- The propagated critical value actually lies in every later
source core. The marked point is the physical chronological image,
not a free choice of phase or a supplied list of compatibility tests. -/
theorem deep_critical_route (J : QuadraticJordanBaseChange)
    (c : ℂ) {n : ℕ} {r R δ : ℝ} (h : TrappedClosingReturn c n r R)
    (hδ : 0 < δ) (hbudget : r+δ*(n:ℝ)<R) (k : ℕ) :
    ∀ j < n, orbit c j 0 ∈ deepA c n r δ k j := by
  intro j hj
  exact (deep_cyclic_geometry J c h hδ hbudget k).2.2 j hj |>.2.1
    ((phaseCarrier_cycle c h).2.1 j hj.le).2.2

def finiteOrbitPacket (c : ℂ) (L : ℕ) : Set ℂ :=
  (fun j : ℕ => orbit c j 0) '' (Finset.range L : Set ℕ)

theorem finiteOrbitPacket_forward (c : ℂ) {L : ℕ}
    (h : orbit c L 0 ∈ finiteOrbitPacket c L) :
    MapsTo (orbit c 1) (finiteOrbitPacket c L) (finiteOrbitPacket c L) := by
  rintro _ ⟨i,hi,rfl⟩
  have hiL : i<L := Finset.mem_range.mp hi
  rw [← quadratic_orbit_add c i 1 0]
  by_cases hlast : i+1=L
  · rwa [hlast]
  · exact ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩

/-- Outside marks are exactly the finite critical packet minus the
actual selected component. They are closed, disjoint and satisfy
forward closure together with the compact stage carrier. -/
theorem actual_finite_marking (c : ℂ) {n L : ℕ} {r R : ℝ}
    (h : TrappedClosingReturn c n r R) (hL : 1<L)
    (hP : orbit c L 0 ∈ finiteOrbitPacket c L) :
    let H := phaseCarrier c n R
    let E := fun j => finiteOrbitPacket c L \ H j
    E n = E 0 ∧
    (∀ j, IsCompact (E j) ∧ Disjoint (H j) (E j)) ∧
    ∀ j < n, MapsTo (orbit c 1) (H j ∪ E j) (H (j+1) ∪ E (j+1)) ∧
      c ∈ H (j+1) ∪ E (j+1) := by
  let H := phaseCarrier c n R
  let P := finiteOrbitPacket c L
  let E := fun j => P \ H j
  have hfin : P.Finite := (Finset.range L).finite_toSet.image _
  have hU (j : ℕ) : H j ∪ E j = H j ∪ P := by
    ext z
    change z ∈ H j ∨ (z ∈ P ∧ z ∉ H j) ↔ z ∈ H j ∨ z ∈ P
    tauto
  have hcyc := phaseCarrier_cycle c h
  refine ⟨?_,fun j => ⟨(hfin.subset (diff_subset : E j ⊆ P)).isCompact,?_⟩,?_⟩
  · change P \ H n = P \ H 0
    unfold H
    rw [hcyc.1]
  · exact Set.disjoint_left.mpr fun z hz hze => hze.2 hz
  · intro j hj
    rw [hU j,hU (j+1)]
    refine ⟨?_,Or.inr ?_⟩
    · intro z hz
      rcases hz with hz | hz
      · left
        unfold H
        rw [← (hcyc.2.2 j hj).2]
        exact ⟨z,hz,rfl⟩
      · right
        exact finiteOrbitPacket_forward c hP hz
    · exact ⟨1,Finset.mem_range.mpr hL,by simp [orbit]⟩

/-- The merged family gives a literal finite critical packet: two
returns take the first returned critical point to its negative,
and the third return is fixed there by evenness. -/
theorem uniform_finite_marked_cycle_exists (p : ℕ) (hp : 3≤p) :
    ∃ c : ℝ,
      TrappedClosingReturn (c:ℂ) (3*p) (3*criticalValue c p/20) (criticalValue c p/6) ∧
      orbit (c:ℂ) (3*(3*p)) 0 ∈ finiteOrbitPacket (c:ℂ) (3*(3*p)) := by
  obtain ⟨c,hc⟩ := exists_uniform_three_return p hp
  let n := 3*p
  have hn : 0<n := by dsimp [n]; omega
  have he (m : ℕ) : orbit (c:ℂ) m 0 = (criticalValue c m:ℂ) := by
    rw [orbit_map_eq_iterate]
    exact ThreeReturnParent.quadratic_iterate_zero c m
  have htwo : orbit (c:ℂ) (2*n) 0 = -orbit (c:ℂ) n 0 := by
    rw [he,he]
    have hrel : criticalValue c (2*n) + criticalValue c n = 0 := by
      dsimp [n]
      rw [show 2*(3*p)=6*p by ring]
      exact hc.collar.critical_relation
    exact_mod_cast (eq_neg_of_add_eq_zero_left hrel)
  have hthree : orbit (c:ℂ) (3*n) 0 = orbit (c:ℂ) (2*n) 0 := by
    calc
      orbit (c:ℂ) (3*n) 0 = orbit (c:ℂ) n (orbit (c:ℂ) (2*n) 0) := by
        rw [← quadratic_orbit_add,show 2*n+n=3*n by ring]
      _ = orbit (c:ℂ) n (orbit (c:ℂ) n 0) := by rw [htwo,return_even _ hn]
      _ = orbit (c:ℂ) (2*n) 0 := by
        rw [← quadratic_orbit_add,show n+n=2*n by ring]
  refine ⟨c,trapped_closing_return_of_uniform p hp c hc,?_⟩
  exact ⟨2*n,Finset.mem_range.mpr (by omega),hthree.symm⟩

end
end LoopsCyclicMarkedReturn
