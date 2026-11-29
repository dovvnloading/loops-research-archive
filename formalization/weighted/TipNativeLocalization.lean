import TipNinePhaseCross
import TelescopeConformalInverse

/-!
# Physical escape from the ninth preimage

The noncentral physical phases return to themselves under the ninth
iterate. Retention of any of their points is incompatible with the
single ninth-preimage localization. A regular precritical anchor inside
the central terminal atom gives a different way to attach new branches.
This is not an identification of the native virtual-block records.
-/

namespace LoopsTipNativeLocalization

open Set Function Topology
open LoopsTipNinePhaseSaturation LoopsTipNinePhaseCross QuadraticEscape
open LoopsQuadraticEscapeFullness LoopsTelescopeConformalInverse
open LoopsTelescopeRamification

noncomputable section

theorem phase_return_nine (c : ℝ) (hc : TipParameter c) (n : ℕ) :
    R c 9 '' D c n = D c n := by
  calc
    _ = D c (n+9) := (iterate_image_comp c n 9 (K c)).symm
    _ = D c (9+n) := by rw [Nat.add_comm n 9]
    _ = _ := phase_iterate_cycle c hc n

/-- The whole noncentral phase, not just its real trace, is outside
the physical ninth preimage of the chosen spine. -/
theorem phase_disjoint_ninth_preimage (c a : ℝ) (hc : TipParameter c)
    (ha : a < 1/10) (n : ℕ) (hn : 0 < n) (hn9 : n < 9) :
    Disjoint (planar (D c n)) (preimage c a 9) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ hz
  change orbit (c:ℂ) 9 (x:ℂ) ∈ planar (I a) at hz
  rw [complex_R] at hz
  have hx' : R c 9 x ∈ D c n := by
    rw [← phase_return_nine c hc n]
    exact ⟨x,hx,rfl⟩
  exact (Set.disjoint_left.mp (phase_outside_spine c a hc ha n hn hn9))
    hx' ((planar_real_mem _ _).mp hz)

theorem actual_retained_phase_forces_escape (A : Set ℂ) (n : ℕ)
    (hn : 0 < n) (hn9 : n < 9) (hx : (P tip n:ℂ) ∈ A) :
    ¬ A ⊆ preimage tip aTip 9 := by
  intro h
  exact (Set.disjoint_left.mp (phase_disjoint_ninth_preimage tip aTip
    tip_parameter aTip_spec.2.1 n hn hn9))
    ⟨P tip n,phase_anchor tip tip_parameter n,rfl⟩ (h hx)

theorem actual_positive_orbit_horizon_escapes (A : Set ℂ) (h : ℕ)
    (hh : 0 < h) (hretain : ∀ n ≤ h, orbit (tip:ℂ) n 0 ∈ A) :
    ¬ A ⊆ preimage tip aTip 9 := by
  apply actual_retained_phase_forces_escape A 1 (by decide) (by decide)
  have h1 : orbit (tip:ℂ) 1 ((0:ℝ):ℂ) ∈ A := by
    simpa only [Complex.ofReal_zero] using hretain 1 (by omega)
  rw [complex_R] at h1
  exact h1

/-- A point strictly inside the positive half of the terminal atom
maps to the critical point in nine regular steps. -/
theorem actual_regular_precritical_anchor :
    ∃ u : ℝ, 0 < u ∧ u < P tip 18 ∧
      orbit (tip:ℂ) 9 (u:ℂ) = 0 ∧
      ∀ j < 9, orbit (tip:ℂ) j (u:ℂ) ≠ 0 := by
  obtain ⟨_,_,_,_,hneg,hpos,hcap⟩ := source_critical_bounds tip tip_parameter
  have h0 : (0:ℝ) ∈ Icc 0 (P tip 18) := ⟨le_rfl,hpos.le⟩
  have hb : P tip 18 ∈ Icc 0 (P tip 18) := ⟨hpos.le,le_rfl⟩
  have hconn : IsPreconnected (R tip 9 '' Icc 0 (P tip 18)) :=
    isPreconnected_Icc.image _ (R_continuous tip 9).continuousOn
  have hstart : P tip 9 ∈ R tip 9 '' Icc 0 (P tip 18) := ⟨0,h0,rfl⟩
  have hend : P tip 18 ∈ R tip 9 '' Icc 0 (P tip 18) :=
    ⟨P tip 18,hb,endpoint_terminal_return tip_parameter⟩
  obtain ⟨u,hu,hu0⟩ := hconn.Icc_subset hstart hend
    (show (0:ℝ) ∈ Icc (P tip 9) (P tip 18) from ⟨hneg.le,hpos.le⟩)
  have hu_pos : 0 < u := by
    by_contra hn
    have he : u=0 := le_antisymm (le_of_not_gt hn) hu.1
    rw [he] at hu0
    exact (ne_of_lt hneg) hu0
  have hu_lt : u < P tip 18 := by
    by_contra hn
    have he : u=P tip 18 := le_antisymm hu.2 (le_of_not_gt hn)
    rw [he,endpoint_terminal_return tip_parameter] at hu0
    exact (ne_of_gt hpos) hu0
  refine ⟨u,hu_pos,hu_lt,?_,?_⟩
  · rw [complex_R,hu0,Complex.ofReal_zero]
  · intro j hj
    rw [complex_R]
    have hp : u ∈ Icc (-(1:ℝ)/32) (1/32) :=
      ⟨by linarith,hu_lt.le.trans hcap.le⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := packet_signs tip tip_parameter u hp
    have hj' : R tip j u ≠ 0 := by
      interval_cases j
      · exact ne_of_gt hu_pos
      · exact ne_of_lt h1
      · exact ne_of_gt h2
      · exact ne_of_gt h3
      · exact ne_of_lt h4
      · exact ne_of_gt h5
      · exact ne_of_lt h6
      · exact ne_of_lt h7
      · exact ne_of_gt h8
    exact_mod_cast hj'

end
end LoopsTipNativeLocalization
