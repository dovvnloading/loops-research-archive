import StationaryCompactContact
import StationaryPhysicalItinerary

/-!
# A common-landing critical ray pair on the actual quadratic carrier

The exterior conjugacy and critical-value landing data are the explicit
interfaces to the imported classical theorems. No choice of a model
tree or of a Wave marking enters the plane cut. In the strictly
preperiodic critical-orbit case the cut meets the filled set only at
the critical point, a stronger assertion than deletion of a little set.
-/

namespace LoopsStationaryCriticalRayPair

open Set Function
open LoopsStationaryFiberDynamics LoopsStationarySeparatorTransport
open LoopsStationaryCompactContact QuadraticEscape

set_option maxHeartbeats 1000000

/-- The actual external ray of a unit direction in a Böttcher
coordinate (without the landing point). The coordinate is only used
on the complement of the actual filled set. -/
def exteriorRay (c : ℂ) (B : ℂ → ℂ) (u : ℂ) : Set ℂ :=
  {z | z ∉ quadraticFilled c ∧
    ∃ t : ℝ, 1 < t ∧ B z = (t : ℂ) * u}

/-- Taking the full quadratic inverse of a radial half-line gives
exactly its two opposite half-angle rays, not one chosen inverse. -/
theorem radial_square_pair (w u : ℂ) :
    (∃ t : ℝ, 1 < t ∧ w^2 = (t : ℂ) * u^2) ↔
    (∃ t : ℝ, 1 < t ∧ w = (t : ℂ) * u) ∨
    (∃ t : ℝ, 1 < t ∧ w = (t : ℂ) * (-u)) := by
  constructor
  · rintro ⟨t, ht, he⟩
    let s := Real.sqrt t
    have hs : 1 < s := by
      dsimp [s]
      exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by simpa using ht)
    have hsq : s^2 = t := Real.sq_sqrt (by linarith)
    have hsqC : (s : ℂ)^2 = (t : ℂ) := by exact_mod_cast hsq
    have heq : w^2 = ((s : ℂ)*u)^2 := by
      rw [mul_pow, hsqC]
      exact he
    have hprod : (w - (s : ℂ)*u) * (w + (s : ℂ)*u) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl ⟨s, hs, sub_eq_zero.mp h⟩
    · exact Or.inr ⟨s, hs, by linear_combination h⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t^2, by nlinarith, ?_⟩
      push_cast
      ring
    · refine ⟨t^2, by nlinarith, ?_⟩
      push_cast
      ring

/-- The exact inverse of the closed critical-value ray is the common
landing point zero and both genuine exterior half-angle rays. -/
theorem critical_value_ray_inverse (c : ℂ) (B : ℂ → ℂ) (u : ℂ)
    (h0 : (0 : ℂ) ∈ quadraticFilled c)
    (hB : ∀ z ∉ quadraticFilled c, B (z^2+c) = (B z)^2) :
    (fun z : ℂ => z^2+c) ⁻¹' (insert c (exteriorRay c B (u^2))) =
      insert 0 (exteriorRay c B u ∪ exteriorRay c B (-u)) := by
  ext z
  change (z^2+c ∈ insert c (exteriorRay c B (u^2))) ↔ _
  simp only [mem_insert_iff, mem_union, exteriorRay, mem_setOf_eq]
  constructor
  · rintro (hz | ⟨hzK, t, ht, he⟩)
    · left
      have hz2 : z^2 = 0 := by linear_combination hz
      rw [pow_two] at hz2
      exact (mul_eq_zero.mp hz2).elim id id
    · have hz : z ∉ quadraticFilled c :=
        fun h => hzK ((quadratic_filled_complete_invariant c z).2 h)
      have h := (radial_square_pair (B z) u).1
        ⟨t, ht, by rw [← hB z hz]; exact he⟩
      rcases h with h | h
      · exact Or.inr (Or.inl ⟨hz,h⟩)
      · exact Or.inr (Or.inr ⟨hz,h⟩)
  · rintro (rfl | h | h)
    · exact Or.inl (by ring)
    · have hz := h.1
      refine Or.inr ⟨fun hK => hz ((quadratic_filled_complete_invariant c z).1 hK), ?_⟩
      rw [hB z hz]
      exact (radial_square_pair (B z) u).2 (Or.inl h.2)
    · have hz := h.1
      refine Or.inr ⟨fun hK => hz ((quadratic_filled_complete_invariant c z).1 hK), ?_⟩
      rw [hB z hz]
      exact (radial_square_pair (B z) u).2 (Or.inr h.2)

/-- The two lifted rays are disjoint in the exterior. -/
theorem opposite_rays_disjoint (c : ℂ) (B : ℂ → ℂ) (u : ℂ)
    (hu : u ≠ 0) :
    Disjoint (exteriorRay c B u) (exteriorRay c B (-u)) := by
  rw [Set.disjoint_left]
  rintro z ⟨_, t, ht, h₁⟩ ⟨_, s, hs, h₂⟩
  have he : ((t+s : ℝ) : ℂ)*u = 0 := by
    push_cast
    linear_combination h₂ - h₁
  have ht' : t+s ≠ 0 := by linarith
  rcases mul_eq_zero.mp he with h | h
  · exact ht' (by exact_mod_cast h)
  · exact hu h

/-- Closedness of a landed ray is derived from its continuous
parametrization and escape at infinity. -/
theorem landed_ray_closed (γ : ℝ → ℂ)
    (hγ : ContinuousOn γ (Ici 0))
    (hproper : ∀ M : ℝ, ∃ T : ℝ, ∀ t ≥ T, M < ‖γ t‖) :
    IsClosed (γ '' Ici 0) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨T,hT⟩ := hproper (‖x‖+2)
  let A := γ '' Icc 0 (max T 0)
  have hA : IsClosed A :=
    (isCompact_Icc.image_of_continuousOn (hγ.mono (fun _ ht => ht.1))).isClosed
  have hxA : x ∈ closure A := by
    apply mem_closure_iff.mpr
    intro W hW hxW
    obtain ⟨y,hyW,hyR⟩ := mem_closure_iff.mp hx
      (W ∩ Metric.ball x 1) (hW.inter Metric.isOpen_ball)
      ⟨hxW,Metric.mem_ball_self zero_lt_one⟩
    rcases hyR with ⟨t,ht,rfl⟩
    have hsmall : ‖γ t‖ < ‖x‖+2 := by
      have hd : ‖γ t-x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hyW.2
      have hn := norm_add_le (γ t-x) x
      rw [sub_add_cancel] at hn
      linarith
    have htT : t ≤ max T 0 := by
      by_contra! h
      have hbig := hT t (le_trans (le_max_left T 0) h.le)
      linarith
    exact ⟨γ t, hyW.1, ⟨t,⟨ht,htT⟩,rfl⟩⟩
  rw [hA.closure_eq] at hxA
  rcases hxA with ⟨t,ht,rfl⟩
  exact ⟨t,ht.1,rfl⟩

/-- A critical-value landing ray meets the genuine filled set exactly
at the critical value. In the full inverse the only such contact is
zero; this does not require a relative neighborhood of zero in Q. -/
theorem critical_ray_pair_singleton_contact (c : ℂ) (R : Set ℂ)
    (h0 : (0 : ℂ) ∈ quadraticFilled c)
    (hR : R ∩ quadraticFilled c = {c}) :
    ((fun z : ℂ => z^2+c) ⁻¹' R) ∩ quadraticFilled c = {0} := by
  ext z
  constructor
  · rintro ⟨hz,hK⟩
    have hh : z^2+c ∈ R ∩ quadraticFilled c :=
      ⟨hz,(quadratic_filled_complete_invariant c z).2 hK⟩
    rw [hR] at hh
    have he : z^2+c = c := hh
    have hz2 : z^2 = 0 := by linear_combination he
    rw [pow_two] at hz2
    exact mem_singleton_iff.mpr ((mul_eq_zero.mp hz2).elim id id)
  · intro hz
    have he : z = 0 := hz
    subst z
    have hc : c ∈ R ∩ quadraticFilled c := hR.symm ▸ mem_singleton c
    exact ⟨by simpa using hc.1,h0⟩

/-- This is separation in the plane complement of the full ray pair,
not just in a filled-set component or in a chosen inverse sheet. -/
theorem critical_ray_pair_plane_separator (c : ℂ) (R : Set ℂ) (a : ℂ)
    (hRcl : IsClosed R) (hRc : IsPreconnected R) (hc : c ∈ R)
    (hunb : ∀ M : ℝ, ∃ z ∈ R, M < ‖z‖)
    (ha : a^2+c ∉ R) (hne : a ≠ 0) :
    -a ∉ connectedComponentIn (((fun z : ℂ => z^2+c) ⁻¹' R)ᶜ) a := by
  apply quadratic_reflected_separator_of_unbounded_cut c _ R a ha hne
    hRc hRcl hc hunb
  rw [Set.disjoint_left]
  rintro w hw ⟨z,hz,rfl⟩
  exact hz hw

/-- The closed landed ray is constructed from its real parameter;
its full inverse cuts the entire filled carrier at the singleton zero.
The hypotheses on the parameterization are the geometric content of
the imported critical-value ray landing and Böttcher coordinate. -/
theorem landed_critical_ray_singleton_separator (c : ℂ) (γ : ℝ → ℂ) (a : ℂ)
    (h0 : (0 : ℂ) ∈ quadraticFilled c)
    (hγ : ContinuousOn γ (Ici 0)) (hland : γ 0 = c)
    (hext : ∀ t > 0, γ t ∉ quadraticFilled c)
    (hproper : ∀ M : ℝ, ∃ T : ℝ, ∀ t ≥ T, M < ‖γ t‖)
    (ha : a ∈ quadraticFilled c) (hne : a ≠ 0) :
    -a ∉ connectedComponentIn (quadraticFilled c \ {0}) a := by
  let R := γ '' Ici 0
  have hRcl := landed_ray_closed γ hγ hproper
  have hRc : IsPreconnected R := isPreconnected_Ici.image γ hγ
  have hc : c ∈ R := ⟨0,mem_Ici.mpr le_rfl,hland⟩
  have hR : R ∩ quadraticFilled c = {c} := by
    ext z
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hK⟩
      have ht0 : t = 0 := by
        by_contra hn
        exact hext t (lt_of_le_of_ne ht (Ne.symm hn)) hK
      simpa [ht0] using (mem_singleton c : c ∈ ({c} : Set ℂ))
    · intro hz
      have he : z = c := hz
      subst z
      have hK := (quadratic_filled_complete_invariant c 0).2 h0
      exact ⟨hc,by simpa using hK⟩
  have hu (M : ℝ) : ∃ z ∈ R, M < ‖z‖ := by
    obtain ⟨T,hT⟩ := hproper M
    exact ⟨γ (max T 0),⟨max T 0,le_max_right T 0,rfl⟩,hT _ (le_max_left T 0)⟩
  let C := (fun z : ℂ => z^2+c) ⁻¹' R
  have hcontact : C ∩ quadraticFilled c = {0} :=
    critical_ray_pair_singleton_contact c R h0 hR
  have hsub : quadraticFilled c \ {0} ⊆ Cᶜ := by
    intro z hz hzC
    exact hz.2 (hcontact ▸ (show z ∈ C ∩ quadraticFilled c from ⟨hzC,hz.1⟩))
  have haret : a ∈ quadraticFilled c \ {0} := ⟨ha,by simpa using hne⟩
  have hs := critical_ray_pair_plane_separator c R a hRcl hRc hc hu (hsub haret) hne
  intro hn
  exact hs (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn haret)
    ((connectedComponentIn_subset _ _).trans hsub) hn)

/-- The whole connected successor on the opposite side is separated
from the dividing point by zero itself. Thus any larger deleted little
continuum containing zero also separates it. -/
theorem critical_ray_successor_singleton (c : ℂ) (γ : ℝ → ℂ)
    (a : ℂ) (A : Set ℂ)
    (h0 : (0 : ℂ) ∈ quadraticFilled c)
    (hγ : ContinuousOn γ (Ici 0)) (hland : γ 0 = c)
    (hext : ∀ t > 0, γ t ∉ quadraticFilled c)
    (hproper : ∀ M : ℝ, ∃ T : ℝ, ∀ t ≥ T, M < ‖γ t‖)
    (ha : a ∈ quadraticFilled c) (hne : a ≠ 0)
    (hAc : IsPreconnected A) (hAs : A ⊆ quadraticFilled c \ {0})
    (hopp : -a ∈ A) :
    Disjoint A (connectedComponentIn (quadraticFilled c \ {0}) a) :=
  connected_successor_avoids_component _ A a (-a) hAc hAs hopp
    (landed_critical_ray_singleton_separator c γ a h0 hγ hland hext hproper ha hne)

/-- Transport the sharper singleton deletion along an actual iterate on
a terminal inverse sheet of the genuine filled set. The closed-sheet
injectivity, endpoint transport and successor image are the already
proved canonical chain data. No point outside that sheet can bypass
the selected critical predecessor. -/
theorem canonical_critical_predecessor_singleton
    (c : ℂ) (γ : ℝ → ℂ) (a : ℂ) (A : Set ℂ)
    (h0 : (0 : ℂ) ∈ quadraticFilled c)
    (hγ : ContinuousOn γ (Ici 0)) (hland : γ 0 = c)
    (hext : ∀ t > 0, γ t ∉ quadraticFilled c)
    (hproper : ∀ M : ℝ, ∃ T : ℝ, ∀ t ≥ T, M < ‖γ t‖)
    (ha : a ∈ quadraticFilled c) (hne : a ≠ 0)
    (hAc : IsPreconnected A) (hAs : A ⊆ quadraticFilled c \ {0})
    (hopp : -a ∈ A)
    (n : ℕ) (O : Set (quadraticFilled c)) (p b y : quadraticFilled c)
    (hfront : frontier O ⊆ {b}) (hpb : b ≠ p) (hpO : p ∈ O)
    (hyO : y ∈ O)
    (hinj : InjOn ((quadraticFilledMap c)^[n]) (O ∪ {b}))
    (hp : ((quadraticFilledMap c)^[n]) p = ⟨0,h0⟩)
    (hb : (((quadraticFilledMap c)^[n]) b : ℂ) = a)
    (hy : (((quadraticFilledMap c)^[n]) y : ℂ) ∈ A) :
    y ∉ connectedComponentIn ({p}ᶜ : Set (quadraticFilled c)) b := by
  let g : quadraticFilled c → ℂ := fun z => (((quadraticFilledMap c)^[n]) z : ℂ)
  have hg : Continuous g := continuous_subtype_val.comp
    ((LoopsStationaryPhysicalItinerary.quadratic_filled_continuous_open c).1.iterate n)
  have hm : MapsTo g (({p}ᶜ : Set (quadraticFilled c)) ∩ (O ∪ {b}))
      (quadraticFilled c \ {0}) := by
    intro z hz
    refine ⟨(((quadraticFilledMap c)^[n]) z).property,?_⟩
    intro hzero
    have he : ((quadraticFilledMap c)^[n]) z = ((quadraticFilledMap c)^[n]) p := by
      rw [hp]
      apply Subtype.ext
      exact hzero
    exact hz.1 (hinj hz.2 (Or.inl hpO) he)
  have hsep := critical_ray_successor_singleton c γ a A h0 hγ hland hext hproper
    ha hne hAc hAs hopp
  apply separator_transport O ({p}ᶜ) (quadraticFilled c \ {0}) b y g
    hfront (by simpa using hpb) (Or.inl hyO) hg.continuousOn hm
  change g y ∉ connectedComponentIn (quadraticFilled c \ {0}) (g b)
  rw [show g b = a from hb]
  exact fun h => Set.disjoint_left.mp hsep hy h

end LoopsStationaryCriticalRayPair
