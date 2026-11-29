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
      rw [ht0,hland]
      exact mem_singleton c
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


/-- The two actual inverse radial curves land at the critical point:
continuity at their endpoint follows from the quadratic identity,
without assuming that the two inverse rays have landing records. -/
theorem critical_inverse_ray_lands (c : ℂ) (γ δ : ℝ → ℂ)
    (hγ : ContinuousWithinAt γ (Ici 0) 0) (hγ0 : γ 0 = c)
    (hδ0 : δ 0 = 0)
    (hδ : ∀ t > 0, (δ t)^2+c = γ t) :
    ContinuousWithinAt δ (Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff] at hγ ⊢
  intro ε hε
  obtain ⟨η,hη,hsmall⟩ := hγ (ε^2) (by positivity)
  refine ⟨η,hη,?_⟩
  intro t ht hdist
  have ht' : 0 ≤ t := ht
  by_cases hz : t = 0
  · subst t
    simpa using hε
  have htpos : 0 < t := lt_of_le_of_ne ht' (Ne.symm hz)
  have hh := hsmall ht hdist
  rw [hγ0,dist_eq_norm] at hh
  have he : (δ t)^2 = γ t-c := by linear_combination hδ t htpos
  have hn : ‖δ t‖^2 = ‖γ t-c‖ := by rw [← norm_pow,he]
  have hlt : ‖δ t‖ < ε := by
    by_contra! h
    nlinarith [norm_nonneg (δ t)]
  simpa [hδ0,dist_eq_norm] using hlt

/-- Build the actual lifted radial curve, parameterized by target
radius 1+t. The positive square root gives the selected half-angle;
using -u gives the other one. The endpoint at zero is constructed,
not supplied. -/
theorem critical_inverse_ray_construct (c : ℂ) (B ψ : ℂ → ℂ)
    (u : ℂ) (γ : ℝ → ℂ)
    (hu : ‖u‖ = 1)
    (hB : ∀ z ∉ quadraticFilled c, B (z^2+c) = (B z)^2)
    (hinj : InjOn B (quadraticFilled c)ᶜ)
    (hψ : ∀ w : ℂ, 1 < ‖w‖ → ψ w ∉ quadraticFilled c ∧ B (ψ w) = w)
    (hγ : ContinuousWithinAt γ (Ici 0) 0) (hγ0 : γ 0 = c)
    (hext : ∀ t > 0, γ t ∉ quadraticFilled c)
    (hγB : ∀ t > 0, B (γ t) = ((1+t : ℝ) : ℂ) * u^2) :
    ∃ δ : ℝ → ℂ, δ 0 = 0 ∧ ContinuousWithinAt δ (Ici 0) 0 ∧
      (∀ t > 0, δ t ∉ quadraticFilled c ∧
        B (δ t) = (Real.sqrt (1+t) : ℂ) * u ∧ (δ t)^2+c = γ t) ∧
      δ '' Ioi 0 = exteriorRay c B u := by
  let δ : ℝ → ℂ := fun t => if 0 < t then ψ ((Real.sqrt (1+t) : ℂ)*u) else 0
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hdata (t : ℝ) (ht : 0 < t) :
      δ t ∉ quadraticFilled c ∧ B (δ t) = (Real.sqrt (1+t) : ℂ)*u ∧
        (δ t)^2+c = γ t := by
    have hsq : 1 < Real.sqrt (1+t) :=
      (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by linarith)
    have hnorm : 1 < ‖(Real.sqrt (1+t) : ℂ)*u‖ := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hsq
    obtain ⟨hd,hbd⟩ := hψ _ hnorm
    have hδeq : δ t = ψ ((Real.sqrt (1+t) : ℂ)*u) := if_pos ht
    rw [← hδeq] at hd hbd
    have hfout : (δ t)^2+c ∉ quadraticFilled c :=
      fun h => hd ((quadratic_filled_complete_invariant c (δ t)).1 h)
    have hpow : (Real.sqrt (1+t) : ℂ)^2 = ((1+t : ℝ) : ℂ) := by
      exact_mod_cast (Real.sq_sqrt (by linarith : 0 ≤ 1+t))
    refine ⟨hd,hbd,hinj hfout (hext t ht) ?_⟩
    rw [hB _ hd,hbd,mul_pow,hpow,hγB t ht]
  refine ⟨δ,hδ0,critical_inverse_ray_lands c γ δ hγ hγ0 hδ0
    (fun t ht => (hdata t ht).2.2),hdata,?_⟩
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht' : 0 < t := ht
    have h := hdata t ht'
    exact ⟨h.1,Real.sqrt (1+t),
      (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by linarith),h.2.1⟩
  · rintro ⟨hz,s,hs,hbs⟩
    let t := s^2-1
    have ht : 0 < t := by dsimp [t]; nlinarith
    have hsq : Real.sqrt (1+t) = s := by
      have he : 1+t = s^2 := by dsimp [t]; ring
      rw [he,Real.sqrt_sq_eq_abs,abs_of_pos (by linarith : 0 < s)]
    have h := hdata t ht
    refine ⟨t,ht,hinj h.1 hz ?_⟩
    rw [h.2.1,hsq,hbs]

/-- The actual successor is a closed terminal sheet, not a supplied
connected model component. Its singleton endpoint and its avoidance of
the critical point give the required connected successor data. -/
theorem critical_ray_closed_successor
    (c : ℂ) (γ : ℝ → ℂ) (a b : quadraticFilled c)
    (O : Set (quadraticFilled c))
    (h0 : (0 : ℂ) ∈ quadraticFilled c)
    (hγ : ContinuousOn γ (Ici 0)) (hland : γ 0 = c)
    (hext : ∀ t > 0, γ t ∉ quadraticFilled c)
    (hproper : ∀ M : ℝ, ∃ T : ℝ, ∀ t ≥ T, M < ‖γ t‖)
    (ha : (a : ℂ) ≠ 0) (hb : (b : ℂ) = -(a : ℂ))
    (hOc : IsPreconnected O) (hcl : closure O = O ∪ {b})
    (havoid : (⟨0,h0⟩ : quadraticFilled c) ∉ O) :
    Disjoint (((↑) : quadraticFilled c → ℂ) '' closure O)
      (connectedComponentIn (quadraticFilled c \ {0}) (a : ℂ)) := by
  let A := ((↑) : quadraticFilled c → ℂ) '' closure O
  have hAc : IsPreconnected A :=
    hOc.closure.image _ continuous_subtype_val.continuousOn
  have hAs : A ⊆ quadraticFilled c \ {0} := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z.property,?_⟩
    intro hzero
    have hze : z = (⟨0,h0⟩ : quadraticFilled c) := Subtype.ext hzero
    rw [hcl,hze] at hz
    rcases hz with hz | hz
    · exact havoid hz
    · have he : (⟨0,h0⟩ : quadraticFilled c) = b := hz
      have hc : (0 : ℂ) = (b : ℂ) := congrArg Subtype.val he
      rw [hb] at hc
      exact ha (neg_eq_zero.mp hc.symm)
  have hba : -(a : ℂ) ∈ A := by
    refine ⟨b,?_,hb⟩
    rw [hcl]
    exact Or.inr (mem_singleton b)
  exact critical_ray_successor_singleton c γ a A h0 hγ hland hext hproper
    a.property ha hAc hAs hba


/-- The strict parameter case is an orbit relation on the actual
quadratic, not a property of a supplied separator or model. -/
def CriticalStrictlyPreperiodic (c : ℂ) : Prop :=
  ∃ m p : ℕ, 0 < m ∧ 0 < p ∧ orbit c (m+p) 0 = orbit c m 0 ∧
    ∀ k : ℕ, 0 < k → orbit c k 0 ≠ 0

/-- The particular geometric consequence of the imported Schleicher
critical-value landing theorem and the normalized Böttcher coordinate.
This is a proposition, not a new axiom. -/
def CriticalValueLandedRay (c : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Ici 0) ∧ γ 0 = c ∧
    (∀ t > 0, γ t ∉ quadraticFilled c) ∧
    (∀ M : ℝ, ∃ T : ℝ, ∀ t ≥ T, M < ‖γ t‖)

/-- Every specified index of the actual selected chain has full-carrier
separation in the strictly preperiodic parameter case. The imported
landing theorem is an explicit premise, as are the already established
canonical terminal-sheet/iterate facts. The proof constructs the base
successor from the closure of the actual first inverse sheet and
deletes Q_n itself in the ambient filled-set subtype. This theorem
does not assert any proof-used Wave marking. -/
theorem misiurewicz_selected_separator_all_indices
    (c : ℂ) (hc : CriticalStrictlyPreperiodic c)
    (himport : CriticalStrictlyPreperiodic c → CriticalValueLandedRay c)
    (h0 : (0 : ℂ) ∈ quadraticFilled c)
    (α p : ℕ → quadraticFilled c)
    (O Q L : ℕ → Set (quadraticFilled c)) (H : ℕ)
    (ha : (α 0 : ℂ) ≠ 0) (hopp : (α 1 : ℂ) = -(α 0 : ℂ))
    (hOc : IsPreconnected (O 1))
    (hcl : closure (O 1) = O 1 ∪ {α 1})
    (havoid : (⟨0,h0⟩ : quadraticFilled c) ∉ O 1)
    (hfront : ∀ n < H, frontier (O n) ⊆ {α n})
    (hpO : ∀ n < H, p n ∈ O n)
    (hpQ : ∀ n < H, p n ∈ Q n)
    (hinj : ∀ n < H, InjOn ((quadraticFilledMap c)^[n]) (O n ∪ {α n}))
    (hp : ∀ n < H, ((quadraticFilledMap c)^[n]) (p n) = ⟨0,h0⟩)
    (hα : ∀ n < H, (((quadraticFilledMap c)^[n]) (α n) : ℂ) = (α 0 : ℂ))
    (hL : ∀ n < H, L (n+1) ⊆ O n)
    (hLimage : ∀ n < H, MapsTo ((quadraticFilledMap c)^[n])
      (L (n+1)) (closure (O 1))) :
    ∀ n < H, Disjoint (L (n+1)) (connectedComponentIn (Q n)ᶜ (α n)) := by
  obtain ⟨γ,hγ,hland,hext,hproper⟩ := himport hc
  have hbase := critical_ray_closed_successor c γ (α 0) (α 1) (O 1)
    h0 hγ hland hext hproper ha hopp hOc hcl havoid
  intro n hn
  rw [Set.disjoint_left]
  intro y hy hyC
  let g : quadraticFilled c → ℂ := fun z => (((quadraticFilledMap c)^[n]) z : ℂ)
  have hg : Continuous g := continuous_subtype_val.comp
    ((LoopsStationaryPhysicalItinerary.quadratic_filled_continuous_open c).1.iterate n)
  have hm : MapsTo g ((Q n)ᶜ ∩ (O n ∪ {α n})) (quadraticFilled c \ {0}) := by
    intro z hz
    refine ⟨(((quadraticFilledMap c)^[n]) z).property,?_⟩
    intro hzero
    have he : ((quadraticFilledMap c)^[n]) z = ((quadraticFilledMap c)^[n]) (p n) := by
      rw [hp n hn]
      exact Subtype.ext hzero
    have hzp := hinj n hn hz.2 (Or.inl (hpO n hn)) he
    exact hz.1 (hzp.symm ▸ hpQ n hn)
  have hroot : α n ∈ (Q n)ᶜ := connectedComponentIn_nonempty_iff.mp ⟨y,hyC⟩
  have hgy : g y ∈ ((↑) : quadraticFilled c → ℂ) '' closure (O 1) :=
    ⟨((quadraticFilledMap c)^[n]) y,hLimage n hn hy,rfl⟩
  have hsep : g y ∉ connectedComponentIn (quadraticFilled c \ {0}) (g (α n)) := by
    rw [show g (α n) = (α 0 : ℂ) from hα n hn]
    exact fun h => Set.disjoint_left.mp hbase hgy h
  exact (separator_transport (O n) (Q n)ᶜ (quadraticFilled c \ {0})
    (α n) y g (hfront n hn) hroot (Or.inl (hL n hn hy)) hg.continuousOn hm hsep) hyC

/-- The two access germs are constructed from the actual exterior
coordinate and can both be truncated in any specified open neighborhood
of the critical point. This gives literal confinement of the ray
germs in an embedded neighborhood, not confinement of arbitrary
proof-used Wave portions or identification of their native marking. -/
theorem critical_pair_germs_in_neighborhood (c : ℂ) (B ψ : ℂ → ℂ)
    (u : ℂ) (γ : ℝ → ℂ) (U : Set ℂ)
    (hu : ‖u‖ = 1)
    (hB : ∀ z ∉ quadraticFilled c, B (z^2+c) = (B z)^2)
    (hinj : InjOn B (quadraticFilled c)ᶜ)
    (hψ : ∀ w : ℂ, 1 < ‖w‖ → ψ w ∉ quadraticFilled c ∧ B (ψ w) = w)
    (hγ : ContinuousWithinAt γ (Ici 0) 0) (hγ0 : γ 0 = c)
    (hext : ∀ t > 0, γ t ∉ quadraticFilled c)
    (hγB : ∀ t > 0, B (γ t) = ((1+t : ℝ) : ℂ) * u^2)
    (hUo : IsOpen U) (hU0 : (0 : ℂ) ∈ U) :
    ∃ δ₁ δ₂ : ℝ → ℂ, ∃ ε > 0,
      δ₁ 0 = 0 ∧ δ₂ 0 = 0 ∧
      δ₁ '' Ioi 0 = exteriorRay c B u ∧
      δ₂ '' Ioi 0 = exteriorRay c B (-u) ∧
      Disjoint (δ₁ '' Ioi 0) (δ₂ '' Ioi 0) ∧
      (∀ t : ℝ, 0 < t → t < ε →
        δ₁ t ∈ U \ quadraticFilled c ∧ δ₂ t ∈ U \ quadraticFilled c) := by
  obtain ⟨δ₁,h₁,hc₁,hd₁,hr₁⟩ := critical_inverse_ray_construct c B ψ u γ
    hu hB hinj hψ hγ hγ0 hext hγB
  have hneg : ‖-u‖ = 1 := by simpa using hu
  have hγB' (t : ℝ) (ht : 0 < t) :
      B (γ t) = ((1+t : ℝ) : ℂ)*(-u)^2 := by
    rw [show (-u)^2 = u^2 by ring]
    exact hγB t ht
  obtain ⟨δ₂,h₂,hc₂,hd₂,hr₂⟩ := critical_inverse_ray_construct c B ψ (-u) γ
    hneg hB hinj hψ hγ hγ0 hext hγB'
  have hune : u ≠ 0 := by intro h; simp [h] at hu
  have hdis : Disjoint (δ₁ '' Ioi 0) (δ₂ '' Ioi 0) := by
    rw [hr₁,hr₂]
    exact opposite_rays_disjoint c B u hune
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hUo 0 hU0
  obtain ⟨s,hs,hsclose⟩ := Metric.continuousWithinAt_iff.mp hc₁ r hr
  obtain ⟨t,ht,htclose⟩ := Metric.continuousWithinAt_iff.mp hc₂ r hr
  refine ⟨δ₁,δ₂,min s t,lt_min hs ht,h₁,h₂,hr₁,hr₂,hdis,?_⟩
  intro v hv hvmin
  have hvi : v ∈ Ici (0 : ℝ) := hv.le
  have hvdist : dist v 0 = v := by rw [Real.dist_eq,sub_zero,abs_of_pos hv]
  have h₁r := hsclose hvi (by rw [hvdist]; exact lt_of_lt_of_le hvmin (min_le_left _ _))
  have h₂r := htclose hvi (by rw [hvdist]; exact lt_of_lt_of_le hvmin (min_le_right _ _))
  rw [h₁] at h₁r
  rw [h₂] at h₂r
  exact ⟨⟨hball h₁r,(hd₁ v hv).1⟩,⟨hball h₂r,(hd₂ v hv).1⟩⟩


/-- The two binary substitutions for the Chebyshev tip in the
period-four portrait (3/15,4/15) are explicit rational angles.
Their denominators and the wake inequalities are exact. -/
theorem period_four_tip_angle_certificate :
    (4 : ℚ)/16 + ((3 : ℚ)/15)/16 = 21/80 ∧
    (3 : ℚ)/16 + ((4 : ℚ)/15)/16 = 49/240 ∧
    (1 : ℚ)/7 < 3/15 ∧ (3 : ℚ)/15 < 49/240 ∧
    (49 : ℚ)/240 < 21/80 ∧ (21 : ℚ)/80 < 4/15 ∧
    (4 : ℚ)/15 < 2/7 := by norm_num

/-- The numerator itinerary at denominator 80 is strictly preperiodic
with a four-step initial part and a four-cycle. -/
theorem period_four_tip_angle_orbit :
    (2^4*21 : ℕ) % 80 = 16 ∧
    (2^5*21 : ℕ) % 80 = 32 ∧
    (2^6*21 : ℕ) % 80 = 64 ∧
    (2^7*21 : ℕ) % 80 = 48 ∧
    (2^8*21 : ℕ) % 80 = 16 ∧
    (∀ k : Fin 4, (2^k.val*21 : ℕ) % 80 % 16 ≠ 0) ∧
    (∀ i j : Fin 4, i ≠ j →
      (2^(i.val+4)*21 : ℕ) % 80 ≠ (2^(j.val+4)*21 : ℕ) % 80) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  · intro k
    fin_cases k <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- The actual four phase continua of a period-four tuning are disjoint
once the three successive critical-value sectors are disjoint. This
does not assume the primitive property of the fourth phase. -/
theorem four_phase_disjointness {X : Type*} (F : X → X)
    (Q₀ Q₁ Q₂ Q₃ : Set X)
    (h01 : MapsTo F Q₀ Q₁) (h12 : MapsTo F Q₁ Q₂)
    (h23 : MapsTo F Q₂ Q₃) (h30 : MapsTo F Q₃ Q₀)
    (hd12 : Disjoint Q₁ Q₂) (hd13 : Disjoint Q₁ Q₃)
    (hd23 : Disjoint Q₂ Q₃) :
    Disjoint Q₀ Q₁ ∧ Disjoint Q₀ Q₂ ∧ Disjoint Q₀ Q₃ := by
  refine ⟨?_,?_,?_⟩
  · rw [Set.disjoint_left]
    intro z hz₀ hz₁
    exact Set.disjoint_left.mp hd12 (h01 hz₀) (h12 hz₁)
  · rw [Set.disjoint_left]
    intro z hz₀ hz₂
    exact Set.disjoint_left.mp hd13 (h01 hz₀) (h23 hz₂)
  · rw [Set.disjoint_left]
    intro z hz₀ hz₃
    exact Set.disjoint_left.mp hd12 (h01 (h30 hz₃)) (h12 (h01 hz₀))

/-- The rotation-one-third period-four cycle has two components in
the critical limb and one in each other limb; b=2 is a legitimate
occupancy bound with q>b. The other parabolic bound is automatic,
because [-2,2] represents all residues modulo three. -/
def periodFourLimb (i : Fin 4) : Fin 3 :=
  if i = 3 then 0 else ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

theorem period_four_parabolic_bound :
    (∀ j : Fin 3, (Finset.univ.filter (fun i : Fin 4 => periodFourLimb i = j)).card ≤ 2) ∧
    (2 : ℕ) < 3 ∧
    (∀ j : Fin 3, ∃ k : ℤ, -2 ≤ k ∧ k ≤ 2 ∧ (j.val : ℤ) = k) := by
  refine ⟨?_,by decide,?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j
    refine ⟨j.val,by omega,?_ ,rfl⟩
    have hj := j.isLt
    omega

/-- The component gate is forced by connectedness: a connected set
meeting a component and its outside cannot omit the deleted point. -/
theorem preconnected_crossing_forces_gate {X : Type*} [TopologicalSpace X]
    (J O : Set X) (a x y d : X)
    (hO : O = connectedComponentIn ({a}ᶜ : Set X) d)
    (hJ : IsPreconnected J) (hx : x ∈ J) (hy : y ∈ J)
    (hxO : x ∈ O) (hyO : y ∉ O) :
    a ∈ J := by
  by_contra hn
  have hsub : J ⊆ ({a}ᶜ : Set X) := by
    intro z hz
    intro he
    have hza : z = a := he
    subst z
    exact hn hz
  have hxy := hJ.subset_connectedComponentIn hx hsub hy
  rw [hO] at hxO hyO
  have he := connectedComponentIn_eq hxO
  exact hyO (he ▸ hxy)

/-- Reflection of a point in limb two whose next two images lie in
the critical limb is in the second selected inverse sheet. The
degree-two root count is performed in the actual filled quadratic. -/
theorem period_four_reflected_deep_point (c : ℂ)
    (D O₂ : Set (quadraticFilled c)) (x : quadraticFilled c)
    (hcover : D ⊆ quadraticFilledMap c '' D)
    (hx : x ∉ D)
    (hfx : quadraticFilledMap c x ∈ D)
    (hf₂x : quadraticFilledMap c (quadraticFilledMap c x) ∈ D)
    (hO₂ : O₂ = {z | z ∈ D ∧ quadraticFilledMap c z ∈ D ∧
      quadraticFilledMap c (quadraticFilledMap c z) ∈ D}) :
    ∃ z ∈ O₂, (z : ℂ) = -(x : ℂ) := by
  obtain ⟨z,hz,hfe⟩ := hcover hfx
  have hneq : z ≠ x := fun h => hx (h ▸ hz)
  have he : (z : ℂ)^2+c = (x : ℂ)^2+c :=
    congrArg Subtype.val hfe
  have hp : ((z : ℂ)-(x : ℂ))*((z : ℂ)+(x : ℂ)) = 0 := by
    linear_combination he
  have hneg : (z : ℂ) = -(x : ℂ) := by
    rcases mul_eq_zero.mp hp with h | h
    · exact False.elim (hneq (Subtype.ext (sub_eq_zero.mp h)))
    · linear_combination h
  refine ⟨z,?_,hneg⟩
  rw [hO₂]
  exact ⟨hz,hfe ▸ hfx,by rw [hfe]; exact hf₂x⟩

/-- A connected symmetric candidate shorter critical return of degree
two would have three distinct preimages of the dividing fixed point.
This excludes periods two and three in the actual period-four,
rotation-one-third case. The critical phase point in the candidate is
forced by its invariant critical orbit (proved below). -/
theorem period_four_short_return_three_preimages (c : ℂ)
    (J D O₂ : Set (quadraticFilled c))
    (zero a a₁ a₂ d x : quadraticFilled c)
    (hz : (zero : ℂ) = 0)
    (hD : D = connectedComponentIn ({a}ᶜ : Set (quadraticFilled c)) zero)
    (hO₂ : O₂ = connectedComponentIn ({a₂}ᶜ : Set (quadraticFilled c)) d)
    (hO₂it : O₂ = {z | z ∈ D ∧ quadraticFilledMap c z ∈ D ∧
      quadraticFilledMap c (quadraticFilledMap c z) ∈ D})
    (haD : a ∉ D) (hcover : D ⊆ quadraticFilledMap c '' D)
    (hJc : IsPreconnected J) (hzero : zero ∈ J)
    (hxJ : x ∈ J) (hxD : x ∉ D)
    (hfx : quadraticFilledMap c x ∈ D)
    (hf₂x : quadraticFilledMap c (quadraticFilledMap c x) ∈ D)
    (hsym : ∀ z ∈ J, ∀ w : quadraticFilled c, (w : ℂ) = -(z : ℂ) → w ∈ J)
    (ha₁ : (a₁ : ℂ) = -(a : ℂ))
    (haa₁ : a ≠ a₁) (haa₂ : a ≠ a₂) (ha₁a₂ : a₁ ≠ a₂)
    (hfix : quadraticFilledMap c a = a)
    (hpre₁ : quadraticFilledMap c a₁ = a)
    (hpre₂ : quadraticFilledMap c a₂ = a₁) :
    ∀ m : ℕ, 2 ≤ m →
      ∃ u v w : quadraticFilled c,
        u ∈ J ∧ v ∈ J ∧ w ∈ J ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ((quadraticFilledMap c)^[m]) u = a ∧
        ((quadraticFilledMap c)^[m]) v = a ∧
        ((quadraticFilledMap c)^[m]) w = a := by
  have haJ : a ∈ J := by
    by_cases haz : a = zero
    · exact haz ▸ hzero
    · have hzeroD : zero ∈ D := by
        rw [hD]
        exact mem_connectedComponentIn (by simpa [eq_comm] using haz)
      exact preconnected_crossing_forces_gate J D a zero x zero
        hD hJc hzero hxJ hzeroD hxD
  have ha₁J : a₁ ∈ J := hsym a haJ a₁ ha₁
  obtain ⟨z,hzO,hzne⟩ := period_four_reflected_deep_point c D O₂ x
    hcover hxD hfx hf₂x hO₂it
  have hzJ : z ∈ J := hsym x hxJ z hzne
  have haO : a ∉ O₂ := by
    rw [hO₂it]
    exact fun h => haD h.1
  have ha₂J : a₂ ∈ J := preconnected_crossing_forces_gate J O₂ a₂ z a d
    hO₂ hJc hzJ haJ hzO haO
  intro m hm
  let F := quadraticFilledMap c
  have hF0 : ∀ k : ℕ, F^[k] a = a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; exact hfix
  have hF1 : ∀ k : ℕ, F^[k+1] a₁ = a := by
    intro k
    rw [Function.iterate_succ_apply,hpre₁]
    exact hF0 k
  have hF2 : ∀ k : ℕ, F^[k+2] a₂ = a := by
    intro k
    rw [show k+2 = (k+1)+1 by omega,Function.iterate_succ_apply,hpre₂]
    exact hF1 k
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨a,a₁,a₂,haJ,ha₁J,ha₂J,haa₁,haa₂,ha₁a₂,hF0 _,?_,?_⟩
  · rw [show 2+k = (k+1)+1 by omega]
    exact hF1 _
  · rw [show 2+k = k+2 by omega]
    exact hF2 _

/-- The earlier return orbit necessarily meets the period-four phase
two, not merely a model label: for m=2 use the second critical
iterate, and for m=3 use two successive return steps. -/
theorem period_four_earlier_return_contact (c : ℂ)
    (zero : quadraticFilled c) (Q₀ Q₁ Q₂ Q₃ J : Set (quadraticFilled c))
    (m : ℕ) (hm : m = 2 ∨ m = 3)
    (hzQ : zero ∈ Q₀) (hzJ : zero ∈ J)
    (h01 : MapsTo (quadraticFilledMap c) Q₀ Q₁)
    (h12 : MapsTo (quadraticFilledMap c) Q₁ Q₂)
    (h23 : MapsTo (quadraticFilledMap c) Q₂ Q₃)
    (h30 : MapsTo (quadraticFilledMap c) Q₃ Q₀)
    (hJ : MapsTo ((quadraticFilledMap c)^[m]) J J) :
    (J ∩ Q₂).Nonempty := by
  let F := quadraticFilledMap c
  have h1 : F zero ∈ Q₁ := h01 hzQ
  have h2 : F (F zero) ∈ Q₂ := h12 h1
  rcases hm with rfl | rfl
  · refine ⟨F (F zero),?_,h2⟩
    simpa [F,Function.iterate_succ_apply'] using hJ hzJ
  · have h3 : F (F (F zero)) ∈ Q₃ := h23 h2
    have h4 : F (F (F (F zero))) ∈ Q₀ := h30 h3
    have h5 : F (F (F (F (F zero)))) ∈ Q₁ := h01 h4
    have h6 : F (F (F (F (F (F zero))))) ∈ Q₂ := h12 h5
    refine ⟨F (F (F (F (F (F zero))))),?_,h6⟩
    simpa [F,Function.iterate_succ_apply'] using hJ (hJ hzJ)

end LoopsStationaryCriticalRayPair
