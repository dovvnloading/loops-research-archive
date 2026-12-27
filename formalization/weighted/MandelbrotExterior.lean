import MandelbrotConnected
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The exterior map of the archive's Mandelbrot set

There is a holomorphic bijection from the complement of `QuadraticTwinMLC.mandelbrot` onto the
outside of the unit disc.  Its logarithmic modulus is the archive's `parameterEscape`, it has no
critical point, and it is asymptotic to the identity at infinity.  Nothing is assumed.

1. The set of parameters that do not escape is connected (`MandelbrotConnected`) and contains all
   zeros of all iterates of the critical value.  So `orbit c n c / c ^ 2 ^ n` has a continuous
   logarithm on the escaping parameters that vanishes at infinity (`exists_log`).
2. Divided by `2 ^ n`, these logarithms converge geometrically above every positive escape rate
   (`exists_limit_log`).  The limit `A` gives the map `c * exp (A c)`.
3. A collision `Φ a = Φ b`, or a critical point, forces another one with a larger escape rate
   (`collision_propagates`).  There are none near infinity, so there are none
   (`dslope_ne_zero`).
4. The image is open and closed in the outside of the disc (`surjOn_outside`).
-/

open Set Filter Topology QuadraticEscape

namespace MandelbrotExterior

open MandelbrotConnected

/-- The orbit of an escaping parameter grows at least like the squaring map. -/
theorem norm_orbit_lower {c : ℂ} (hc : 3 ≤ ‖c‖) (n : ℕ) :
    (2 / 3 * ‖c‖) ^ 2 ^ n ≤ 2 / 3 * ‖orbit c n c‖ ∧ ‖c‖ ≤ ‖orbit c n c‖ := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    set q := ‖orbit c n c‖ with hq
    have h3 : q ^ 2 - ‖c‖ ≤ ‖orbit c (n + 1) c‖ := by
      have h := norm_sub_le (orbit c n c ^ 2 + c) c
      rw [add_sub_cancel_right, norm_pow] at h
      change q ^ 2 - ‖c‖ ≤ ‖orbit c n c ^ 2 + c‖
      linarith
    have h4 : 2 / 3 * q ^ 2 ≤ ‖orbit c (n + 1) c‖ := by nlinarith
    refine ⟨?_, by nlinarith⟩
    calc (2 / 3 * ‖c‖) ^ 2 ^ (n + 1) = ((2 / 3 * ‖c‖) ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (2 / 3 * q) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ _ := by nlinarith

theorem log_le_parameterEscape {c : ℂ} (hc : 3 ≤ ‖c‖) :
    Real.log (2 / 3 * ‖c‖) ≤ parameterEscape c := by
  refine ge_of_tendsto (escape_tendsto c c) (Eventually.of_forall fun n => ?_)
  obtain ⟨h1, h2⟩ := norm_orbit_lower hc n
  have h3 : (2 / 3 * ‖c‖) ^ 2 ^ n ≤ size (orbit c n c) :=
    (h1.trans (by linarith [norm_nonneg (orbit c n c)])).trans (norm_le_size _)
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : weight n * (2 : ℝ) ^ n = 1 := by
    rw [weight, ← mul_pow]; norm_num
  have h6 := mul_le_mul_of_nonneg_left h4 (weight_pos n).le
  push_cast at h6
  rw [← mul_assoc, h5, one_mul] at h6
  exact h6

theorem norm_le_three_of_zero (c : ℂ) (h : parameterEscape c = 0) : ‖c‖ ≤ 3 := by
  by_contra h3
  have h1 := log_le_parameterEscape (not_le.1 h3).le
  have h2 : 0 < Real.log (2 / 3 * ‖c‖) := Real.log_pos (by linarith [not_le.1 h3])
  linarith

theorem tendsto_parameterEscape : Tendsto parameterEscape (Bornology.cobounded ℂ) atTop := by
  have h1 : Tendsto (fun c : ℂ => Real.log (2 / 3 * ‖c‖)) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with c hc
  exact log_le_parameterEscape hc

theorem differentiable_critical (n : ℕ) : Differentiable ℂ fun c => orbit c n c := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih => exact (ih.pow 2).add differentiable_id

/-- An escaping parameter lies in an unbounded connected set of parameters that escape at
least as fast: a bounded component would violate the maximum principle for the iterates. -/
theorem exists_unbounded {c : ℂ} {s : ℝ} (hs : 0 ≤ s) (hc : s < parameterEscape c) :
    ∃ T : Set ℂ, IsPreconnected T ∧ c ∈ T ∧ (∀ x ∈ T, s < parameterEscape x) ∧
      ¬ Bornology.IsBounded T := by
  set Ω : Set ℂ := {x | s < parameterEscape x} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const parameterEscape_continuous
  set T := connectedComponentIn Ω c with hT
  have hcT : c ∈ T := mem_connectedComponentIn hc
  have hTo : IsOpen T := hΩo.connectedComponentIn
  have hTΩ : T ⊆ Ω := connectedComponentIn_subset _ _
  refine ⟨T, isPreconnected_connectedComponentIn, hcT, fun x hx => hTΩ hx, fun hb => ?_⟩
  have hfr : ∀ x ∈ frontier T, parameterEscape x ≤ s := by
    intro x hx
    by_contra h
    have hxΩ : x ∈ Ω := not_le.1 h
    have hsub : connectedComponentIn Ω x ∩ T = ∅ ∨ x ∈ T := by
      rcases (connectedComponentIn Ω x ∩ T).eq_empty_or_nonempty with h1 | ⟨y, hy1, hy2⟩
      · exact Or.inl h1
      · right
        have e1 := connectedComponentIn_eq hy1
        have e2 := connectedComponentIn_eq hy2
        rw [hT, e2, ← e1]
        exact mem_connectedComponentIn hxΩ
    rcases hsub with h1 | h1
    · have h2 : (connectedComponentIn Ω x) ∈ 𝓝 x :=
        hΩo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxΩ)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hx) _ h2
      exact (Set.eq_empty_iff_forall_notMem.1 h1 y ⟨hy1, hy2⟩).elim
    · exact hx.2 (hTo.interior_eq.symm ▸ h1)
  obtain ⟨C, hC⟩ := hb.closure.exists_norm_le
  set ε := (parameterEscape c - s) / 4 with hε
  have hε0 : 0 < ε := by simp only [hε]; linarith
  obtain ⟨N, hN⟩ := escape_uniform C ε hε0
  have hw := weight_pos N
  have hfrb : ∀ x ∈ frontier T, ‖orbit x N x‖ ≤ Real.exp ((s + ε) / weight N) := by
    intro x hx
    have h1 := (abs_lt.1 (hN N le_rfl x x (hC x (frontier_subset_closure hx)))).2
    have h2 := hfr x hx
    have h3 : weight N * logSize (orbit x N x) ≤ s + ε := by
      change approx x x N ≤ _
      change approx x x N - parameterEscape x < ε at h1
      linarith
    have h4 : logSize (orbit x N x) ≤ (s + ε) / weight N := by
      rw [le_div_iff₀ hw]; linarith
    exact (norm_le_size _).trans ((Real.log_le_iff_le_exp (size_pos _)).1 h4)
  have hcb := Complex.norm_le_of_forall_mem_frontier_norm_le hb
    ((differentiable_critical N).diffContOnCl) hfrb (subset_closure hcT)
  have h1 : size (orbit c N c) ≤ Real.exp ((s + ε) / weight N) :=
    max_le (Real.one_le_exp (by positivity)) hcb
  have h2 : logSize (orbit c N c) ≤ (s + ε) / weight N :=
    (Real.log_le_iff_le_exp (size_pos _)).2 h1
  have h3 : approx c c N ≤ s + ε := by
    rw [le_div_iff₀ hw] at h2
    unfold approx; linarith
  have h4 := (abs_lt.1 (hN N le_rfl c c (hC c (subset_closure hcT)))).1
  change -ε < approx c c N - parameterEscape c at h4
  linarith

/-- A continuous function that takes values in `2πiℤ` and tends to zero at infinity vanishes. -/
theorem eq_zero_of_log {s : ℝ} (hs : 0 ≤ s) {e : ℂ → ℂ}
    (he : ContinuousOn e {c | s < parameterEscape c})
    (h1 : ∀ c, s < parameterEscape c → Complex.exp (e c) = 1)
    (h0 : Tendsto e (Bornology.cobounded ℂ) (𝓝 0)) :
    ∀ c, s < parameterEscape c → e c = 0 := by
  intro c hc
  obtain ⟨T, hT, hcT, hTs, hTu⟩ := exists_unbounded hs hc
  have hev : ∀ᶠ x in Bornology.cobounded ℂ, ‖e x‖ < 2 * Real.pi := by
    have := h0.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨x, hxT, hx⟩ : ∃ x ∈ T, ‖e x‖ < 2 * Real.pi := by
    by_contra h
    push Not at h
    refine hTu ?_
    rw [Bornology.isBounded_def]
    filter_upwards [hev] with x hx hxT
    exact absurd hx (not_lt.2 (h x hxT))
  rw [eq_of_exp_eq_one hT (he.mono hTs) (fun y hy => h1 y (hTs y hy)) hcT hxT]
  exact eq_zero_of_exp_eq_one (h1 x (hTs x hxT)) hx

open Polynomial in
/-- The `n`-th iterate of the critical value is a product of `2 ^ n` linear factors in the
parameter. -/
theorem exists_parameter_factors (n : ℕ) : ∃ m : Multiset ℂ, Multiset.card m = 2 ^ n ∧
    ∀ c, orbit c n c = (m.map fun a => c - a).prod := by
  have h : ∃ p : ℂ[X], p.Monic ∧ p.natDegree = 2 ^ n ∧ ∀ c, p.eval c = orbit c n c := by
    induction n with
    | zero => exact ⟨X, monic_X, by simp, fun c => by simp [orbit]⟩
    | succ n ih =>
      obtain ⟨p, hp, hd, he⟩ := ih
      have hlt : (X : ℂ[X]).degree < (p ^ 2).degree := by
        rw [degree_eq_natDegree (hp.pow 2).ne_zero, degree_X, natDegree_pow, hd]
        exact_mod_cast (by have := Nat.one_le_two_pow (n := n); omega : 1 < 2 * 2 ^ n)
      refine ⟨p ^ 2 + X, (hp.pow 2).add_of_left hlt, ?_, fun c => by simp [orbit, he]⟩
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_pow, hd, pow_succ, mul_comm]
  obtain ⟨p, hp, hd, he⟩ := h
  have hs := IsAlgClosed.splits p
  refine ⟨p.roots, by rw [← hd, hs.natDegree_eq_card_roots], fun c => ?_⟩
  rw [← he c]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hp]
  simp [eval_multiset_prod, Multiset.map_map]

theorem ne_zero_of_escape {c : ℂ} (h : 0 < parameterEscape c) : c ≠ 0 := by
  rintro rfl
  have h1 := parameterEscape_critical 0
  change parameterEscape 0 = 2 * parameterEscape 0 at h1
  linarith

theorem orbit_ne_zero {c : ℂ} (h : 0 < parameterEscape c) (n : ℕ) : orbit c n c ≠ 0 := by
  intro h0
  have h1 := escape_of_orbit_eq_zero h0
  have h2 := parameterEscape_critical c
  change parameterEscape c ≤ _ at h1
  linarith

theorem eventually_level (s : ℝ) : ∀ᶠ c in Bornology.cobounded ℂ, s < parameterEscape c :=
  tendsto_parameterEscape.eventually_gt_atTop s

/-- Above every positive level, `orbit c n c / c ^ 2 ^ n` has a continuous logarithm that
tends to zero at infinity.  This uses that the parameters that do not escape form a
connected set. -/
theorem exists_level_log (hconn : IsPreconnected {c : ℂ | parameterEscape c = 0}) (n : ℕ)
    {s : ℝ} (hs : 0 < s) : ∃ l : ℂ → ℂ, ContinuousOn l {c | s < parameterEscape c} ∧
      (∀ c, s < parameterEscape c → Complex.exp (l c) = orbit c n c / c ^ 2 ^ n) ∧
      Tendsto l (Bornology.cobounded ℂ) (𝓝 0) := by
  set D : Set ℂ := {c : ℂ | parameterEscape c = 0} with hD
  have h0 : (0 : ℂ) ∈ D := by
    by_contra h
    exact ne_zero_of_escape (lt_of_le_of_ne (escape_nonneg 0 0) (Ne.symm h)) rfl
  have hDcomp : IsCompact D :=
    (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
      (isClosed_eq parameterEscape_continuous continuous_const) fun c hc =>
        mem_closedBall_zero_iff.2 (norm_le_three_of_zero c hc)
  have hdisj : Disjoint D {c | s ≤ parameterEscape c} := by
    rw [Set.disjoint_left]
    intro c hc hc'
    have h1 : parameterEscape c = 0 := hc
    have h2 : s ≤ parameterEscape c := hc'
    linarith
  obtain ⟨d, hd0, hd⟩ := hdisj.exists_thickenings hDcomp
    (isClosed_le continuous_const parameterEscape_continuous)
  have hdist : ∀ a ∈ D, ∀ z ∈ {c | s < parameterEscape c}, d ≤ ‖z - a‖ := by
    intro a ha z hz
    by_contra hcon
    refine Set.disjoint_left.1 hd (Metric.mem_thickening_iff.2 ⟨a, ha, ?_⟩)
      (Metric.self_subset_thickening hd0 _ (show s ≤ parameterEscape z from le_of_lt hz))
    rw [dist_eq_norm]; exact not_le.1 hcon
  obtain ⟨m, hm1, hm2⟩ := exists_parameter_factors n
  have hmD : ∀ a ∈ m, a ∈ D := by
    intro a ha
    by_contra h
    refine orbit_ne_zero (lt_of_le_of_ne (escape_nonneg a a) (Ne.symm h)) n ?_
    rw [hm2]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)
  obtain ⟨l, hl1, hl2, hl3⟩ := hasLog_multiset hconn h0 hd0 hdist m hmD
  refine ⟨l, hl1, fun c hc => by rw [hl2 c hc, hm1, hm2], hl3.mono_left ?_⟩
  exact le_inf le_rfl (le_principal_iff.2 (eventually_level s))

/-- The logarithms at different levels agree, so there is one on all escaping parameters. -/
theorem exists_log (hconn : IsPreconnected {c : ℂ | parameterEscape c = 0}) (n : ℕ) :
    ∃ l : ℂ → ℂ, ContinuousOn l {c | 0 < parameterEscape c} ∧
      (∀ c, 0 < parameterEscape c → Complex.exp (l c) = orbit c n c / c ^ 2 ^ n) ∧
      Tendsto l (Bornology.cobounded ℂ) (𝓝 0) := by
  classical
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose l hl1 hl2 hl3 using fun k : ℕ => exists_level_log hconn n (hpos k)
  have hagree : ∀ (j k : ℕ) (c : ℂ), 1 / ((j : ℝ) + 1) < parameterEscape c →
      1 / ((k : ℝ) + 1) < parameterEscape c → l j c = l k c := by
    intro j k c hj hk
    set s := max (1 / ((j : ℝ) + 1)) (1 / ((k : ℝ) + 1)) with hs
    have hj' : ∀ x, s < parameterEscape x → 1 / ((j : ℝ) + 1) < parameterEscape x :=
      fun x hx => (le_max_left _ _).trans_lt hx
    have hk' : ∀ x, s < parameterEscape x → 1 / ((k : ℝ) + 1) < parameterEscape x :=
      fun x hx => (le_max_right _ _).trans_lt hx
    refine sub_eq_zero.1 (eq_zero_of_log (e := fun x => l j x - l k x)
      ((hpos j).le.trans (le_max_left _ _))
      (((hl1 j).mono hj').sub ((hl1 k).mono hk')) (fun x hx => ?_)
      (by simpa using (hl3 j).sub (hl3 k)) c (max_lt hj hk))
    have hx0 : 0 < parameterEscape x := (hpos j).trans (hj' x hx)
    rw [Complex.exp_sub, hl2 j x (hj' x hx), hl2 k x (hk' x hx)]
    exact div_self (div_ne_zero (orbit_ne_zero hx0 n) (pow_ne_zero _ (ne_zero_of_escape hx0)))
  have hex : ∀ c, ∃ k : ℕ, 0 < parameterEscape c → 1 / ((k : ℝ) + 1) < parameterEscape c := by
    intro c
    by_cases h : 0 < parameterEscape c
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose κ hκ using hex
  have hE : ∀ (k : ℕ) (c : ℂ), 1 / ((k : ℝ) + 1) < parameterEscape c → l (κ c) c = l k c := fun k c hc =>
    hagree _ _ c (hκ c ((hpos k).trans hc)) hc
  refine ⟨fun c => l (κ c) c, fun a ha => ?_, fun c hc => hl2 _ c (hκ c hc), ?_⟩
  · have hopen : IsOpen {c | 1 / ((κ a : ℝ) + 1) < parameterEscape c} :=
      isOpen_lt continuous_const parameterEscape_continuous
    have hmem := hopen.mem_nhds (hκ a ha)
    refine (((hl1 (κ a)).continuousAt hmem).congr ?_).continuousWithinAt
    filter_upwards [hmem] with c hc using (hE _ c hc).symm
  · refine (hl3 0).congr' ?_
    filter_upwards [eventually_level (1 / (((0 : ℕ) : ℝ) + 1))] with c hc using (hE 0 c hc).symm

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem differentiableAt_of_exp {l q : ℂ → ℂ} {a : ℂ} (hl : ContinuousAt l a)
    (hq : DifferentiableAt ℂ q a) (h : ∀ᶠ c in 𝓝 a, Complex.exp (l c) = q c) :
    DifferentiableAt ℂ l a := by
  have hqa : q a ≠ 0 := by rw [← h.self_of_nhds]; exact Complex.exp_ne_zero _
  have h1 : ∀ᶠ c in 𝓝 a, ‖l c - l a‖ < Real.pi := by
    have : Tendsto (fun c => ‖l c - l a‖) (𝓝 a) (𝓝 ‖l a - l a‖) := (hl.sub_const (l a)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds Real.pi_pos)
  have h2 : (fun c => Complex.log (q c / q a) + l a) =ᶠ[𝓝 a] l := by
    filter_upwards [h, h1] with c hc hc1
    have h3 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hc1))
    rw [← hc, ← h.self_of_nhds, ← Complex.exp_sub, Complex.log_exp h3.1 h3.2.le]
    ring
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h2.symm
  refine (DifferentiableAt.clog (hq.div_const _) ?_).add_const _
  rw [div_self hqa]; simp

theorem ratio_le_of_far {c : ℂ} (hc : 3 ≤ ‖c‖) (n : ℕ) :
    ‖c / orbit c n c ^ 2‖ ≤ 1 / ‖c‖ := by
  have h := (norm_orbit_lower hc n).2
  have h0 : 0 < ‖c‖ := by linarith
  have h1 : 0 < ‖orbit c n c‖ := h0.trans_le h
  rw [norm_div, norm_pow, div_le_div_iff₀ (by positivity) h0]
  nlinarith

/-- Above a positive level the correction terms become small uniformly. -/
theorem exists_ratio_le {s : ℝ} (hs : 0 < s) : ∃ N : ℕ, ∀ n ≥ N, ∀ c, s < parameterEscape c →
    ‖c / orbit c n c ^ 2‖ ≤ 1 / 2 := by
  obtain ⟨N₁, hN₁⟩ := escape_uniform 3 (s / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (weight_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < s / 4 by linarith)))
  refine ⟨max N₁ N₂, fun n hn c hc => ?_⟩
  rcases le_total 3 ‖c‖ with h3 | h3
  · refine (ratio_le_of_far h3 n).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have h1 := (abs_lt.1 (hN₁ n ((le_max_left _ _).trans hn) c c h3)).1
    change -(s / 2) < approx c c n - parameterEscape c at h1
    have h2 := hN₂ n ((le_max_right _ _).trans hn)
    have hw := weight_pos n
    have h4 : 2 < logSize (orbit c n c) := by
      have h5 : s / 2 < weight n * logSize (orbit c n c) := by
        change s / 2 < approx c c n; linarith
      by_contra h
      nlinarith [not_lt.1 h]
    have h5 : Real.exp 2 < size (orbit c n c) := (Real.lt_log_iff_exp_lt (size_pos _)).1 h4
    have h6 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h7 : 3 < ‖orbit c n c‖ := by
      rcases lt_max_iff.1 (h6.trans_lt h5) with h | h
      · norm_num at h
      · exact h
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    nlinarith

theorem tendsto_ratio_zero (n : ℕ) :
    Tendsto (fun c : ℂ => c / orbit c n c ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun c : ℂ => 1 / ‖c‖) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3] with c hc
  exact ratio_le_of_far hc n

theorem continuous_critical (n : ℕ) : Continuous fun c => orbit c n c :=
  (differentiable_critical n).continuous

/-- Above a positive level, the logarithms of consecutive iterates satisfy the recursion that
the squaring map suggests, with the principal logarithm of the correction. -/
theorem log_step_level {E : ℕ → ℂ → ℂ}
    (hE1 : ∀ n, ContinuousOn (E n) {c | 0 < parameterEscape c})
    (hE2 : ∀ n c, 0 < parameterEscape c → Complex.exp (E n c) = orbit c n c / c ^ 2 ^ n)
    (hE3 : ∀ n, Tendsto (E n) (Bornology.cobounded ℂ) (𝓝 0)) {s : ℝ} (hs : 0 < s) {n : ℕ}
    (hn : ∀ c, s < parameterEscape c → ‖c / orbit c n c ^ 2‖ ≤ 1 / 2) :
    ∀ c, s < parameterEscape c →
      E (n + 1) c = 2 * E n c + Complex.log (1 + c / orbit c n c ^ 2) := by
  have hsub : ∀ c, s < parameterEscape c → 0 < parameterEscape c := fun c hc => hs.trans hc
  have hslit : ∀ c, s < parameterEscape c → 1 + c / orbit c n c ^ 2 ∈ Complex.slitPlane := by
    intro c hc
    refine mem_slitPlane_of_near_one ?_
    rw [add_sub_cancel_left]
    exact (hn c hc).trans_lt (by norm_num)
  have key := eq_zero_of_log (s := s)
    (e := fun c => E (n + 1) c - (2 * E n c + Complex.log (1 + c / orbit c n c ^ 2))) hs.le
    ?_ (fun c hc => ?_) ?_
  · intro c hc
    exact sub_eq_zero.1 (key c hc)
  · refine ((hE1 (n + 1)).mono hsub).sub ((continuousOn_const.mul ((hE1 n).mono hsub)).add ?_)
    refine ContinuousOn.clog (continuousOn_const.add ?_) hslit
    exact continuousOn_id.div ((continuous_critical n).pow 2).continuousOn
      fun c hc => pow_ne_zero _ (orbit_ne_zero (hsub c hc) n)
  · have hc0 := hsub c hc
    have h1 := orbit_ne_zero hc0 n
    have h2 := orbit_ne_zero hc0 (n + 1)
    have h3 := ne_zero_of_escape hc0
    have h4 := Complex.slitPlane_ne_zero (hslit c hc)
    have h5 : orbit c (n + 1) c / c ^ 2 ^ (n + 1) =
        (orbit c n c / c ^ 2 ^ n) ^ 2 * (1 + c / orbit c n c ^ 2) := by
      change (orbit c n c ^ 2 + c) / c ^ 2 ^ (n + 1) = _
      rw [pow_succ 2 n, pow_mul]
      field_simp
    have h6 : Complex.exp (2 * E n c) = (orbit c n c / c ^ 2 ^ n) ^ 2 := by
      rw [← hE2 n c hc0, ← Complex.exp_nat_mul]; norm_num
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log h4, hE2 _ c hc0, h6, ← h5]
    exact div_self (div_ne_zero h2 (pow_ne_zero _ h3))
  · have h1 : Tendsto (fun c : ℂ => Complex.log (1 + c / orbit c n c ^ 2))
        (Bornology.cobounded ℂ) (𝓝 0) := by
      have h2 : Tendsto (fun c : ℂ => 1 + c / orbit c n c ^ 2) (Bornology.cobounded ℂ) (𝓝 1) := by
        simpa using (tendsto_ratio_zero n).const_add 1
      have h3 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h2
      rwa [Complex.log_one] at h3
    simpa using (hE3 (n + 1)).sub (((hE3 n).const_mul 2).add h1)

/-- The normalized logarithms converge, geometrically above every positive level and uniformly
near infinity.  The limit `A` gives the exterior map `c * exp (A c)`. -/
theorem exists_limit_log (hconn : IsPreconnected {c : ℂ | parameterEscape c = 0}) :
    ∃ (E : ℕ → ℂ → ℂ) (A : ℂ → ℂ),
      (∀ n, DifferentiableOn ℂ (E n) {c | 0 < parameterEscape c}) ∧
      (∀ n c, 0 < parameterEscape c → Complex.exp (E n c) = orbit c n c / c ^ 2 ^ n) ∧
      (∀ n, Tendsto (E n) (Bornology.cobounded ℂ) (𝓝 0)) ∧
      DifferentiableOn ℂ A {c | 0 < parameterEscape c} ∧
      (∀ c, 0 < parameterEscape c →
        ‖c * Complex.exp (A c)‖ = Real.exp (parameterEscape c)) ∧
      Tendsto A (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∃ N : ℕ, ∀ c, 3 ≤ ‖c‖ → 1 < parameterEscape c → ∀ m,
        ‖E (N + m) c / 2 ^ (N + m) - A c‖ ≤ 1 / 2 / 2 ^ m := by
  choose E hE1 hE2 hE3 using exists_log hconn
  set a : ℕ → ℂ → ℂ := fun n c => E n c / 2 ^ n with ha
  -- one step
  have hstep : ∀ s : ℝ, 0 < s → ∃ N : ℕ, (∀ n ≥ N, ∀ c, s < parameterEscape c →
      ‖c / orbit c n c ^ 2‖ ≤ 1 / 2) ∧ ∀ c, s < parameterEscape c → ∀ B : ℝ,
      (∀ n ≥ N, ‖c / orbit c n c ^ 2‖ ≤ B) → ∀ m,
      dist (a (N + m) c) (a (N + (m + 1)) c) ≤ 3 / 2 * B / 2 / 2 ^ m := by
    intro s hs
    obtain ⟨N, hN⟩ := exists_ratio_le hs
    refine ⟨N, hN, fun c hc B hB m => ?_⟩
    have h1 := log_step_level hE1 hE2 hE3 hs (hN (N + m) (by omega)) c hc
    have h2 : a (N + m) c - a (N + (m + 1)) c =
        -(Complex.log (1 + c / orbit c (N + m) c ^ 2) / 2 ^ (N + m + 1)) := by
      change E (N + m) c / 2 ^ (N + m) - E (N + m + 1) c / 2 ^ (N + m + 1) = _
      rw [h1, pow_succ]
      field_simp
      ring
    have h3 := Complex.norm_log_one_add_half_le_self (hN (N + m) (by omega) c hc)
    have h4 := hB (N + m) (by omega)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans h4
    rw [dist_eq_norm, h2, norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
    have h5 : (2 : ℝ) * 2 ^ m ≤ 2 ^ (N + m + 1) := by
      rw [pow_succ, pow_add, mul_comm]
      have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      have h6 : (0 : ℝ) < 2 ^ m := by positivity
      nlinarith
    calc _ ≤ 3 / 2 * B / 2 ^ (N + m + 1) := by gcongr; linarith
      _ ≤ 3 / 2 * B / (2 * 2 ^ m) := by gcongr
      _ = _ := by rw [div_div]
  have hex : ∀ c, ∃ y, 0 < parameterEscape c → Tendsto (fun n => a n c) atTop (𝓝 y) := by
    intro c
    by_cases hc : 0 < parameterEscape c
    · obtain ⟨N, hN₀, hN⟩ := hstep _ (half_pos hc)
      have h1 := cauchySeq_of_le_geometric_two
        (hN c (half_lt_self hc) _ fun n hn => hN₀ n hn c (half_lt_self hc))
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h1
      refine ⟨y, fun _ => (tendsto_add_atTop_iff_nat N).1 (hy.congr fun m => ?_)⟩
      rw [add_comm]
    · exact ⟨0, fun h => absurd h hc⟩
  choose A hA using hex
  have hA' : ∀ c, 0 < parameterEscape c → ∀ N, Tendsto (fun m => a (N + m) c) atTop (𝓝 (A c)) := by
    intro c hc N
    refine ((tendsto_add_atTop_iff_nat N).2 (hA c hc)).congr fun m => ?_
    rw [add_comm]
  have hopen : IsOpen {c | 0 < parameterEscape c} :=
    isOpen_lt continuous_const parameterEscape_continuous
  have hEd : ∀ n, DifferentiableOn ℂ (E n) {c | 0 < parameterEscape c} := by
    intro n c hc
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_of_exp ((hE1 n).continuousAt (hopen.mem_nhds hc))
      (q := fun c => orbit c n c / c ^ 2 ^ n) ?_ ?_
    · exact (differentiable_critical n c).div (differentiableAt_id.pow _)
        (pow_ne_zero _ (ne_zero_of_escape hc))
    · filter_upwards [hopen.mem_nhds hc] with y hy using hE2 n y hy
  refine ⟨E, A, hEd, hE2, hE3, ?_, fun c hc => ?_, ?_, ?_⟩
  · have hloc : TendstoLocallyUniformlyOn a A atTop {c | 0 < parameterEscape c} := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      have hs : 0 < parameterEscape x / 2 := half_pos hx
      have hmem : {c | parameterEscape x / 2 < parameterEscape c} ∈ 𝓝 x :=
        (isOpen_lt continuous_const parameterEscape_continuous).mem_nhds
          (show parameterEscape x / 2 < parameterEscape x from half_lt_self hx)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hmem, ?_⟩
      obtain ⟨N, hN₀, hN⟩ := hstep _ hs
      have hlim : Tendsto (fun m : ℕ => 3 / 2 * (1 / 2) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
      filter_upwards [eventually_ge_atTop (N + M)] with n hn c hc
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
      have h1 := dist_le_of_le_geometric_two_of_tendsto (hN c hc _ fun n hn => hN₀ n hn c hc)
        (hA' c (hs.trans hc) N) m
      rw [dist_comm]
      exact h1.trans_lt (hM m (by omega))
    exact hloc.differentiableOn (Eventually.of_forall fun n => (hEd n).div_const _) hopen
  · have h1 : Tendsto (fun n => ‖c * Complex.exp (a n c)‖) atTop (𝓝 ‖c * Complex.exp (A c)‖) :=
      ((Complex.continuous_exp.tendsto _).comp (hA c hc)).const_mul c |>.norm
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun n => Real.exp (approx c c n)) atTop (𝓝 (Real.exp (parameterEscape c))) :=
      (Real.continuous_exp.tendsto _).comp (escape_tendsto c c)
    refine h2.congr' ?_
    filter_upwards [(escape_tendsto c c).eventually (lt_mem_nhds hc)] with n hn
    have h3 : 0 < logSize (orbit c n c) := by
      by_contra h
      have h4 := mul_nonpos_of_nonneg_of_nonpos (weight_pos n).le (not_lt.1 h)
      exact absurd hn (not_lt.2 h4)
    have h4 : 1 < size (orbit c n c) := (Real.log_pos_iff (size_pos _).le).1 h3
    have h5 : size (orbit c n c) = ‖orbit c n c‖ := by
      rcases lt_max_iff.1 h4 with h | h
      · exact absurd h (lt_irrefl _)
      · exact max_eq_right h.le
    have hc0 := ne_zero_of_escape hc
    have h6 : ‖c * Complex.exp (a n c)‖ ^ 2 ^ n = ‖orbit c n c‖ := by
      rw [← norm_pow, mul_pow, ← Complex.exp_nat_mul]
      have h7 : ((2 ^ n : ℕ) : ℂ) * a n c = E n c := by
        change ((2 ^ n : ℕ) : ℂ) * (E n c / 2 ^ n) = E n c
        push_cast
        field_simp
      rw [h7, hE2 n c hc]
      congr 1
      field_simp
    have h7 : 0 < ‖c * Complex.exp (a n c)‖ :=
      norm_pos_iff.2 (mul_ne_zero hc0 (Complex.exp_ne_zero _))
    have h8 : approx c c n = Real.log ‖c * Complex.exp (a n c)‖ := by
      have h9 : weight n * (2 : ℝ) ^ n = 1 := by rw [weight, ← mul_pow]; norm_num
      rw [approx, logSize, h5, ← h6, Real.log_pow]
      push_cast
      rw [← mul_assoc, h9, one_mul]
    rw [h8, Real.exp_log h7]
  · obtain ⟨N, -, hN⟩ := hstep 1 one_pos
    have h1 : Tendsto (fun c : ℂ => 1 / ‖c‖) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
    have h2 : Tendsto (fun c : ℂ => ‖a N c‖ + 3 / 2 * (1 / ‖c‖)) (Bornology.cobounded ℂ) (𝓝 0) := by
      have h3 := ((hE3 N).div_const ((2 : ℂ) ^ N)).norm
      simpa [ha] using h3.add (h1.const_mul (3 / 2))
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 3, eventually_level 1]
      with c hc hc1
    have h3 := dist_le_of_le_geometric_two_of_tendsto₀
      (hN c hc1 _ fun n _ => ratio_le_of_far hc n) (hA' c (one_pos.trans hc1) N)
    rw [dist_eq_norm, Nat.add_zero] at h3
    have h4 := norm_sub_norm_le (A c) (a N c)
    rw [norm_sub_rev] at h4
    linarith
  · obtain ⟨N, -, hN⟩ := hstep 1 one_pos
    refine ⟨N, fun c hc hc1 m => ?_⟩
    have h1 : ∀ n ≥ N, ‖c / orbit c n c ^ 2‖ ≤ 1 / 3 := fun n _ =>
      (ratio_le_of_far hc n).trans (one_div_le_one_div_of_le (by norm_num) hc)
    have h2 := dist_le_of_le_geometric_two_of_tendsto (hN c hc1 _ h1)
      (hA' c (one_pos.trans hc1) N) m
    rw [dist_eq_norm] at h2
    refine h2.trans (le_of_eq ?_)
    norm_num

theorem isOpen_escaping : IsOpen {c | 0 < parameterEscape c} :=
  isOpen_lt continuous_const parameterEscape_continuous

theorem dslope_symm (f : ℂ → ℂ) (a b : ℂ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [dslope_of_ne _ h.symm, dslope_of_ne _ h, slope_comm]

theorem eq_of_dslope_eq_zero {f : ℂ → ℂ} {a b : ℂ} (h : dslope f a b = 0) : f a = f b := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · rw [dslope_of_ne _ hab.symm, slope_def_field, div_eq_zero_iff] at h
    rcases h with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd (sub_eq_zero.1 h).symm hab

/-- A strict derivative that is not zero makes the map injective nearby. -/
theorem exists_injOn_nhds {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (h : deriv f a ≠ 0) :
    ∃ V ∈ 𝓝 a, InjOn f V ∧ ∀ z ∈ V, deriv f z ≠ 0 := by
  have h1 := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv h
  have h2 : ∀ᶠ z in 𝓝 a, deriv f z ≠ 0 := hf.deriv.continuousAt.eventually_ne h
  refine ⟨(h1.toOpenPartialHomeomorph f).source ∩ {z | deriv f z ≠ 0}, inter_mem
    ((h1.toOpenPartialHomeomorph f).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source) h2,
    ?_, fun z hz => hz.2⟩
  exact ((h1.toOpenPartialHomeomorph f).injOn).mono inter_subset_left

/-- A map `c * exp (A c)` with `A` holomorphic near infinity and vanishing there is injective
near infinity and has no critical point there. -/
theorem injective_near_infinity {A : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A {c | 0 < parameterEscape c})
    (hA0 : Tendsto A (Bornology.cobounded ℂ) (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ (∀ a b : ℂ, R ≤ ‖a‖ → R ≤ ‖b‖ →
      a * Complex.exp (A a) = b * Complex.exp (A b) → a = b) ∧
      ∀ a : ℂ, R ≤ ‖a‖ → deriv (fun c => c * Complex.exp (A c)) a ≠ 0 := by
  set ψ : ℂ → ℂ := fun u => u * Complex.exp (-A u⁻¹) with hψ
  have hinv : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  have hU : ∀ᶠ u in 𝓝[≠] (0 : ℂ), 0 < parameterEscape u⁻¹ :=
    hinv.eventually (eventually_level 0)
  have hexp : Tendsto (fun u : ℂ => Complex.exp (-A u⁻¹)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := (Complex.continuous_exp.tendsto _).comp (hA0.comp hinv).neg
    simpa [Function.comp_def] using h1
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hd0 : HasDerivAt ψ 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    rw [slope_def_field, hψ0, sub_zero, sub_zero]
    simp only [hψ]
    field_simp
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.1 hU
  have hdiff : ∀ u ∈ Metric.ball (0 : ℂ) r, u ≠ 0 → DifferentiableAt ℂ ψ u := by
    intro u hu hu0
    have h1 : 0 < parameterEscape u⁻¹ := hr ⟨hu, hu0⟩
    have h2 : DifferentiableAt ℂ A u⁻¹ := hA.differentiableAt (isOpen_escaping.mem_nhds h1)
    exact differentiableAt_id.mul (h2.comp u (differentiableAt_inv hu0)).neg.cexp
  have han : AnalyticAt ℂ ψ 0 := by
    have h1 : DifferentiableOn ℂ ψ (Metric.ball 0 r) := by
      intro u hu
      rcases eq_or_ne u 0 with rfl | hu0
      · exact hd0.differentiableAt.differentiableWithinAt
      · exact (hdiff u hu hu0).differentiableWithinAt
    exact h1.analyticAt (Metric.ball_mem_nhds 0 hr0)
  obtain ⟨V, hV, hV1, hV2⟩ := exists_injOn_nhds han (by rw [hd0.deriv]; exact one_ne_zero)
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (Metric.ball_mem_nhds 0 hr0))
  have hinvmem : ∀ a : ℂ, 2 / ρ ≤ ‖a‖ → a ≠ 0 ∧ a⁻¹ ∈ V ∩ Metric.ball 0 r := by
    intro a ha
    have h1 : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) ha
    refine ⟨norm_pos_iff.1 h1, hρ ?_⟩
    rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ h1 hρ0]
    refine lt_of_lt_of_le ?_ ha
    rw [inv_eq_one_div]
    gcongr
    norm_num
  have hrel : ∀ a : ℂ, a ≠ 0 → ψ a⁻¹ = (a * Complex.exp (A a))⁻¹ := by
    intro a ha
    simp only [hψ, inv_inv, Complex.exp_neg, mul_inv]
  refine ⟨2 / ρ, by positivity, fun a b ha hb h => ?_, fun a ha h => ?_⟩
  · obtain ⟨ha0, ha1⟩ := hinvmem a ha
    obtain ⟨hb0, hb1⟩ := hinvmem b hb
    exact inv_injective (hV1 ha1.1 hb1.1 (by rw [hrel a ha0, hrel b hb0, h]))
  · obtain ⟨ha0, ha1⟩ := hinvmem a ha
    refine hV2 _ ha1.1 ?_
    have hU' : 0 < parameterEscape a := by
      have := hr ⟨ha1.2, inv_ne_zero ha0⟩
      simpa using this
    have h1 : DifferentiableAt ℂ (fun c => c * Complex.exp (A c)) a :=
      differentiableAt_id.mul (hA.differentiableAt (isOpen_escaping.mem_nhds hU')).cexp
    have h2 : HasDerivAt (fun c => c * Complex.exp (A c)) 0 (a⁻¹)⁻¹ := by
      rw [inv_inv, ← h]; exact h1.hasDerivAt
    have h3 := (h2.comp a⁻¹ (hasDerivAt_inv (inv_ne_zero ha0))).inv
      (by simpa using ha0)
    have h4 : ψ =ᶠ[𝓝 a⁻¹] ((fun c => c * Complex.exp (A c)) ∘ fun u : ℂ => u⁻¹)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds (inv_ne_zero ha0)] with u hu
      have h5 := hrel u⁻¹ (inv_ne_zero hu)
      rw [inv_inv] at h5
      simpa using h5
    rw [h4.deriv_eq, h3.deriv]
    simp

section Uniformization

variable {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ {c | 0 < parameterEscape c})
  (hn : ∀ c, 0 < parameterEscape c → ‖Φ c‖ = Real.exp (parameterEscape c))
include hd hn

theorem not_eventually_const {b : ℂ} (hb : 0 < parameterEscape b) :
    ¬ ∀ᶠ y in 𝓝 b, Φ y = Φ b := by
  intro h
  obtain ⟨T, hT, hbT, hTU, hTu⟩ := exists_unbounded le_rfl hb
  have han : AnalyticOnNhd ℂ Φ T := fun x hx => hd.analyticAt (isOpen_escaping.mem_nhds (hTU x hx))
  have heq := han.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => Φ b) analyticOnNhd_const hT hbT h
  refine hTu ?_
  rw [Bornology.isBounded_def]
  filter_upwards [eventually_level (parameterEscape b)] with x hx hxT
  have h1 := hn x (hTU x hxT)
  rw [heq hxT, hn b hb] at h1
  exact absurd (Real.exp_injective h1) hx.ne

/-- Near an escaping parameter there are parameters that escape faster. -/
theorem frequently_escape_lt {b : ℂ} (hb : 0 < parameterEscape b) :
    ∃ᶠ y in 𝓝 b, parameterEscape b < parameterEscape y := by
  intro h
  have hmem := isOpen_escaping.mem_nhds hb
  refine not_eventually_const hd hn hb (Complex.eventually_eq_of_isLocalMax_norm ?_ ?_)
  · filter_upwards [hmem] with y hy using hd.differentiableAt (isOpen_escaping.mem_nhds hy)
  · filter_upwards [h, hmem] with y hy hy0
    change ‖Φ y‖ ≤ ‖Φ b‖
    rw [hn y hy0, hn b hb]
    exact Real.exp_le_exp.2 (not_lt.1 hy)

/-- A collision `Φ a = Φ b`, or a critical point `a = b`, propagates to faster escape. -/
theorem collision_propagates {a b : ℂ} (ha : 0 < parameterEscape a) (hb : 0 < parameterEscape b)
    (h : dslope Φ b a = 0) : ∃ x y : ℂ, 0 < parameterEscape x ∧
      parameterEscape b < parameterEscape y ∧ dslope Φ y x = 0 := by
  have hab : Φ b = Φ a := eq_of_dslope_eq_zero h
  have hana : AnalyticAt ℂ Φ a := hd.analyticAt (isOpen_escaping.mem_nhds ha)
  have hne : ∀ᶠ x in 𝓝[≠] a, Φ x ≠ Φ b := by
    rcases (hana.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero (f := fun x => Φ x - Φ b) with h1 | h1
    · refine absurd (h1.mono fun x hx => ?_) (not_eventually_const hd hn ha)
      rw [← hab]; exact sub_eq_zero.1 hx
    · exact h1.mono fun x hx => sub_ne_zero.1 hx
  obtain ⟨r, hr0, hr⟩ : ∃ r > 0, Metric.closedBall a r ⊆
      {x | 0 < parameterEscape x} ∩ {x | x ≠ a → Φ x ≠ Φ b} :=
    Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (isOpen_escaping.mem_nhds ha) (eventually_nhdsWithin_iff.1 hne))
  have hsph : ∀ x ∈ Metric.sphere a r, 0 < ‖Φ x - Φ b‖ := fun x hx =>
    norm_pos_iff.2 (sub_ne_zero.2 ((hr (Metric.sphere_subset_closedBall hx)).2
      (Metric.ne_of_mem_sphere hx hr0.ne')))
  have hcs : ContinuousOn (fun x => ‖Φ x - Φ b‖) (Metric.sphere a r) :=
    ((hd.continuousOn.mono fun x hx => (hr (Metric.sphere_subset_closedBall hx)).1).sub
      continuousOn_const).norm
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr0.le) hcs
  set m := ‖Φ x₀ - Φ b‖ with hm
  have hm0 : 0 < m := hsph x₀ hx₀
  set K := r + ‖a - b‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  set ε := m / (4 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hmem := isOpen_escaping.mem_nhds hb
  have hΦb : ContinuousAt Φ b := hd.continuousOn.continuousAt hmem
  have e1 : ∀ᶠ y in 𝓝 b, ‖Φ y - Φ b‖ < m / 2 := by
    have : Tendsto (fun y => ‖Φ y - Φ b‖) (𝓝 b) (𝓝 ‖Φ b - Φ b‖) :=
      (hΦb.sub continuousAt_const).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have e2 : ∀ᶠ y in 𝓝 b, ‖dslope Φ a y‖ < ε := by
    have h1 : ContinuousAt (dslope Φ a) b := by
      rcases eq_or_ne b a with hba | hba
      · rw [hba]; exact continuousAt_dslope_same.2 hana.differentiableAt
      · exact (continuousAt_dslope_of_ne hba).2 hΦb
    have h2 := h1.norm.tendsto
    rw [dslope_symm, h, norm_zero] at h2
    exact h2.eventually (gt_mem_nhds hε0)
  have e3 : ∀ᶠ y in 𝓝 b, ‖y - b‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds b one_pos] with y hy
    rwa [← dist_eq_norm]
  obtain ⟨y, hyb, hy1, hy2, hy3, hy0⟩ := ((frequently_escape_lt hd hn hb).and_eventually
    (e1.and (e2.and (e3.and hmem)))).exists
  by_contra hcon
  have hnz : ∀ x ∈ Metric.closedBall a r, dslope Φ y x ≠ 0 := fun x hx h0 =>
    hcon ⟨x, y, (hr hx).1, hyb, h0⟩
  have hdy : DifferentiableOn ℂ (dslope Φ y) {c | 0 < parameterEscape c} :=
    (Complex.differentiableOn_dslope (isOpen_escaping.mem_nhds hy0)).2 hd
  have hcl : closure (Metric.ball a r) = Metric.closedBall a r := closure_ball a hr0.ne'
  have hdc : DiffContOnCl ℂ (fun x => (dslope Φ y x)⁻¹) (Metric.ball a r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [hcl]
    exact (hdy.mono fun x hx => (hr hx).1).inv hnz
  have hbound : ∀ x ∈ frontier (Metric.ball a r), ‖(dslope Φ y x)⁻¹‖ ≤ (2 * ε)⁻¹ := by
    rw [frontier_ball a hr0.ne']
    intro x hx
    rw [norm_inv]
    refine inv_anti₀ (by positivity) ?_
    have h1 : m ≤ ‖Φ x - Φ b‖ := hmin hx
    have h2 : m / 2 ≤ ‖Φ x - Φ y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (Φ x) (Φ y) (Φ b)
      linarith
    have hxy : x ≠ y := by
      rintro rfl
      rw [sub_self, norm_zero] at h2
      linarith
    have h3 : ‖x - y‖ ≤ K := by
      have h4 : ‖x - a‖ = r := by rw [← dist_eq_norm]; exact hx
      have h5 := norm_sub_le_norm_sub_add_norm_sub x a y
      have h6 := norm_sub_le_norm_sub_add_norm_sub a b y
      rw [norm_sub_rev b y] at h6
      linarith
    have h4 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [dslope_of_ne _ hxy, slope_def_field, norm_div, le_div_iff₀ h4]
    calc 2 * ε * ‖x - y‖ ≤ 2 * ε * K := by gcongr
      _ = m / 2 := by rw [hε]; field_simp; norm_num
      _ ≤ _ := h2
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hbound
    (subset_closure (Metric.mem_ball_self hr0))
  have h2 := norm_pos_iff.2 (hnz a (Metric.mem_closedBall_self hr0.le))
  rw [norm_inv, inv_le_inv₀ h2 (by positivity), dslope_symm] at h1
  linarith

end Uniformization

section Uniformization

variable {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ {c | 0 < parameterEscape c})
  (hn : ∀ c, 0 < parameterEscape c → ‖Φ c‖ = Real.exp (parameterEscape c))

include hd in
/-- Being neither a collision nor a critical point is an open condition on pairs. -/
theorem eventually_dslope_ne_zero {a b : ℂ} (ha : 0 < parameterEscape a)
    (hb : 0 < parameterEscape b) (h : dslope Φ b a ≠ 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (a, b), dslope Φ p.2 p.1 ≠ 0 := by
  have hca : ContinuousAt Φ a := hd.continuousOn.continuousAt (isOpen_escaping.mem_nhds ha)
  have hcb : ContinuousAt Φ b := hd.continuousOn.continuousAt (isOpen_escaping.mem_nhds hb)
  rcases eq_or_ne a b with rfl | hab
  · rw [dslope_same] at h
    obtain ⟨V, hV, hV1, hV2⟩ := exists_injOn_nhds
      (hd.analyticAt (isOpen_escaping.mem_nhds ha)) h
    filter_upwards [prod_mem_nhds hV hV] with p hp h0
    have h1 := hV1 hp.2 hp.1 (eq_of_dslope_eq_zero h0)
    rw [h1, dslope_same] at h0
    exact hV2 _ hp.1 h0
  · have h1 : Φ a - Φ b ≠ 0 := by
      rw [dslope_of_ne _ hab, slope_def_field] at h
      intro h2
      rw [h2, zero_div] at h
      exact h rfl
    have h2 : ContinuousAt (fun p : ℂ × ℂ => Φ p.1 - Φ p.2) (a, b) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (a, b)) hca continuousAt_fst).sub
        (ContinuousAt.comp (f := Prod.snd) (x := (a, b)) hcb continuousAt_snd)
    filter_upwards [h2.eventually_ne h1] with p hp h0
    exact hp (sub_eq_zero.2 (eq_of_dslope_eq_zero h0).symm)

include hd hn

/-- If a collision or a critical point exists, one of them has maximal escape rate, because
there are none near infinity.  That contradicts `collision_propagates`. -/
theorem dslope_ne_zero {R : ℝ}
    (hR1 : ∀ a b : ℂ, R ≤ ‖a‖ → R ≤ ‖b‖ → Φ a = Φ b → a = b)
    (hR2 : ∀ a : ℂ, R ≤ ‖a‖ → deriv Φ a ≠ 0)
    {a b : ℂ} (ha : 0 < parameterEscape a) (hb : 0 < parameterEscape b) :
    dslope Φ b a ≠ 0 := by
  intro h
  have hG : ∀ {x y : ℂ}, 0 < parameterEscape x → 0 < parameterEscape y → dslope Φ y x = 0 →
      parameterEscape x = parameterEscape y := by
    intro x y hx hy hxy
    have h1 := eq_of_dslope_eq_zero hxy
    have h2 := hn y hy
    rw [h1, hn x hx] at h2
    exact Real.exp_injective h2
  set t := parameterEscape b with ht
  -- every escape rate larger than those on a large disc belongs to points outside it
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image
    parameterEscape_continuous.continuousOn
  have hMR : ∀ x, M < parameterEscape x → R ≤ ‖x‖ := by
    intro x hx
    by_contra hcon
    exact absurd (hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (not_le.1 hcon).le)))
      (not_le.2 hx)
  set W : Set (ℂ × ℂ) := {p | t ≤ parameterEscape p.1 ∧ t ≤ parameterEscape p.2 ∧
    dslope Φ p.2 p.1 = 0} with hW
  have hc1 : Continuous fun p : ℂ × ℂ => parameterEscape p.1 :=
    parameterEscape_continuous.comp continuous_fst
  have hc2 : Continuous fun p : ℂ × ℂ => parameterEscape p.2 :=
    parameterEscape_continuous.comp continuous_snd
  have hWc : IsClosed W := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x, y⟩ hp
    by_cases h1 : t ≤ parameterEscape x
    · by_cases h2 : t ≤ parameterEscape y
      · have h3 : dslope Φ y x ≠ 0 := fun h3 => hp ⟨h1, h2, h3⟩
        filter_upwards [eventually_dslope_ne_zero hd (hb.trans_le h1) (hb.trans_le h2) h3]
          with p hp' hpW using hp' hpW.2.2
      · filter_upwards [(isOpen_lt hc2 continuous_const).mem_nhds
          (show parameterEscape (x, y).2 < t from not_le.1 h2)] with p hp' hpW
        exact absurd hpW.2.1 (not_le.2 hp')
    · filter_upwards [(isOpen_lt hc1 continuous_const).mem_nhds
        (show parameterEscape (x, y).1 < t from not_le.1 h1)] with p hp' hpW
      exact absurd hpW.1 (not_le.2 hp')
  have hWM : ∀ p ∈ W, parameterEscape p.1 ≤ M := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    by_contra hcon
    have h4 := hG (hb.trans_le h1) (hb.trans_le h2) h3
    have hxR := hMR x (not_le.1 hcon)
    have hyR := hMR y (by rw [← h4]; exact not_le.1 hcon)
    have h5 : y = x := hR1 y x hyR hxR (eq_of_dslope_eq_zero h3)
    subst h5
    exact hR2 _ hxR (by simpa using h3)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ x, parameterEscape x ≤ M → ‖x‖ ≤ ρ := by
    have h1 : Bornology.IsBounded {x | M < parameterEscape x}ᶜ := by
      rw [Bornology.isBounded_def, compl_compl]
      exact eventually_level M
    obtain ⟨ρ, hρ⟩ := h1.exists_norm_le
    exact ⟨ρ, fun x hx => hρ x (not_lt.2 hx)⟩
  have hWcomp : IsCompact W := by
    refine ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall (0 : ℂ) ρ)).of_isClosed_subset
      hWc ?_
    rintro ⟨x, y⟩ hp
    have h1 := hWM _ hp
    obtain ⟨h2, h3, h4⟩ := hp
    have h5 := hG (hb.trans_le h2) (hb.trans_le h3) h4
    exact ⟨mem_closedBall_zero_iff.2 (hρ x h1),
      mem_closedBall_zero_iff.2 (hρ y (h5 ▸ h1))⟩
  have hWne : W.Nonempty := ⟨(a, b), (hG ha hb h).ge, le_rfl, h⟩
  obtain ⟨⟨x, y⟩, ⟨h1, h2, h3⟩, hmax⟩ := hWcomp.exists_isMaxOn hWne hc2.continuousOn
  obtain ⟨x', y', hx', hy', h'⟩ := collision_propagates hd hn (hb.trans_le h1) (hb.trans_le h2) h3
  have h4 := hG hx' ((hb.trans_le h2).trans hy') h'
  have hmem : ((x', y') : ℂ × ℂ) ∈ W :=
    ⟨by change t ≤ parameterEscape x'; rw [h4]; exact h2.trans hy'.le, h2.trans hy'.le, h'⟩
  exact absurd (hmax hmem) (not_le.2 hy')

omit hd hn in
theorem isPreconnected_outside : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have h1 : IsPreconnected ((Ioi (1 : ℝ)) ×ˢ (univ : Set ℝ)) :=
    isPreconnected_Ioi.prod isPreconnected_univ
  have h2 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by fun_prop
  convert h1.image _ h2.continuousOn using 1
  ext w
  constructor
  · intro hw
    exact ⟨(‖w‖, Complex.arg w), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
  · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    have hr' : 1 < r := hr
    change 1 < ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact hr'

/-- The image is open and closed in the outside of the unit disc. -/
theorem surjOn_outside : SurjOn Φ {c | 0 < parameterEscape c} {w : ℂ | 1 < ‖w‖} := by
  set I := Φ '' {c | 0 < parameterEscape c} with hI
  have hIo : IsOpen I := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨c, hc, rfl⟩
    have han : AnalyticAt ℂ Φ c := hd.analyticAt (isOpen_escaping.mem_nhds hc)
    have h1 := han.eventually_constant_or_nhds_le_map_nhds.resolve_left
      (not_eventually_const hd hn hc)
    exact h1 (image_mem_map (isOpen_escaping.mem_nhds hc))
  have hJo : IsOpen ({w : ℂ | 1 < ‖w‖} \ I) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw, hwI⟩
    have hw' : 1 < ‖w‖ := hw
    -- the parameters with values near `w` form a compact set
    set s := Real.log ((1 + ‖w‖) / 2) with hs
    have hs0 : 0 < s := Real.log_pos (by linarith)
    set S := Real.log (‖w‖ + 1) with hS
    set Q := {c | s ≤ parameterEscape c ∧ parameterEscape c ≤ S} with hQ
    have hQc : IsCompact Q := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_const parameterEscape_continuous).inter
          (isClosed_le parameterEscape_continuous continuous_const)) ?_
      rw [Bornology.isBounded_def]
      filter_upwards [eventually_level S] with x hx hxQ
      exact absurd hx (not_lt.2 hxQ.2)
    have hQU : ∀ c ∈ Q, 0 < parameterEscape c := fun c hc => hs0.trans_le hc.1
    have hcl : IsClosed (Φ '' Q) := (hQc.image_of_continuousOn (hd.continuousOn.mono hQU)).isClosed
    have hnot : w ∉ Φ '' Q := by
      rintro ⟨c, hc, rfl⟩
      exact hwI ⟨c, hQU c hc, rfl⟩
    have h1 : ∀ᶠ v in 𝓝 w, (1 + ‖w‖) / 2 < ‖v‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (1 + ‖w‖) / 2 < ‖w‖ by linarith)
    have h2 : ∀ᶠ v in 𝓝 w, ‖v‖ < ‖w‖ + 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖w‖ < ‖w‖ + 1 by linarith)
    filter_upwards [hcl.isOpen_compl.mem_nhds hnot, h1, h2] with v hv hv1 hv2
    refine ⟨show 1 < ‖v‖ by linarith, ?_⟩
    rintro ⟨c, hc, rfl⟩
    rw [hn c hc] at hv1 hv2
    refine hv ⟨c, ⟨?_, ?_⟩, rfl⟩
    · rw [hs, ← Real.log_exp (parameterEscape c)]
      exact Real.log_le_log (by linarith) hv1.le
    · rw [hS, ← Real.log_exp (parameterEscape c)]
      exact Real.log_le_log (Real.exp_pos _) hv2.le
  intro w hw
  by_contra hwI
  obtain ⟨c, hc⟩ := (eventually_level 0).exists
  have h1 : Φ c ∈ {w : ℂ | 1 < ‖w‖} := by
    change 1 < ‖Φ c‖
    rw [hn c hc]; exact Real.one_lt_exp_iff.2 hc
  obtain ⟨v, -, hv1, hv2⟩ := isPreconnected_outside I ({w : ℂ | 1 < ‖w‖} \ I) hIo hJo
    (fun v hv => by by_cases h : v ∈ I; exacts [Or.inl h, Or.inr ⟨hv, h⟩])
    ⟨Φ c, h1, mem_image_of_mem _ hc⟩ ⟨w, hw, hw, hwI⟩
  exact hv2.2 hv1

end Uniformization

/-- The uniformization, for the set of parameters whose escape rate vanishes. -/
theorem exists_uniformization (hconn : IsPreconnected {c : ℂ | parameterEscape c = 0}) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {c | 0 < parameterEscape c} ∧
      BijOn Φ {c | 0 < parameterEscape c} {w : ℂ | 1 < ‖w‖} ∧
      (∀ c, 0 < parameterEscape c → deriv Φ c ≠ 0) ∧
      (∀ c, 0 < parameterEscape c → ‖Φ c‖ = Real.exp (parameterEscape c)) ∧
      Tendsto (fun c => Φ c / c) (Bornology.cobounded ℂ) (𝓝 1) := by
  obtain ⟨-, A, -, -, -, hA1, hA2, hA3, -⟩ := exists_limit_log hconn
  obtain ⟨R, -, hR1, hR2⟩ := injective_near_infinity hA1 hA3
  have hd : DifferentiableOn ℂ (fun c => c * Complex.exp (A c)) {c | 0 < parameterEscape c} :=
    differentiableOn_id.mul hA1.cexp
  have key := fun {a b : ℂ} => dslope_ne_zero hd hA2 hR1 hR2 (a := a) (b := b)
  refine ⟨fun c => c * Complex.exp (A c), hd, ⟨fun c hc => ?_, fun a ha b hb h => ?_,
    surjOn_outside hd hA2⟩, fun c hc => ?_, hA2, ?_⟩
  · change 1 < ‖_‖
    rw [hA2 c hc]; exact Real.one_lt_exp_iff.2 hc
  · by_contra hab
    refine key ha hb ?_
    rw [dslope_of_ne _ hab, slope_def_field]
    have h' : a * Complex.exp (A a) = b * Complex.exp (A b) := h
    simp [h']
  · have := key hc hc
    rwa [dslope_same] at this
  · have h1 : Tendsto (fun c => Complex.exp (A c)) (Bornology.cobounded ℂ) (𝓝 1) := by
      have := (Complex.continuous_exp.tendsto _).comp hA3
      simpa [Function.comp_def] using this
    refine h1.congr' ?_
    filter_upwards [eventually_level 0] with c hc
    field_simp [ne_zero_of_escape hc]

theorem compl_mandelbrot : QuadraticTwinMLC.mandelbrotᶜ = {c : ℂ | 0 < parameterEscape c} := by
  rw [QuadraticTwinMLC.mandelbrot_eq_zero_escape]
  ext c
  exact (escape_nonneg c c).lt_iff_ne'.symm

/-- **The exterior map of the Mandelbrot set.** -/
theorem mandelbrot_exterior_uniformization :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ QuadraticTwinMLC.mandelbrotᶜ ∧
      BijOn Φ QuadraticTwinMLC.mandelbrotᶜ {w : ℂ | 1 < ‖w‖} ∧
      (∀ c ∈ QuadraticTwinMLC.mandelbrotᶜ, deriv Φ c ≠ 0) ∧
      (∀ c ∈ QuadraticTwinMLC.mandelbrotᶜ, Real.log ‖Φ c‖ = parameterEscape c) ∧
      Tendsto (fun c => Φ c / c) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hconn := mandelbrot_isConnected.isPreconnected
  rw [QuadraticTwinMLC.mandelbrot_eq_zero_escape] at hconn
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_uniformization hconn
  rw [compl_mandelbrot]
  exact ⟨Φ, h1, h2, h3, fun c hc => by rw [h4 c hc, Real.log_exp], h5⟩

end MandelbrotExterior
