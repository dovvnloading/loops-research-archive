import QuadraticInverseHistoryCompactness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-! # Uniform actual inverse disks on separated orbit segments

The inverse branch is constructed, rather than postulated. Its target disk
radius does not depend on depth. The final critical-domain theorem constructs
a proper degree-two restriction in the sense of compact inverse images.
The source radius may shrink; this is not a normalized marked-tower bound.
-/

namespace LoopsQuadraticUniformInverseDisks

open Set Function Filter
open scoped Topology
open LoopsQuadraticTransversality LoopsQuadraticCylinderCensus
open LoopsQuadraticCriticalFiberCensus LoopsQuadraticInverseGraphMatching
open LoopsQuadraticInverseHistoryCompactness

noncomputable section

theorem nearRoot_mem_ball (c a w : ℂ) (r : ℝ) (ha : 1 ≤ ‖a‖)
    (hw : w ∈ Metric.ball (a^2+c) r) : nearRoot c w a ∈ Metric.ball a r := by
  have hb := nearRoot_linear_bound c c (a^2+c) w a rfl
  rw [sub_self,norm_zero,add_zero] at hb
  have hn : ‖a-nearRoot c w a‖ ≤ ‖a^2+c-w‖ := calc
    ‖a-nearRoot c w a‖ = ‖a-nearRoot c w a‖*1 := by ring
    _ ≤ ‖a-nearRoot c w a‖*‖a‖ := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    _ ≤ ‖a^2+c-w‖ := hb
  rw [Metric.mem_ball,dist_eq_norm] at hw ⊢
  rw [norm_sub_rev]
  exact hn.trans_lt (by rwa [norm_sub_rev])

theorem root_unique_in_ball (c a z b w : ℂ) (r : ℝ) (hr : r ≤ ‖a‖)
    (hz : z ∈ Metric.ball a r) (hb : b ∈ Metric.ball a r)
    (hzq : z^2+c = w) (hbq : b^2+c = w) : z = b := by
  have he : (z-b)*(z+b) = 0 := by linear_combination hzq-hbq
  rcases mul_eq_zero.mp he with h | h
  · exact sub_eq_zero.mp h
  · have heq : (a-z)+(a-b) = (2:ℂ)*a := by linear_combination -h
    have ht := norm_add_le (a-z) (a-b)
    rw [heq,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at ht
    have hz' : ‖a-z‖ < r := by rwa [norm_sub_rev,← dist_eq_norm,← Metric.mem_ball]
    have hb' : ‖a-b‖ < r := by rwa [norm_sub_rev,← dist_eq_norm,← Metric.mem_ball]
    exfalso
    linarith

theorem nearRoot_analyticOn (c a : ℂ) (r : ℝ) (ha : 1 ≤ ‖a‖) (hr : r ≤ ‖a‖) :
    AnalyticOnNhd ℂ (fun w => nearRoot c w a) (Metric.ball (a^2+c) r) := by
  intro w hw
  let b := nearRoot c w a
  have hbB : b ∈ Metric.ball a r := nearRoot_mem_ball c a w r ha hw
  have hbq : b^2+c = w := nearRoot_spec c w a
  have hb0 : b ≠ 0 := by
    intro h
    rw [h,Metric.mem_ball,dist_zero_left] at hbB
    linarith
  let A : ℂ → ℂ := fun t => (t-c)/b^2
  have hA : AnalyticAt ℂ A w := (analyticAt_id.sub analyticAt_const).div_const
  have hAw : A w = 1 := by
    dsimp [A]
    rw [show w-c = b^2 by linear_combination -hbq,div_self (pow_ne_zero _ hb0)]
  have hAs : A w ∈ Complex.slitPlane := by rw [hAw]; exact Complex.one_mem_slitPlane
  let g : ℂ → ℂ := fun t => b*Complex.exp (Complex.log (A t)/2)
  have hga : AnalyticAt ℂ g w :=
    analyticAt_const.mul (((hA.clog hAs).div_const).cexp)
  have hgw : g w = b := by simp [g,hAw]
  have hnear : ∀ᶠ t in 𝓝 w, g t ∈ Metric.ball a r :=
    hga.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (show g w ∈ Metric.ball a r by rwa [hgw]))
  have hslit : ∀ᶠ t in 𝓝 w, A t ∈ Complex.slitPlane :=
    hA.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hAs)
  have hwEv : ∀ᶠ t in 𝓝 w, t ∈ Metric.ball (a^2+c) r :=
    Metric.isOpen_ball.mem_nhds hw
  apply hga.congr
  filter_upwards [hnear,hslit,hwEv] with t hgt ht hwt
  have hgq : (g t)^2+c = t := by
    dsimp [g]
    rw [mul_pow,← Complex.exp_nat_mul]
    have he : ((2:ℕ):ℂ)*(Complex.log (A t)/2) = Complex.log (A t) := by norm_num <;> ring
    rw [he,Complex.exp_log (Complex.slitPlane_ne_zero ht)]
    dsimp [A]
    field_simp [hb0] <;> ring
  exact root_unique_in_ball c a (g t) (nearRoot c t a) t r hr hgt
    (nearRoot_mem_ball c a t r ha hwt) hgq (nearRoot_spec c t a)

theorem nearRoot_center (c a : ℂ) (ha : 1 ≤ ‖a‖) :
    nearRoot c (a^2+c) a = a := by
  have hr : 0 < (1/2:ℝ) := by norm_num
  exact root_unique_in_ball c a (nearRoot c (a^2+c) a) a (a^2+c) (1/2)
    (by linarith) (nearRoot_mem_ball c a _ _ ha (Metric.mem_ball_self hr))
    (Metric.mem_ball_self hr) (nearRoot_spec c _ a) rfl

/-- This is a condition on the actual finite orbit in the original plane. -/
def separatedOrbit (c : ℂ) : ℕ → ℂ → Prop
  | 0,_ => True
  | n+1,x => 1 ≤ ‖x‖ ∧ separatedOrbit c n (x^2+c)

/-- The branch is constructed recursively from the actual quadratic roots. -/
def returnInverse (c : ℂ) : ℕ → ℂ → ℂ → ℂ
  | 0,_,w => w
  | n+1,x,w => nearRoot c (returnInverse c n (x^2+c) w) x

/-- A uniform holomorphic inverse disk, with the same radius at every
inverse level. No continuous global square-root selection is assumed. -/
theorem returnInverse_disk (c : ℂ) (n : ℕ) (x : ℂ) (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1) (hg : separatedOrbit c n x) :
    MapsTo (returnInverse c n x) (Metric.ball (returnOrbit c x n) r)
      (Metric.ball x r) ∧
    AnalyticOnNhd ℂ (returnInverse c n x) (Metric.ball (returnOrbit c x n) r) ∧
    (∀ w ∈ Metric.ball (returnOrbit c x n) r,
      returnOrbit c (returnInverse c n x w) n = w) ∧
    returnInverse c n x (returnOrbit c x n) = x := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ h => h,fun _ _ => analyticAt_id,fun _ _ => rfl,rfl⟩
  | succ n ih =>
    change 1 ≤ ‖x‖ ∧ separatedOrbit c n (x^2+c) at hg
    obtain ⟨hmap,hana,hright,hcenter⟩ := ih (x^2+c) hg.2
    have hrx : r ≤ ‖x‖ := hr1.trans hg.1
    have houter := nearRoot_analyticOn c x r hg.1 hrx
    have hdom : Metric.ball (returnOrbit c x (n+1)) r =
        Metric.ball (returnOrbit c (x^2+c) n) r := by rw [return_shift]
    refine ⟨?_,?_,?_,?_⟩
    · intro w hw
      rw [hdom] at hw
      exact nearRoot_mem_ball c x _ r hg.1 (hmap hw)
    · intro w hw
      rw [hdom] at hw
      exact (houter _ (hmap hw)).comp (hana _ hw)
    · intro w hw
      rw [hdom] at hw
      change returnOrbit c (nearRoot c (returnInverse c n (x^2+c) w) x) (n+1) = w
      rw [return_shift,nearRoot_spec]
      exact hright w hw
    · change nearRoot c (returnInverse c n (x^2+c) (returnOrbit c x (n+1))) x = x
      rw [return_shift,hcenter]
      exact nearRoot_center c x hg.1

/-- The actual critical return has an open source and exact quadratic
fibers over a fixed target disk. Compact subsets have compact full
preimages in that source. There is no claim of a lower source radius. -/
theorem uniform_critical_return_graph (c : ℂ) (n : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hg : separatedOrbit c n c) :
    ∃ (U : Set ℂ) (g : ℂ → ℂ),
      IsOpen U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ g (Metric.ball (returnOrbit c 0 (n+1)) r) ∧
      InjOn g (Metric.ball (returnOrbit c 0 (n+1)) r) ∧
      g (returnOrbit c 0 (n+1)) = c ∧
      (∀ w ∈ Metric.ball (returnOrbit c 0 (n+1)) r, ∀ z : ℂ,
        (z ∈ U ∧ returnOrbit c z (n+1) = w) ↔ z^2+c = g w) ∧
      (∀ B : Set ℂ, IsCompact B → B ⊆ Metric.ball (returnOrbit c 0 (n+1)) r →
        IsCompact (U ∩ (fun z : ℂ => returnOrbit c z (n+1)) ⁻¹' B)) := by
  have hzero : returnOrbit c 0 (n+1) = returnOrbit c c n := by
    rw [return_shift]
    simp
  rw [hzero]
  let w₀ := returnOrbit c c n
  let V := Metric.ball w₀ r
  let g := returnInverse c n c
  obtain ⟨hmap,hga,hright,hcenter⟩ := returnInverse_disk c n c r hr hr1 hg
  have hginj : InjOn g V := by
    intro u hu v hv he
    calc
      u = returnOrbit c (g u) n := (hright u hu).symm
      _ = returnOrbit c (g v) n := by rw [he]
      _ = v := hright v hv
  have hw₀ : w₀ ∈ V := Metric.mem_ball_self hr
  have hw₁ : w₀ + ((r/2:ℝ):ℂ) ∈ V := by
    change dist (w₀ + ((r/2:ℝ):ℂ)) w₀ < r
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  have hWopen : IsOpen (g '' V) := by
    have hconv : Convex ℝ V := convex_ball _ _
    rcases hga.is_constant_or_isOpen hconv.isPreconnected with ⟨v,hv⟩ | hopen
    · exfalso
      have he : w₀ = w₀+((r/2:ℝ):ℂ) :=
        hginj hw₀ hw₁ (by exact (hv _ hw₀).trans (hv _ hw₁).symm)
      have hne : ((r/2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (half_pos hr))
      apply hne
      linear_combination -he
    · exact hopen V subset_rfl Metric.isOpen_ball
  let U : Set ℂ := (fun z : ℂ => z^2+c) ⁻¹' (g '' V)
  have hUo : IsOpen U := hWopen.preimage ((continuous_id.pow 2).add continuous_const)
  have h0U : (0:ℂ) ∈ U := by
    refine ⟨w₀,hw₀,?_⟩
    simpa [g,w₀] using hcenter
  have hfiber : ∀ w ∈ V, ∀ z : ℂ,
      (z ∈ U ∧ returnOrbit c z (n+1) = w) ↔ z^2+c = g w := by
    intro w hw z
    constructor
    · rintro ⟨hz,hret⟩
      obtain ⟨t,ht,htz⟩ := hz
      have he : t = w := calc
        t = returnOrbit c (g t) n := (hright t ht).symm
        _ = returnOrbit c (z^2+c) n := by rw [htz]
        _ = w := by rw [← return_shift]; exact hret
      subst t
      exact htz.symm
    · intro he
      refine ⟨⟨w,hw,he.symm⟩,?_⟩
      rw [return_shift,he]
      exact hright w hw
  refine ⟨U,g,hUo,h0U,hga,hginj,hcenter,hfiber,?_⟩
  intro B hB hBV
  have hc : IsCompact (g '' B) :=
    hB.image_of_continuousOn (fun w hw =>
      (hga w (hBV hw)).continuousAt.continuousWithinAt)
  have hp := (quadratic_proper c).isCompact_preimage hc
  have heq : U ∩ (fun z : ℂ => returnOrbit c z (n+1)) ⁻¹' B =
      (fun z : ℂ => z^2+c) ⁻¹' (g '' B) := by
    ext z
    constructor
    · rintro ⟨hz,hzb⟩
      exact ⟨returnOrbit c z (n+1),hzb,
        ((hfiber _ (hBV hzb) z).mp ⟨hz,rfl⟩).symm⟩
    · rintro ⟨w,hw,he⟩
      obtain ⟨hz,hret⟩ := (hfiber w (hBV hw) z).mpr he.symm
      exact ⟨hz,by simpa only [Set.mem_preimage,hret] using hw⟩
  rw [heq]
  exact hp

end
end LoopsQuadraticUniformInverseDisks
