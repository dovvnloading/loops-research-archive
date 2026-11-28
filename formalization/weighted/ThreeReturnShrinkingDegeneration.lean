import ThreeReturnShrinkingModel
import ActualCrestLimit
import ThreeLevelDomains
import ThreeReturnDegree

/-!
Arbitrarily small modulus of actual, proper three-return disk restrictions.
The model selects a barrier and strip, but the conclusion uses the exact
physical joining family of the full pullback component.
-/

namespace ThreeReturnShrinkingDegeneration

open Set Function Metric Filter
open LimitingCrest LimitingCrestQuadraticReturn LimitingCrestPerturbation
open NearTwoTip NearTwoShooting LoopsLimitingCrestParameter
open ActualCrestLimit ThreeReturnEstimates ThreeReturnDegree
open ThreeReturnShrinkingModel ThreeReturnShrinkingPhysical ThreeReturnShrinkingStrip
open CollarCapacityLower CollarHorizontalFamily CollarExtremalLength
open ActualThreeReturnNormalization PhysicalCentralCarrier
open scoped ENNReal NNReal Topology

noncomputable section

private theorem model_cast (k x : ℝ) (n : ℕ) :
    ((complexMap k)^[n]) (x : ℂ) = (((Q k)^[n]) x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp only [complexMap, Q, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_pow]

private theorem model_endpoint {k : ℝ} (hk : k ∈ parameterInterval)
    (hroot : relation k = 0) :
    ∃ t : ℝ, 117/1000 ≤ t ∧ t ≤ 119/1000 ∧
      ((complexMap k)^[3]) 0 = -(t : ℂ) ∧
      ((complexMap k)^[3]) (t : ℂ) = (t : ℂ) := by
  let t := k*(k-1)^2-1
  have hk1 : (17903/10000 : ℝ) ≤ k := hk.1
  have hk2 : k ≤ 17904/10000 := hk.2
  have hlow : (17903/10000 : ℝ)*(7903/10000)^2 ≤ k*(k-1)^2 := by
    gcongr <;> linarith
  have hhigh : k*(k-1)^2 ≤ (17904/10000 : ℝ)*(7904/10000)^2 := by
    gcongr <;> linarith
  have h3 : criticalOrbit k 3 = -t := by
    norm_num [criticalOrbit,Q,t] <;> ring
  have h6 : criticalOrbit k 6 = t := by
    unfold relation at hroot
    linarith only [h3,hroot]
  have hzero : ((complexMap k)^[3]) 0 = -(t : ℂ) := by
    simpa only [Complex.ofReal_zero, ← criticalOrbit_eq_iterate, h3, Complex.ofReal_neg]
      using model_cast k 0 3
  have hsix : ((complexMap k)^[6]) 0 = (t : ℂ) := by
    simpa only [Complex.ofReal_zero, ← criticalOrbit_eq_iterate, h6] using model_cast k 0 6
  have hfixed : ((complexMap k)^[3]) (-(t : ℂ)) = (t : ℂ) := by
    rw [← hzero, ← iterate_add_apply]
    exact hsix
  have heven : ((complexMap k)^[3]) (-(t : ℂ)) =
      ((complexMap k)^[3]) (t : ℂ) := by
    change complexMap k (complexMap k (complexMap k (-(t : ℂ)))) =
      complexMap k (complexMap k (complexMap k (t : ℂ)))
    simp only [complexMap, neg_sq]
  exact ⟨t, by dsimp [t]; linarith only [hlow],
    by dsimp [t]; linarith only [hhigh], hzero, heven.symm.trans hfixed⟩

private theorem model_monic_conjugacy (k : ℝ) (n : ℕ) (z : ℂ) :
    ((quadraticMap (-k))^[n]) (-(k : ℂ)*z) =
      -(k : ℂ)*((complexMap k)^[n]) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp only [quadraticMap, complexMap, Complex.ofReal_neg]
    ring

private theorem model_vertical_bound {k t : ℝ} (hk : k ∈ Icc (179/100 : ℝ) (9/5))
    (hfix : ((complexMap k)^[3]) (t : ℂ) = (t : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, |y| ≤ 1/2 →
      ‖((complexMap k)^[3]) (horizontal y t)‖^2 ≤ t^2+C*y^2 := by
  have hk0 : 0 < k := by linarith [hk.1]
  have hk2 : k ≤ 2 := by linarith [hk.2]
  have hf : ((quadraticMap (-k))^[3]) ((-k*t : ℝ) : ℂ) = ((-k*t : ℝ) : ℂ) := by
    push_cast
    rw [model_monic_conjugacy,hfix]
  obtain ⟨C,hC,hb⟩ := physical_vertical_norm_bound (-k) (-k*t) 3 hf
  refine ⟨C,hC,?_⟩
  intro y hy
  have hy' : |(-k)*y| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_pos hk0]
    nlinarith only [mul_le_mul hk2 hy (abs_nonneg y) (by norm_num : (0:ℝ) ≤ 2)]
  have hh : horizontal (-k*y) (-k*t) = -(k : ℂ)*horizontal y t := by
    unfold horizontal
    push_cast
    ring
  have he := hb (-k*y) hy'
  rw [hh, model_monic_conjugacy, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hk0, mul_pow] at he
  by_contra! hbad
  have hcontra := mul_lt_mul_of_pos_left hbad (show 0 < k^2 by positivity)
  nlinarith only [he,hcontra]

private theorem third_limit_error {p : ℕ} (hp : 17 ≤ p) {c k : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hr : relation k = 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1/6) :
    ‖((normalizedReturn c p)^[3]) z-((complexMap k)^[3]) z‖ ≤ 733026*scale p := by
  have hkbox : k ∈ Icc (179/100 : ℝ) (9/5) :=
    ⟨by linarith [hk.1],by linarith [hk.2]⟩
  have ha := (actual_phase_bounds hp hc (show ‖z‖ ≤ outerRadius from hz)).2.2.2
  have hm := (perturbed_phase_bounds (complexMap k) hkbox (ε := 0)
    (by norm_num) (by norm_num) (fun _ _ => by simp) (show ‖z‖ ≤ outerRadius from hz)).2.2.2
  have hk0 : 0 ≤ k := by linarith [hkbox.1]
  have hk2 : k ≤ 2 := by linarith [hkbox.2]
  let e := 23646*scale p
  have hb : ∀ n : ℕ, n ≤ 3 →
      ‖((normalizedReturn c p)^[n]) z-((complexMap k)^[n]) z‖ ≤ errorCoefficient n*e := by
    intro n
    induction n with
    | zero => intro _; simp [errorCoefficient]
    | succ n ih =>
      intro hn
      have hn' : n ≤ 3 := by omega
      have hF := actual_tip_limit_map_error hp hc hk hr (ha n hn').le
      have hL := quadratic_disk_lipschitz k hk0 hk2
        (((normalizedReturn c p)^[n]) z) (((complexMap k)^[n]) z)
        (ha n hn').le (hm n hn').le
      rw [iterate_succ_apply',iterate_succ_apply']
      calc
        _ ≤ ‖normalizedReturn c p (((normalizedReturn c p)^[n]) z)-
            complexMap k (((normalizedReturn c p)^[n]) z)‖+
            ‖complexMap k (((normalizedReturn c p)^[n]) z)-
            complexMap k (((complexMap k)^[n]) z)‖ := by
              simpa only [dist_eq_norm] using dist_triangle
                (normalizedReturn c p (((normalizedReturn c p)^[n]) z))
                (complexMap k (((normalizedReturn c p)^[n]) z))
                (complexMap k (((complexMap k)^[n]) z))
        _ ≤ e+5*(errorCoefficient n*e) := add_le_add hF
          ((show ‖complexMap k (((normalizedReturn c p)^[n]) z)-
            complexMap k (((complexMap k)^[n]) z)‖ ≤
            5*‖((normalizedReturn c p)^[n]) z-((complexMap k)^[n]) z‖ from hL).trans
            (mul_le_mul_of_nonneg_left (ih hn') (by norm_num)))
        _ = errorCoefficient (n+1)*e := by simp only [errorCoefficient]; ring
  have h := hb 3 le_rfl
  norm_num [errorCoefficient,e] at h ⊢
  linarith only [h]

private theorem model_transfer_restriction {p : ℕ} (hp : 17 ≤ p) {c R s : ℝ}
    (hc : ActualTip p c) (hs : 0 < s) (hsR : s < R) (hsmax : s ≤ 1/6)
    (hzero : ‖((normalizedReturn c p)^[3]) 0‖ < R)
    (hbarrier : ∀ z : ℂ, ‖z‖ = s → R < ‖((normalizedReturn c p)^[3]) z‖) :
    ThreeLevelDomains.Restriction c (3*p) (criticalValue c p*R) (criticalValue c p*s) := by
  let d := criticalValue c p
  have hd : 0 < d := hc.2.1
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hscale (z : ℂ) :
      ((quadraticMap c)^[3*p]) ((d : ℂ)*z) =
        (d : ℂ)*((normalizedReturn c p)^[3]) z :=
    (normalized_iterate_scale c p hd.ne' 3 z).symm
  have hnorm (z : ℂ) : ‖(d : ℂ)*z‖ = d*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hcancel (z : ℂ) : (d : ℂ)*(z/(d : ℂ)) = z := by field_simp
  have hnormdiv (z : ℂ) : ‖z/(d : ℂ)‖ = ‖z‖/d := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply ThreeLevelDomains.restriction_of_estimates c (3*p) (d*R) (d*s)
    (by omega) (mul_pos hd hs) (mul_lt_mul_of_pos_left hsR hd)
  · have hh := hscale 0
    simp only [mul_zero] at hh
    rw [hh,hnorm]
    exact mul_lt_mul_of_pos_left hzero hd
  · intro z hz
    have hzd : ‖z/(d : ℂ)‖ = s := by rw [hnormdiv,hz]; field_simp
    have hb := hbarrier _ hzd
    calc
      d*R < d*‖((normalizedReturn c p)^[3]) (z/(d : ℂ))‖ :=
        mul_lt_mul_of_pos_left hb hd
      _ = ‖((quadraticMap c)^[3*p]) z‖ := by
        rw [← hnorm,← hscale,hcancel]
  · intro z w hz hw
    have hz' : ‖z/(d : ℂ)‖ ≤ 1/6 := by
      rw [hnormdiv]
      exact ((div_le_iff₀ hd).mpr (by linarith only [hz])).trans hsmax
    have hw' : ‖w/(d : ℂ)‖ ≤ 1/6 := by
      rw [hnormdiv]
      exact ((div_le_iff₀ hd).mpr (by linarith only [hw])).trans hsmax
    have hcol := actual_three_return_collision_iff hp hc hz' hw'
    constructor
    · intro he
      have he' : ((normalizedReturn c p)^[3]) (z/(d : ℂ)) =
          ((normalizedReturn c p)^[3]) (w/(d : ℂ)) := by
        apply mul_left_cancel₀ hdC
        rw [← hscale,← hscale,hcancel,hcancel,he]
      rcases hcol.mp he' with h | h
      · exact Or.inl (by calc
          z = (d : ℂ)*(z/(d : ℂ)) := (hcancel z).symm
          _ = w := by rw [h,hcancel])
      · exact Or.inr (by calc
          z = (d : ℂ)*(z/(d : ℂ)) := (hcancel z).symm
          _ = -w := by rw [h,mul_neg,hcancel])
    · intro h
      have h' : z/(d : ℂ) = w/(d : ℂ) ∨ z/(d : ℂ) = -(w/(d : ℂ)) := by
        rcases h with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h,neg_div])
      have he := hcol.mpr h'
      calc
        ((quadraticMap c)^[3*p]) z =
            (d : ℂ)*((normalizedReturn c p)^[3]) (z/(d : ℂ)) := by rw [← hscale,hcancel]
        _ = (d : ℂ)*((normalizedReturn c p)^[3]) (w/(d : ℂ)) := by rw [he]
        _ = ((quadraticMap c)^[3*p]) w := by rw [← hscale,hcancel]

/-- Genuine proper two-sheeted restrictions of the literal three-return
to centered physical disks strictly smaller than the archived fixed
target, with arbitrarily small standard joining extremal length.
The full invariant physical critical interval remains in the source. -/
theorem actual_shrunk_collar_arbitrarily_small (B : ℝ) (hB : 0 < B) (N : ℕ) :
    ∃ p : ℕ, 17 ≤ p ∧ N ≤ p ∧ ∃ c R s : ℝ,
      ActualTip p c ∧ R < criticalValue c p/6 ∧
      ThreeLevelDomains.Restriction c (3*p) R s ∧
      physicalInterval c p ⊆ ThreeLevelDomains.source c (3*p) R ∧
      extremalLength (closure (ThreeLevelDomains.source c (3*p) R)) R ≤
        ENNReal.ofReal (1/(2*B)) := by
  obtain ⟨k,hk,hroot,hfamily⟩ := exists_actual_tips_with_coefficient_limit
  have hkbox : k ∈ Icc (179/100 : ℝ) (9/5) :=
    ⟨by linarith [hk.1],by linarith [hk.2]⟩
  obtain ⟨t,htlo,hthi,htzero,htfix⟩ := model_endpoint hk hroot
  have ht : 0 < t := by linarith
  obtain ⟨C,hC,hvertical⟩ := model_vertical_bound hkbox htfix
  let δ := min (1/1000 : ℝ) (min (1/(2*B)) (t/(4*(C+1)*B^2)))
  have hden : 0 < 4*(C+1)*B^2 := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδmax : δ ≤ 1/1000 := min_le_left _ _
  have hδB : δ ≤ 1/(2*B) := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ ≤ t/(4*(C+1)*B^2) := (min_le_right _ _).trans (min_le_right _ _)
  have hBδ : B*δ ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 2*B by positivity)).mp hδB
    nlinarith only [h]
  have hbudget : 4*(C+1)*(B^2*δ^2) ≤ t*δ := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).mp hδC) hδ.le
    nlinarith only [h]
  let R := t+δ
  let s := t+3*δ/4
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : s < R := by dsimp [s,R]; linarith
  have hsmax : s ≤ 13/100 := by dsimp [s]; linarith
  have hRmax : R < 1/6 := by dsimp [R]; linarith
  have hbase : Tendsto (fun n : ℕ => (1/4 : ℝ)^n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (733026:ℝ)*scale (n+17)) atTop (𝓝 0) := by
    simpa only [scale,pow_add,mul_zero,zero_mul] using
      (hbase.mul_const ((1/4 : ℝ)^17)).const_mul (733026:ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, (733026:ℝ)*scale (n+17) < δ/4 :=
    (tendsto_order.mp hlim).2 _ (by positivity)
  obtain ⟨n,hnerr,hnN⟩ := (hev.and (eventually_ge_atTop N)).exists
  let p := n+17
  have hp : 17 ≤ p := by dsimp [p]; omega
  have hpN : N ≤ p := by dsimp [p]; omega
  obtain ⟨c,hc,_⟩ := hfamily p hp
  let d := criticalValue c p
  have hd : 0 < d := hc.2.1
  have herr {z : ℂ} (hz : ‖z‖ ≤ 1/6) :
      ‖((normalizedReturn c p)^[3]) z-((complexMap k)^[3]) z‖ < δ/4 :=
    (third_limit_error hp hc hk hroot hz).trans_lt hnerr
  have hzero' : ‖((normalizedReturn c p)^[3]) 0‖ < t+δ/4 := by
    have h := herr (z:=0) (by simp)
    have he := norm_le_norm_sub_add (((normalizedReturn c p)^[3]) 0)
      (((complexMap k)^[3]) 0)
    rw [htzero,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at he
    rw [htzero] at h
    linarith only [h,he]
  have hzero : ‖((normalizedReturn c p)^[3]) 0‖ < R := by dsimp [R]; linarith
  have hbarrier (z : ℂ) (hz : ‖z‖ = s) :
      R < ‖((normalizedReturn c p)^[3]) z‖ := by
    have hm := model_circle_minimum hkbox hz
    have hg := model_radial_expansion hkbox htlo (show t ≤ s by dsimp [s]; linarith) hsmax
    rw [htfix,Complex.ofReal_re] at hg
    have hre := (le_abs_self (((complexMap k)^[3]) (s : ℂ)).re).trans
      (Complex.abs_re_le_norm _)
    have he := herr (show ‖z‖ ≤ 1/6 by rw [hz]; linarith)
    have ht' := norm_le_norm_sub_add (((complexMap k)^[3]) z)
      (((normalizedReturn c p)^[3]) z)
    rw [norm_sub_rev] at ht'
    dsimp [R,s] at hg ⊢
    linarith only [hm,hg,hre,he,ht',hδ]
  have hrestriction := model_transfer_restriction hp hc hs hsR
    (hsmax.trans (by norm_num)) hzero hbarrier
  have hnorm (z : ℂ) : ‖(d : ℂ)*z‖ = d*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hsection (y : ℝ) (hy : |y| ≤ B*δ) :
      ‖horizontal y t‖ ≤ s ∧ ‖((normalizedReturn c p)^[3]) (horizontal y t)‖ < R := by
    have hy2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs,mul_pow] at hy2
    have hyC := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ 4*(C+1) by positivity)
    have hbudget' : 4*(C+1)*y^2 ≤ t*δ := by linarith only [hyC,hbudget]
    have hy2' : 4*y^2 ≤ t*δ := by
      nlinarith only [hbudget',mul_nonneg hC.le (sq_nonneg y)]
    have hyC' : 4*C*y^2 ≤ t*δ := by
      nlinarith only [hbudget',sq_nonneg y]
    have hnorm' := horizontal_norm_sq y t
    have hfirst : ‖horizontal y t‖ ≤ s := by
      by_contra! hb
      have hbad := mul_self_lt_mul_self hs.le hb
      dsimp [s] at hbad
      nlinarith only [hbad,hnorm',hy2',mul_pos ht hδ,sq_nonneg δ]
    have hg := hvertical y (hy.trans hBδ)
    have hsecond : ‖((complexMap k)^[3]) (horizontal y t)‖ < t+δ/2 := by
      by_contra! hb
      have hbad := mul_self_le_mul_self (show 0 ≤ t+δ/2 by positivity) hb
      nlinarith only [hbad,hg,hyC',mul_pos ht hδ,sq_nonneg δ]
    have he := herr (hfirst.trans (hsmax.trans (by norm_num)))
    have htri := norm_le_norm_sub_add
      (((normalizedReturn c p)^[3]) (horizontal y t))
      (((complexMap k)^[3]) (horizontal y t))
    exact ⟨hfirst,by dsimp [R]; linarith only [hsecond,he,htri,hδ]⟩
  have hstrip : ∀ y ∈ Icc (-(d*(B*δ))) (d*(B*δ)),
      horizontal y (d*t) ∈ closure (ThreeLevelDomains.source c (3*p) (d*R)) := by
    intro y hy
    let v := y/d
    have hv : |v| ≤ B*δ := by
      dsimp [v]
      rw [abs_div,abs_of_pos hd]
      apply (div_le_iff₀ hd).mpr
      have hh := abs_le.mpr hy
      nlinarith only [hh]
    obtain ⟨hvnorm,hvmap⟩ := hsection v hv
    have he : horizontal y (d*t) = (d : ℂ)*horizontal v t := by
      have hey : d*v = y := by dsimp [v]; field_simp
      unfold horizontal
      push_cast
      have heyC : (d : ℂ)*(v : ℂ) = (y : ℂ) := by exact_mod_cast hey
      linear_combination -Complex.I*heyC
    apply subset_closure
    apply hrestriction.exhaustion
    · rw [he,hnorm]
      exact mul_le_mul_of_nonneg_left hvnorm hd.le
    · rw [he,← normalized_iterate_scale c p hd.ne' 3,hnorm]
      exact mul_lt_mul_of_pos_left hvmap hd
  have hcrit := normalized_iterate_scale c p hd.ne' 3 (0 : ℂ)
  simp only [mul_zero,ThreeReturnParent.quadratic_iterate_zero] at hcrit
  rw [critical_third_eq_negative_scale hp hc] at hcrit
  have hcrnorm := congrArg norm hcrit
  rw [hnorm,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_pos hd,abs_of_pos (centralRadius_pos hp hc)] at hcrnorm
  have hcr : centralRadius c p < t+δ/4 := by
    by_contra! hb
    have hh := mul_le_mul_of_nonneg_left hb hd.le
    have hh' := mul_lt_mul_of_pos_left hzero' hd
    linarith only [hcrnorm,hh,hh']
  have hcarrier_norm {z : ℂ} (hz : z ∈ physicalInterval c p) :
      ‖z‖ ≤ d*centralRadius c p := by
    rw [physicalInterval_eq hp hc,critical_third_eq_negative_scale hp hc,
      critical_sixth_eq_scale hp hc] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hv.1],hv.2⟩
  have hcarrier : physicalInterval c p ⊆ ThreeLevelDomains.source c (3*p) (d*R) := by
    intro z hz
    have hn := hcarrier_norm hz
    have hm := hcarrier_norm (physical_interval_invariant hp hc hz)
    apply hrestriction.exhaustion
    · exact hn.trans (mul_le_mul_of_nonneg_left (by dsimp [s]; linarith) hd.le)
    · exact hm.trans_lt (mul_lt_mul_of_pos_left (by dsimp [R]; linarith) hd)
  have hinside := hrestriction.closure_inside.trans (ball_subset_ball hrestriction.radius_lt.le)
  have hxR : d*t < d*R := mul_lt_mul_of_pos_left (by dsimp [R]; linarith) hd
  have hh : 0 < d*(B*δ) := by positivity
  have hel := strip_extremalLength_upper hrestriction.compact_closure hinside
    (mul_nonneg hd.le ht.le) hxR hh hstrip
  have hratio : (d*R-d*t)/(2*(d*(B*δ))) = 1/(2*B) := by
    dsimp [R]
    field_simp [hd.ne',hB.ne',hδ.ne'] <;> ring
  rw [hratio] at hel
  exact ⟨p,hp,hpN,c,d*R,d*s,hc,by
    have hh' := mul_lt_mul_of_pos_left hRmax hd
    linarith only [hh'],hrestriction,hcarrier,hel⟩

end
end ThreeReturnShrinkingDegeneration
