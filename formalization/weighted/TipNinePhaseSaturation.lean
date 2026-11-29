import DepthThreeReal
import QuadraticEscapeFullness
import Mathlib

/-!
# Physical nine-phase saturation of the direct-decoration real spine

The accepted physical source (#155) has two clocks: the six-iterate
inverse-cylinder shift, and the nine-iterate primitive return. This
file constructs the real compact packet by actual polynomial
preimages, rather than selecting a new list of atoms. Its finite
forward saturation is computed exactly. The quotient is the fixed
gap integral and the dynamics is the descended physical map.

The original native virtual-Molecule proof-use catalogue is not
constructed by this physical direct-decoration result.
-/

namespace LoopsTipNinePhaseSaturation

open Set Function Topology MeasureTheory
open LoopsFormal.Period27
open LoopsDepthThreeReal
open QuadraticEscape LoopsStationaryFiberDynamics LoopsQuadraticEscapeFullness

noncomputable section

def f (c x : ℝ) : ℝ := x^2+c

def R (c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => f c (R c n x)

theorem R_shift (c : ℝ) (n : ℕ) (x : ℝ) :
    R c (n+1) x = R c n (f c x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f c (R c (n+1) x) = f c (R c n (f c x))
    rw [ih]

theorem R_add (c : ℝ) (m n : ℕ) (x : ℝ) :
    R c (m+n) x = R c n (R c m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f c (R c (m+n) x) = f c (R c n (R c m x))
    rw [ih]

theorem R_continuous (c : ℝ) (n : ℕ) : Continuous (R c n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    change Continuous (fun x => (R c n x)^2+c)
    exact (ih.pow 2).add continuous_const

theorem R_even (c : ℝ) (n : ℕ) (x : ℝ) :
    R c (n+1) (-x) = R c (n+1) x := by
  rw [R_shift,R_shift]
  have h : f c (-x) = f c x := by simp [f]
  rw [h]

theorem complex_R (c : ℝ) (n : ℕ) (x : ℝ) :
    orbit (c : ℂ) n (x : ℂ) = (R c n x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (orbit (c : ℂ) n (x : ℂ))^2+(c : ℂ) =
      ((R c n x)^2+c : ℝ)
    rw [ih]
    push_cast
    rfl

def P (c : ℝ) (n : ℕ) : ℝ := R c n 0

theorem P_eq_polynomial (c : ℝ) (n : ℕ) :
    P c n = LoopsRealPeriod27.polynomial n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (P c n)^2+c = LoopsRealPeriod27.polynomial (n+1) c
    rw [polynomial_succ,ih]

/-- Exact accepted parameter bracket; the existing real arithmetic
engine proves root existence and uniqueness. -/
def grid : Int := 2^224
def key : Int := -607918036626757496169199575185708826140
def chart : Bounds := ⟨key*2^96,(key+1)*2^96⟩

def TipParameter (c : ℝ) : Prop :=
  (chart.lo : ℝ)/(grid : ℝ) < c ∧ c < (chart.hi : ℝ)/(grid : ℝ) ∧
    collisionPolynomial 3 c = 0

theorem tip_root_certificate : LoopsFormal.DepthThree.RootCertificate grid 3 chart := by
  decide +kernel

theorem unique_tip_parameter : ∃! c : ℝ, TipParameter c :=
  certified_unique_real_root tip_root_certificate

def tip : ℝ := Classical.choose unique_tip_parameter.exists

theorem tip_parameter : TipParameter tip :=
  Classical.choose_spec unique_tip_parameter.exists

theorem chart_scale_pos : 0 < grid := by decide +kernel

theorem chart_scale_real_pos : (0:ℝ) < (grid : ℝ) := by exact_mod_cast chart_scale_pos

theorem parameter_enclosed (c : ℝ) (hc : TipParameter c) :
    RealEnclosed grid chart c :=
  (realEnclosed_iff chart_scale_pos chart c).2 ⟨hc.1.le,hc.2.1.le⟩

theorem parameter_coarse (c : ℝ) (hc : TipParameter c) :
    -(9:ℝ)/5 < c ∧ c < -(7:ℝ)/4 := by
  have hl : -(9:ℝ)/5 < (chart.lo : ℝ)/(grid : ℝ) := by
    norm_num [chart,key,grid]
  have hr : (chart.hi : ℝ)/(grid : ℝ) < -(7:ℝ)/4 := by
    norm_num [chart,key,grid]
  exact ⟨hl.trans hc.1,hc.2.1.trans hr⟩

theorem tip_equation (c : ℝ) (hc : TipParameter c) : P c 18 = -P c 9 := by
  have h := hc.2.2
  change LoopsRealPeriod27.polynomial 9 c + LoopsRealPeriod27.polynomial 18 c = 0 at h
  rw [← P_eq_polynomial,← P_eq_polynomial] at h
  linarith

theorem P_periodic_tail (c : ℝ) (hc : TipParameter c) (k : ℕ) :
    P c (19+k) = P c (10+k) := by
  induction k with
  | zero =>
    change (P c 18)^2+c = (P c 9)^2+c
    rw [tip_equation c hc]
    ring
  | succ k ih =>
    change (P c (19+k))^2+c = (P c (10+k))^2+c
    rw [ih]

theorem R_enclosed (S : Int) (hS : 0 < S) (C B : Bounds)
    (c x : ℝ) (hc : RealEnclosed S C c) (hx : RealEnclosed S B x) (n : ℕ) :
    RealEnclosed S (pointAfterAt S n C B) (R c n x) := by
  induction n generalizing B x with
  | zero => exact hx
  | succ n ih =>
    rw [R_shift]
    change RealEnclosed S (pointAfterAt S n C (addBounds (squareBoundsAt S B) C))
      (R c n (x^2+c))
    exact ih _ _ (real_add_enclosed (real_square_enclosed hS hx) hc)

def criticalBox (n : ℕ) := pointAfterAt grid n chart zeroBound

theorem critical_enclosed (c : ℝ) (hc : TipParameter c) (n : ℕ) :
    RealEnclosed grid (criticalBox n) (P c n) :=
  R_enclosed grid chart_scale_pos chart zeroBound c 0
    (parameter_enclosed c hc) (by simp [RealEnclosed,zeroBound]) n

private theorem scaled_pos {B : Bounds} {x : ℝ}
    (h : RealEnclosed grid B x) (hb : 0 < B.lo) : 0 < x := by
  have hh : (0:ℝ) < (B.lo : ℝ) := by exact_mod_cast hb
  exact pos_of_mul_pos_left (hh.trans_le h.1) chart_scale_real_pos.le

private theorem scaled_neg {B : Bounds} {x : ℝ}
    (h : RealEnclosed grid B x) (hb : B.hi < 0) : x < 0 := by
  have hh : (B.hi : ℝ) < (0:ℝ) := by exact_mod_cast hb
  exact neg_of_mul_neg_left (h.2.trans_lt hh) chart_scale_real_pos.le

private theorem scaled_lower {B : Bounds} {x : ℝ} (m k : Int) (hk : 0 < k)
    (h : RealEnclosed grid B x) (hb : m*grid < k*B.lo) :
    (m:ℝ)/(k:ℝ) < x := by
  have hb' : (m:ℝ)*(grid:ℝ) < (k:ℝ)*(B.lo:ℝ) := by exact_mod_cast hb
  have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  apply (div_lt_iff₀ hk').2
  apply (mul_lt_mul_iff_right₀ chart_scale_real_pos).1
  have hh := mul_le_mul_of_nonneg_left h.1 hk'.le
  nlinarith only [hb',hh]

private theorem scaled_upper {B : Bounds} {x : ℝ} (m k : Int) (hk : 0 < k)
    (h : RealEnclosed grid B x) (hb : k*B.hi < m*grid) :
    x < (m:ℝ)/(k:ℝ) := by
  have hb' : (k:ℝ)*(B.hi:ℝ) < (m:ℝ)*(grid:ℝ) := by exact_mod_cast hb
  have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  apply (lt_div_iff₀ hk').2
  apply (mul_lt_mul_iff_right₀ chart_scale_real_pos).1
  have hh := mul_le_mul_of_nonneg_left h.2 hk'.le
  nlinarith only [hb',hh]

theorem source_critical_integer_bounds :
    0 < (criticalBox 3).lo ∧ 5*(criticalBox 3).hi < grid ∧
    10*(criticalBox 6).hi < -grid ∧
    -grid < 32*(criticalBox 9).lo ∧ (criticalBox 9).hi < 0 ∧
    0 < (criticalBox 18).lo ∧ 32*(criticalBox 18).hi < grid := by
  decide +kernel

theorem source_critical_bounds (c : ℝ) (hc : TipParameter c) :
    0 < P c 3 ∧ P c 3 < 1/5 ∧ P c 6 < -(1:ℝ)/10 ∧
    -(1:ℝ)/32 < P c 9 ∧ P c 9 < 0 ∧
    0 < P c 18 ∧ P c 18 < 1/32 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := source_critical_integer_bounds
  refine ⟨scaled_pos (critical_enclosed c hc 3) h1,?_,?_,?_,
    scaled_neg (critical_enclosed c hc 9) h5,
    scaled_pos (critical_enclosed c hc 18) h6,?_⟩
  · simpa using scaled_upper 1 5 (by decide) (critical_enclosed c hc 3) h2
  · simpa using scaled_upper (-1) 10 (by decide) (critical_enclosed c hc 6) h3
  · simpa using scaled_lower (-1) 32 (by decide) (critical_enclosed c hc 9) h4
  · simpa using scaled_upper 1 32 (by decide) (critical_enclosed c hc 18) h7

-- A dividing point is constructed from the exact real orbit, not
-- supplied in a hypothetical virtual-block record.
def pointBox (m k : Int) : Bounds :=
  ⟨m*grid/k,- ((-(m*grid))/k)⟩

theorem pointBox_enclosed (m k : Int) (hk : 0 < k) :
    RealEnclosed grid (pointBox m k) ((m:ℝ)/(k:ℝ)) := by
  have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hlo : ((m*grid/k : Int):ℝ)*(k:ℝ) ≤ (m:ℝ)*(grid:ℝ) := by
    exact_mod_cast signed_floor_rounds_outward (m*grid) k hk
  have hhi : (m:ℝ)*(grid:ℝ) ≤ ((- ((-(m*grid))/k) : Int):ℝ)*(k:ℝ) := by
    exact_mod_cast signed_ceil_rounds_outward (m*grid) k hk
  change ((m*grid/k : Int):ℝ) ≤ (m:ℝ)/(k:ℝ)*(grid:ℝ) ∧
    (m:ℝ)/(k:ℝ)*(grid:ℝ) ≤ ((- ((-(m*grid))/k) : Int):ℝ)
  have he : (m:ℝ)/(k:ℝ)*(grid:ℝ)*(k:ℝ) = (m:ℝ)*(grid:ℝ) := by
    field_simp
    <;> ring
  exact ⟨le_of_mul_le_mul_right (by rw [he]; exact hlo) hk',
    le_of_mul_le_mul_right (by rw [he]; exact hhi) hk'⟩

def fixedLowerBox := pointAfterAt grid 3 chart (pointBox 3 32)
def fixedUpperBox := pointAfterAt grid 3 chart (pointBox 1 10)

theorem dividing_sign_integer :
    3*grid < 32*fixedLowerBox.lo ∧ 10*fixedUpperBox.hi < grid := by
  decide +kernel

private theorem eval_point_enclosed (c : ℝ) (hc : TipParameter c) (m k : Int)
    (hk : 0 < k) (n : ℕ) :
    RealEnclosed grid (pointAfterAt grid n chart (pointBox m k))
      (R c n ((m:ℝ)/(k:ℝ))) :=
  R_enclosed grid chart_scale_pos chart (pointBox m k) c _
    (parameter_enclosed c hc) (pointBox_enclosed m k hk) n

private theorem dividing_signs (c : ℝ) (hc : TipParameter c) :
    (3/32:ℝ) < R c 3 (3/32) ∧ R c 3 (1/10) < (1/10:ℝ) := by
  have hl := scaled_lower 3 32 (by decide) (eval_point_enclosed c hc 3 32 (by decide) 3)
    dividing_sign_integer.1
  have hr := scaled_upper 1 10 (by decide) (eval_point_enclosed c hc 1 10 (by decide) 3)
    dividing_sign_integer.2
  exact ⟨by simpa using hl,by simpa using hr⟩

private theorem fixed_of_signs (g : ℝ → ℝ) (hg : Continuous g)
    (hl : (3/32:ℝ) < g (3/32)) (hr : g (1/10) < 1/10) :
    ∃ a : ℝ, 3/32 < a ∧ a < 1/10 ∧ g a = a := by
  let F : ℝ → ℝ := fun x => x-g x
  have hF : Continuous F := continuous_id.sub hg
  have hleft : F (3/32) < 0 := sub_neg.mpr hl
  have hright : 0 < F (1/10) := sub_pos.mpr hr
  obtain ⟨a,ha,hzero⟩ := (intermediate_value_Icc
    (by norm_num : (3/32:ℝ) ≤ 1/10) hF.continuousOn)
    (show (0:ℝ) ∈ Icc (F (3/32)) (F (1/10)) from ⟨hleft.le,hright.le⟩)
  refine ⟨a,?_,?_,?_⟩
  · exact lt_of_le_of_ne ha.1 (fun h => (ne_of_lt hleft) (h ▸ hzero))
  · exact lt_of_le_of_ne ha.2 (fun h => (ne_of_gt hright) (h ▸ hzero))
  · change a-g a = 0 at hzero
    linarith only [hzero]

theorem dividing_exists (c : ℝ) (hc : TipParameter c) :
    ∃ a : ℝ, 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a :=
  fixed_of_signs (R c 3) (R_continuous c 3)
    (dividing_signs c hc).1 (dividing_signs c hc).2

def aTip : ℝ := Classical.choose (dividing_exists tip tip_parameter)

theorem aTip_spec : 3/32 < aTip ∧ aTip < 1/10 ∧ R tip 3 aTip = aTip :=
  Classical.choose_spec (dividing_exists tip tip_parameter)

def I (a : ℝ) : Set ℝ := Icc (-a) a

def K (c : ℝ) : Set ℝ := Icc (P c 9) (P c 18)

theorem K_contains_zero (c : ℝ) (hc : TipParameter c) : 0 ∈ K c := by
  have h := source_critical_bounds c hc
  exact ⟨h.2.2.2.2.1.le,h.2.2.2.2.2.1.le⟩

theorem K_in_spine (c a : ℝ) (hc : TipParameter c) (ha : 3/32 < a) :
    K c ⊆ I a := by
  have h := source_critical_bounds c hc
  intro x hx
  exact ⟨by linarith [hx.1,h.2.2.2.1],by linarith [hx.2,h.2.2.2.2.2.2]⟩

theorem G_negative_first (c : ℝ) (hc : TipParameter c) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) (1/5)) : f c x < 0 := by
  have hh := parameter_coarse c hc
  have hx2 : x^2 ≤ (1/5:ℝ)^2 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  unfold f
  linarith

theorem G_positive_second (c : ℝ) (hc : TipParameter c) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) (1/5)) : 0 < f c (f c x) := by
  have hh := parameter_coarse c hc
  have hx2 : x^2 ≤ (1/5:ℝ)^2 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hy : f c x < -(17:ℝ)/10 := by unfold f; linarith
  have hsq : (17/10:ℝ)^2 ≤ (f c x)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -(f c x)-(17:ℝ)/10 by linarith)
      (show 0 ≤ -(f c x)+(17:ℝ)/10 by linarith)]
  change 0 < (f c x)^2+c
  linarith

private theorem f_strictMono_nonneg (c : ℝ) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    f c x < f c y := by
  unfold f
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < y+x by linarith)]

private theorem f_strictAnti_nonpos (c : ℝ) {x y : ℝ} (hy : y ≤ 0) (h : x < y) :
    f c y < f c x := by
  unfold f
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < -x-y by linarith)]

theorem G_strictAnti (c : ℝ) (hc : TipParameter c) :
    StrictAntiOn (R c 3) (Icc (0:ℝ) (1/5)) := by
  intro x hx y hy hxy
  have h1 := f_strictMono_nonneg c hx.1 hxy
  have h2 := f_strictAnti_nonpos c (G_negative_first c hc y hy).le h1
  have h3 := f_strictMono_nonneg c (G_positive_second c hc y hy).le h2
  exact h3

theorem dividing_unique (c : ℝ) (hc : TipParameter c) (a b : ℝ)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a)
    (hb : 3/32 < b ∧ b < 1/10 ∧ R c 3 b = b) : a = b := by
  have ha' : a ∈ Icc (0:ℝ) (1/5) := ⟨by linarith [ha.1],by linarith [ha.2.1]⟩
  have hb' : b ∈ Icc (0:ℝ) (1/5) := ⟨by linarith [hb.1],by linarith [hb.2.1]⟩
  rcases lt_trichotomy a b with h | h | h
  · have hs := G_strictAnti c hc ha' hb' h
    rw [ha.2.2,hb.2.2] at hs
    linarith
  · exact h
  · have hs := G_strictAnti c hc hb' ha' h
    rw [ha.2.2,hb.2.2] at hs
    linarith

theorem G_positive_range (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) a) :
    R c 3 x ∈ Icc a (P c 3) := by
  have ha' : a ∈ Icc (0:ℝ) (1/5) := ⟨by linarith [ha.1],by linarith [ha.2.1]⟩
  have hx' : x ∈ Icc (0:ℝ) (1/5) := ⟨hx.1,hx.2.trans ha'.2⟩
  have hm := (G_strictAnti c hc).antitoneOn
  refine ⟨?_,?_⟩
  · rw [← ha.2.2]
    exact hm hx' ha' hx.2
  · exact hm (by constructor <;> norm_num) hx' hx.1

theorem G2_positive_strictMono (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    StrictMonoOn (R c 6) (Icc (0:ℝ) a) := by
  intro x hx y hy hxy
  have hc3 := (source_critical_bounds c hc).2.1
  have hx' : x ∈ Icc (0:ℝ) (1/5) := ⟨hx.1,by linarith [hx.2,ha.2.1]⟩
  have hy' : y ∈ Icc (0:ℝ) (1/5) := ⟨hy.1,by linarith [hy.2,ha.2.1]⟩
  have h1 := G_strictAnti c hc hx' hy' hxy
  have H (z : ℝ) (hz : z ∈ Icc (0:ℝ) a) :
      R c 3 z ∈ Icc (0:ℝ) (1/5) := by
    have h := G_positive_range c a hc ha z hz
    exact ⟨(by linarith [h.1,ha.1]),h.2.trans hc3.le⟩
  have h2 := G_strictAnti c hc (H y hy) (H x hx) h1
  have he (z : ℝ) : R c 6 z = R c 3 (R c 3 z) := R_add c 3 3 z
  rw [he,he]
  exact h2

theorem G2_at_ends (c a : ℝ) (ha : R c 3 a = a) :
    R c 6 a = a ∧ R c 6 (-a) = a := by
  have h : R c 6 a = a := (R_add c 3 3 a).trans (by rw [ha,ha])
  exact ⟨h,(R_even c 5 a).trans h⟩

theorem six_positive_preimage_exists (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) (y : ℝ) (hy : y ∈ I a) :
    ∃ x ∈ Icc (0:ℝ) a, R c 6 x = y := by
  have h0 : (0:ℝ) ≤ a := by linarith [ha.1]
  have h6 := (source_critical_bounds c hc).2.2.1
  have hL : R c 6 0 ≤ y := by change P c 6 ≤ y; linarith [hy.1,ha.2.1]
  have hR : y ≤ R c 6 a := by rw [(G2_at_ends c a ha.2.2).1]; exact hy.2
  exact (intermediate_value_Icc h0 (R_continuous c 6).continuousOn) ⟨hL,hR⟩

theorem six_positive_preimage_unique (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a)
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) a) (hy : y ∈ Icc (0:ℝ) a)
    (he : R c 6 x = R c 6 y) : x = y :=
  (G2_positive_strictMono c a hc ha).injOn hx hy he

-- The complete real compactum of the source can be defined without
-- choosing an inverse branch or an observation.
def approx (c a : ℝ) : ℕ → Set ℝ
  | 0 => I a
  | n+1 => K c ∪ (I a ∩ R c 6 ⁻¹' approx c a n)

def U (c a : ℝ) : Set ℝ := ⋂ n, approx c a n

theorem U_subset_spine (c a : ℝ) : U c a ⊆ I a := by
  intro x hx
  exact mem_iInter.mp hx 0

theorem K_subset_U (c a : ℝ) (hK : K c ⊆ I a) : K c ⊆ U c a := by
  intro x hx
  apply mem_iInter.mpr
  intro n
  cases n with
  | zero => exact hK hx
  | succ n => exact Or.inl hx

theorem approx_closed (c a : ℝ) (n : ℕ) : IsClosed (approx c a n) := by
  induction n with
  | zero => exact isClosed_Icc
  | succ n ih =>
    exact isClosed_Icc.union (isClosed_Icc.inter (ih.preimage (R_continuous c 6)))

theorem U_compact (c a : ℝ) : IsCompact (U c a) :=
  isCompact_Icc.of_isClosed_subset (isClosed_iInter (approx_closed c a))
    (U_subset_spine c a)

theorem U_unfold (c a : ℝ) (hK : K c ⊆ I a) :
    U c a = K c ∪ (I a ∩ R c 6 ⁻¹' U c a) := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ K c
    · exact Or.inl h
    · refine Or.inr ⟨U_subset_spine c a hx,mem_iInter.mpr (fun n => ?_)⟩
      exact ((mem_iInter.mp hx (n+1) :
        x ∈ K c ∪ (I a ∩ R c 6 ⁻¹' approx c a n)).resolve_left h).2
  · intro h
    apply mem_iInter.mpr
    intro n
    cases n with
    | zero => exact h.elim hK Prod.fst
    | succ n =>
      rcases h with hx | ⟨hx,hy⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx,mem_iInter.mp hy n⟩

theorem six_image_U (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    R c 6 '' U c a = U c a ∪ R c 6 '' K c := by
  have hK := K_in_spine c a hc ha.1
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [U_unfold c a hK] at hx
    rcases hx with h | h
    · exact Or.inr ⟨x,h,rfl⟩
    · exact Or.inl h.2
  · rintro y (hy | ⟨x,hx,rfl⟩)
    · obtain ⟨x,hx,he⟩ := six_positive_preimage_exists c a hc ha y (U_subset_spine c a hy)
      refine ⟨x,?_,he⟩
      rw [U_unfold c a hK]
      exact Or.inr ⟨⟨by linarith [hx.1,ha.1],hx.2⟩,by rw [mem_preimage,he]; exact hy⟩
    · exact ⟨x,K_subset_U c a hK hx,rfl⟩

theorem endpoints_in_U (c a : ℝ)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    -a ∈ U c a ∧ a ∈ U c a := by
  have h := G2_at_ends c a ha.2.2
  have hleft : -a ∈ I a := ⟨le_rfl,by linarith [ha.1]⟩
  have hright : a ∈ I a := ⟨by linarith [ha.1],le_rfl⟩
  have H (n : ℕ) : -a ∈ approx c a n ∧ a ∈ approx c a n := by
    induction n with
    | zero => exact ⟨hleft,hright⟩
    | succ n ih =>
      exact ⟨Or.inr ⟨hleft,by rw [mem_preimage,h.2]; exact ih.2⟩,
        Or.inr ⟨hright,by rw [mem_preimage,h.1]; exact ih.2⟩⟩
  exact ⟨mem_iInter.mpr (fun n => (H n).1),mem_iInter.mpr (fun n => (H n).2)⟩

-- Whole-terminal-packet sign test. The enclosure includes all points
-- in the interval, not just the postcritical orbit.
def packetBox : Bounds := ⟨-(grid/32),grid/32⟩
def packetImageBox (n : ℕ) : Bounds := pointAfterAt grid n chart packetBox

theorem packetBox_enclosed (x : ℝ) (hx : x ∈ Icc (-(1:ℝ)/32) (1/32)) :
    RealEnclosed grid packetBox x := by
  have hl : (-(1:ℝ)/32)*(grid:ℝ) = (packetBox.lo:ℝ) := by norm_num [packetBox,grid]
  have hr : (1/32:ℝ)*(grid:ℝ) = (packetBox.hi:ℝ) := by norm_num [packetBox,grid]
  exact ⟨hl ▸ mul_le_mul_of_nonneg_right hx.1 chart_scale_real_pos.le,
    hr ▸ mul_le_mul_of_nonneg_right hx.2 chart_scale_real_pos.le⟩

theorem packet_image_enclosed (c : ℝ) (hc : TipParameter c) (x : ℝ)
    (hx : x ∈ Icc (-(1:ℝ)/32) (1/32)) (n : ℕ) :
    RealEnclosed grid (packetImageBox n) (R c n x) :=
  R_enclosed grid chart_scale_pos chart packetBox c x
    (parameter_enclosed c hc) (packetBox_enclosed x hx) n

theorem packet_sign_integer :
    (packetImageBox 1).hi < 0 ∧ 0 < (packetImageBox 2).lo ∧
    0 < (packetImageBox 3).lo ∧ (packetImageBox 4).hi < 0 ∧
    0 < (packetImageBox 5).lo ∧ (packetImageBox 6).hi < 0 ∧
    (packetImageBox 7).hi < 0 ∧ 0 < (packetImageBox 8).lo := by
  decide +kernel

theorem packet_signs (c : ℝ) (hc : TipParameter c) (x : ℝ)
    (hx : x ∈ Icc (-(1:ℝ)/32) (1/32)) :
    R c 1 x < 0 ∧ 0 < R c 2 x ∧ 0 < R c 3 x ∧ R c 4 x < 0 ∧
    0 < R c 5 x ∧ R c 6 x < 0 ∧ R c 7 x < 0 ∧ 0 < R c 8 x := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := packet_sign_integer
  exact ⟨scaled_neg (packet_image_enclosed c hc x hx 1) h1,
    scaled_pos (packet_image_enclosed c hc x hx 2) h2,
    scaled_pos (packet_image_enclosed c hc x hx 3) h3,
    scaled_neg (packet_image_enclosed c hc x hx 4) h4,
    scaled_pos (packet_image_enclosed c hc x hx 5) h5,
    scaled_neg (packet_image_enclosed c hc x hx 6) h6,
    scaled_neg (packet_image_enclosed c hc x hx 7) h7,
    scaled_pos (packet_image_enclosed c hc x hx 8) h8⟩

private theorem step_mono (c : ℝ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    f c x ≤ f c y := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · exact (f_strictMono_nonneg c hx h).le

private theorem step_anti (c : ℝ) {x y : ℝ} (hy : y ≤ 0) (h : x ≤ y) :
    f c y ≤ f c x := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · exact (f_strictAnti_nonpos c hy h).le

theorem nine_mono_positive_packet (c : ℝ) (hc : TipParameter c) :
    MonotoneOn (R c 9) (Icc (0:ℝ) (1/32)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (-(1:ℝ)/32) (1/32) := ⟨by linarith [hx.1],hx.2⟩
  have hy' : y ∈ Icc (-(1:ℝ)/32) (1/32) := ⟨by linarith [hy.1],hy.2⟩
  obtain ⟨x1,x2,x3,x4,x5,x6,x7,x8⟩ := packet_signs c hc x hx'
  obtain ⟨y1,y2,y3,y4,y5,y6,y7,y8⟩ := packet_signs c hc y hy'
  have h1 : R c 1 x ≤ R c 1 y := step_mono c hx.1 hxy
  have h2 : R c 2 y ≤ R c 2 x := step_anti c y1.le h1
  have h3 : R c 3 y ≤ R c 3 x := step_mono c y2.le h2
  have h4 : R c 4 y ≤ R c 4 x := step_mono c y3.le h3
  have h5 : R c 5 x ≤ R c 5 y := step_anti c x4.le h4
  have h6 : R c 6 x ≤ R c 6 y := step_mono c x5.le h5
  have h7 : R c 7 y ≤ R c 7 x := step_anti c y6.le h6
  have h8 : R c 8 x ≤ R c 8 y := step_anti c x7.le h7
  exact step_mono c x8.le h8

theorem terminal_return (c : ℝ) (hc : TipParameter c) :
    R c 9 '' K c = K c := by
  have h := source_critical_bounds c hc
  have hsym := tip_equation c hc
  have hr : 0 < P c 18 := h.2.2.2.2.2.1
  have hcap : P c 18 < 1/32 := h.2.2.2.2.2.2
  have h27 : P c 27 = P c 18 := P_periodic_tail c hc 8
  have hend : R c 9 (P c 18) = P c 18 :=
    (R_add c 18 9 0).symm.trans h27
  apply Subset.antisymm
  · rintro z ⟨x,hx,rfl⟩
    have hx0 : |x| ∈ Icc (0:ℝ) (P c 18) := by
      refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,hx.2⟩⟩
      rw [← hsym]; exact hx.1
    have he : R c 9 x = R c 9 |x| := by
      rcases le_total 0 x with hp | hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn,R_even c 8]
    rw [he]
    have hm := nine_mono_positive_packet c hc
    have hx' : |x| ∈ Icc (0:ℝ) (1/32) := ⟨hx0.1,hx0.2.trans hcap.le⟩
    have h0 : (0:ℝ) ∈ Icc 0 (1/32) := by constructor <;> norm_num
    have hR : P c 18 ∈ Icc (0:ℝ) (1/32) := ⟨hr.le,hcap.le⟩
    have hlo := hm h0 hx' hx0.1
    have hhi := hm hx' hR hx0.2
    rw [hend] at hhi
    exact ⟨hlo,hhi⟩
  · have hconn : IsPreconnected (R c 9 '' K c) :=
      isPreconnected_Icc.image _ (R_continuous c 9).continuousOn
    exact hconn.Icc_subset ⟨0,K_contains_zero c hc,rfl⟩
      ⟨P c 18,⟨by linarith [h.2.2.2.2.1,hr],le_rfl⟩,hend⟩

theorem iterate_image_comp (c : ℝ) (m n : ℕ) (A : Set ℝ) :
    R c (m+n) '' A = R c n '' (R c m '' A) := by
  have he : R c (m+n) = R c n ∘ R c m := funext (R_add c m n)
  rw [he,image_comp]

/-- The two clocks have a precise common forward closure. The
nine-step image of the original packet is not the original
binary shift; it consists of the stage-three image and root. -/
theorem nine_image_U (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    R c 9 '' U c a = R c 3 '' U c a ∪ K c := by
  calc
    R c 9 '' U c a = R c 3 '' (R c 6 '' U c a) := iterate_image_comp c 6 3 _
    _ = R c 3 '' U c a ∪ R c 3 '' (R c 6 '' K c) := by rw [six_image_U c a hc ha,image_union]
    _ = R c 3 '' U c a ∪ K c := by rw [← iterate_image_comp c 6 3,terminal_return c hc]

def S (c a : ℝ) : Set ℝ := ⋃ n : Fin 9, R c n.val '' U c a

theorem S_compact (c a : ℝ) : IsCompact (S c a) :=
  isCompact_iUnion (fun n => (U_compact c a).image (R_continuous c n.val))

theorem U_subset_S (c a : ℝ) : U c a ⊆ S c a := by
  intro x hx
  exact mem_iUnion.mpr ⟨0,x,hx,rfl⟩

theorem S_phase (c a : ℝ) (n : ℕ) (hn : n < 9) :
    R c n '' U c a ⊆ S c a := by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨n,hn⟩,hx⟩

theorem S_forward (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) : MapsTo (f c) (S c a) (S c a) := by
  intro x hx
  obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp hx
  have he : f c (R c n.val y) = R c (n.val+1) y := rfl
  rw [he]
  by_cases hn : n.val+1 < 9
  · exact S_phase c a _ hn ⟨y,hy,rfl⟩
  · have hn9 : n.val+1 = 9 := by omega
    rw [hn9]
    have hm : R c 9 y ∈ R c 9 '' U c a := ⟨y,hy,rfl⟩
    rw [nine_image_U c a hc ha] at hm
    exact hm.elim (S_phase c a 3 (by decide))
      (fun h => U_subset_S c a (K_subset_U c a (K_in_spine c a hc ha.1) h))

theorem S_image_exact (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    f c '' S c a = S c a := by
  apply Subset.antisymm (image_subset_iff.mpr (S_forward c a hc ha))
  intro x hx
  obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp hx
  by_cases hn : n.val = 0
  · have hy' : y ∈ R c 6 '' U c a := by
      rw [six_image_U c a hc ha]; exact Or.inl hy
    obtain ⟨z,hz,he⟩ := hy'
    refine ⟨R c 5 z,S_phase c a 5 (by decide) ⟨z,hz,rfl⟩,?_⟩
    change R c 6 z = R c n.val y
    rw [hn]
    exact he
  · have hn' : n.val-1 < 9 := by omega
    refine ⟨R c (n.val-1) y,S_phase c a _ hn' ⟨y,hy,rfl⟩,?_⟩
    change R c (n.val-1+1) y = R c n.val y
    congr 1
    omega

theorem S_least_forward (c a : ℝ) (A : Set ℝ) (hU : U c a ⊆ A)
    (hA : MapsTo (f c) A A) : S c a ⊆ A := by
  have hiter (n : ℕ) (x : ℝ) (hx : x ∈ U c a) : R c n x ∈ A := by
    induction n with
    | zero => exact hU hx
    | succ n ih => exact hA ih
  intro x hx
  obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact hiter n.val y hy

theorem S_all_iterates (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) (n : ℕ) :
    MapsTo (R c n) (S c a) (S c a) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => S_forward c a hc ha (ih h)

def core (c : ℝ) : Set ℝ := Icc c (f c c)

theorem core_invariant (c : ℝ) (hc : TipParameter c) : MapsTo (f c) (core c) (core c) := by
  have h := parameter_coarse c hc
  have hb : f c c ≤ -c := by
    unfold f
    nlinarith [mul_nonneg (show 0 ≤ -c by linarith [h.2]) (show 0 ≤ c+2 by linarith [h.1])]
  intro x hx
  change c ≤ x^2+c ∧ x^2+c ≤ c^2+c
  have hx' : x ≤ -c := hx.2.trans hb
  exact ⟨by positivity,by nlinarith [mul_nonneg (show 0 ≤ x-c by linarith [hx.1])
    (show 0 ≤ -c-x by linarith [hx'])]⟩

theorem spine_in_core (c a : ℝ) (hc : TipParameter c) (ha : a < 1/10) :
    I a ⊆ core c := by
  have h := parameter_coarse c hc
  have hb : (1:ℝ) < f c c := by
    unfold f
    nlinarith [mul_pos (show 0 < -c-7/4 by linarith [h.2])
      (show 0 < -c+7/4 by linarith [h.2])]
  intro x hx
  exact ⟨by linarith [hx.1,h.2,ha],by linarith [hx.2,hb,ha]⟩

theorem S_in_core (c a : ℝ) (hc : TipParameter c) (ha : a < 1/10) :
    S c a ⊆ core c :=
  S_least_forward c a _ ((U_subset_spine c a).trans (spine_in_core c a hc ha))
    (core_invariant c hc)

theorem core_endpoints_in_S (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    c ∈ S c a ∧ f c c ∈ S c a := by
  have h0 : (0:ℝ) ∈ S c a :=
    U_subset_S c a (K_subset_U c a (K_in_spine c a hc ha.1) (K_contains_zero c hc))
  have h1 : c ∈ S c a := by simpa [f] using S_forward c a hc ha h0
  exact ⟨h1,S_forward c a hc ha h1⟩

theorem core_is_least_real_hull (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a)
    (A : Set ℝ) (hA : IsPreconnected A) (hs : S c a ⊆ A) :
    core c ⊆ A :=
  hA.Icc_subset (hs (core_endpoints_in_S c a hc ha).1)
    (hs (core_endpoints_in_S c a hc ha).2)

theorem core_in_actual_filled (c : ℝ) (hc : TipParameter c) :
    Complex.ofReal '' core c ⊆ quadraticFilled (c : ℂ) := by
  have h := parameter_coarse c hc
  have hb : f c c ≤ -c := by
    unfold f
    nlinarith [mul_nonneg (show 0 ≤ -c by linarith [h.2]) (show 0 ≤ c+2 by linarith [h.1])]
  rintro _ ⟨x,hx,rfl⟩
  apply (quadratic_filled_iff_bounded _ _).2
  refine ⟨-c,fun n => ?_⟩
  have hiter (n : ℕ) : R c n x ∈ core c := by
    induction n with
    | zero => exact hx
    | succ n ih => exact core_invariant c hc ih
  rw [complex_R,Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact ⟨by simpa using (hiter n).1,(hiter n).2.trans hb⟩

/-- The source supplies empty interior of the filled set at its
repelling Misiurewicz parameter. The full planar real hull is
therefore in the actual Julia set, with no filling additions. -/
theorem core_full_Julia (c : ℝ) (hc : TipParameter c)
    (he : interior (quadraticFilled (c : ℂ)) = ∅) :
    IsCompact (Complex.ofReal '' core c) ∧
    IsConnected (Complex.ofReal '' core c) ∧
    IsConnected (Complex.ofReal '' core c)ᶜ ∧
    Complex.ofReal '' core c ⊆ frontier (quadraticFilled (c : ℂ)) := by
  have hcomp := isCompact_Icc.image Complex.continuous_ofReal
    (s := core c)
  have hconn : IsConnected (Complex.ofReal '' core c) :=
    (isConnected_Icc (show c ≤ f c c by unfold f; linarith [sq_nonneg c])).image _
      Complex.continuous_ofReal.continuousOn
  have hf := quadratic_filled_compact_subcarrier_full (c : ℂ) _ hcomp
    (core_in_actual_filled c hc) he
  refine ⟨hcomp,hconn,hf.2,?_⟩
  rw [frontier,(quadratic_filled_compact (c : ℂ)).isClosed.closure_eq,he,Set.sdiff_empty]
  exact core_in_actual_filled c hc

end
end LoopsTipNinePhaseSaturation
