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
  · simpa using scaled_upper (-1) 10 (by decide) (critical_enclosed c hc 6) (by simpa using h3)
  · simpa using scaled_lower (-1) 32 (by decide) (critical_enclosed c hc 9) (by simpa using h4)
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
    | zero => exact h.elim (fun hx => hK hx) (fun hx => hx.1)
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
      linarith [hx.1,hsym]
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
    exact hm.elim (fun h => S_phase c a 3 (by decide) h)
      (fun h => U_subset_S c a (K_subset_U c a (K_in_spine c a hc ha.1) h))

theorem S_image_exact (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    f c '' S c a = S c a := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact S_forward c a hc ha hx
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
  refine ⟨by linarith [sq_nonneg x],?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx')]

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
  have hcomp : IsCompact (Complex.ofReal '' core c) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hconn : IsConnected (Complex.ofReal '' core c) :=
    (isConnected_Icc (show c ≤ f c c by unfold f; linarith [sq_nonneg c])).image _
      Complex.continuous_ofReal.continuousOn
  have hf := quadratic_filled_compact_subcarrier_full (c : ℂ) _ hcomp
    (core_in_actual_filled c hc) he
  refine ⟨hcomp,hconn,hf.2,?_⟩
  rw [frontier,(quadratic_filled_compact (c : ℂ)).isClosed.closure_eq,he,Set.sdiff_empty]
  exact core_in_actual_filled c hc

/-! ## The exact original inventory survives in its original spine -/

def OutsideSpineBox (B : Bounds) : Prop :=
  10*B.hi < -grid ∨ grid < 10*B.lo

private theorem outside_box_real {B : Bounds} {x : ℝ}
    (h : RealEnclosed grid B x) (hb : OutsideSpineBox B) :
    x < -(1:ℝ)/10 ∨ (1:ℝ)/10 < x := by
  rcases hb with hb | hb
  · exact Or.inl (by simpa using scaled_upper (-1) 10 (by decide) h (by simpa using hb))
  · exact Or.inr (by simpa using scaled_lower 1 10 (by decide) h hb)

def spineBox : Bounds := ⟨(-grid)/10,-((-grid)/10)⟩
def spineImageBox (n : ℕ) := pointAfterAt grid n chart spineBox

private theorem spine_box_enclosed (x : ℝ) (hx : x ∈ Icc (-(1:ℝ)/10) (1/10)) :
    RealEnclosed grid spineBox x := by
  have hl := (pointBox_enclosed (-1) 10 (by decide)).1
  have hr := (pointBox_enclosed 1 10 (by decide)).2
  change (spineBox.lo:ℝ) ≤ x*(grid:ℝ) ∧ x*(grid:ℝ) ≤ (spineBox.hi:ℝ)
  refine ⟨?_,?_⟩
  · exact hl.trans (mul_le_mul_of_nonneg_right (by simpa using hx.1) chart_scale_real_pos.le)
  · exact (mul_le_mul_of_nonneg_right (by simpa using hx.2) chart_scale_real_pos.le).trans hr

theorem spine_regular_boxes :
    OutsideSpineBox (spineImageBox 1) ∧ OutsideSpineBox (spineImageBox 2) ∧
    OutsideSpineBox (spineImageBox 4) ∧ OutsideSpineBox (spineImageBox 5) := by
  unfold OutsideSpineBox
  decide +kernel

theorem packet_outside_boxes (n : Fin 8) :
    OutsideSpineBox (packetImageBox (n.val+1)) := by
  unfold OutsideSpineBox
  revert n
  decide +kernel

theorem phase_outside_spine (c a : ℝ) (hc : TipParameter c) (ha : a < 1/10)
    (n : ℕ) (hn : 0 < n) (hn9 : n < 9) :
    Disjoint (R c n '' K c) (I a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hmem
  have h := source_critical_bounds c hc
  have hx' : x ∈ Icc (-(1:ℝ)/32) (1/32) :=
    ⟨h.2.2.2.1.le.trans hx.1,hx.2.trans h.2.2.2.2.2.2.le⟩
  let j : Fin 8 := ⟨n-1,by omega⟩
  have hj : j.val+1=n := by dsimp [j]; omega
  have hb := packet_outside_boxes j
  rw [hj] at hb
  rcases outside_box_real (packet_image_enclosed c hc x hx' n) hb with h1 | h2
  · linarith [hmem.1]
  · linarith [hmem.2]

theorem regular_image_outside_spine (c a : ℝ) (hc : TipParameter c) (ha : a < 1/10)
    (n : ℕ) (hn : n=1 ∨ n=2 ∨ n=4 ∨ n=5) :
    Disjoint (R c n '' I a) (I a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hy
  have hx' : x ∈ Icc (-(1:ℝ)/10) (1/10) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hsc := R_enclosed grid chart_scale_pos chart spineBox c x
    (parameter_enclosed c hc) (spine_box_enclosed x hx') n
  have hb : OutsideSpineBox (spineImageBox n) := by
    rcases hn with rfl | rfl | rfl | rfl
    · exact spine_regular_boxes.1
    · exact spine_regular_boxes.2.1
    · exact spine_regular_boxes.2.2.1
    · exact spine_regular_boxes.2.2.2
  rcases outside_box_real hsc hb with h1 | h2
  · linarith [hy.1]
  · linarith [hy.2]

theorem G_spine_image_lower (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a)
    (x : ℝ) (hx : x ∈ I a) : a ≤ R c 3 x := by
  have h : |x| ∈ Icc (0:ℝ) a := ⟨abs_nonneg _,abs_le.mpr hx⟩
  have he : R c 3 x = R c 3 |x| := by
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,R_even c 2]
  rw [he]
  exact (G_positive_range c a hc ha _ h).1

theorem six_plus_phase (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) (n : ℕ) :
    R c (6+n) '' U c a = R c n '' U c a ∪ R c (6+n) '' K c := by
  calc
    R c (6+n) '' U c a = R c n '' (R c 6 '' U c a) := iterate_image_comp c 6 n _
    _ = R c n '' U c a ∪ R c n '' (R c 6 '' K c) := by rw [six_image_U c a hc ha,image_union]
    _ = R c n '' U c a ∪ R c (6+n) '' K c := by rw [← iterate_image_comp c 6 n]

/-- No forward-phase addition changes the original real-spine
inventory. The one shared G-phase endpoint is already an atom. -/
theorem S_trace_spine (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    S c a ∩ I a = U c a := by
  have H (n : ℕ) (hn : n < 6) (z : ℝ)
      (hz : z ∈ R c n '' U c a) (hi : z ∈ I a) : z ∈ U c a := by
    by_cases h0 : n=0
    · subst n
      obtain ⟨y,hy,he⟩ := hz
      exact he ▸ hy
    by_cases h3 : n=3
    · subst n
      obtain ⟨y,hy,rfl⟩ := hz
      have hl := G_spine_image_lower c a hc ha y (U_subset_spine c a hy)
      have he : R c 3 y = a := le_antisymm hi.2 hl
      rw [he]
      exact (endpoints_in_U c a ha).2
    have hn' : n=1 ∨ n=2 ∨ n=4 ∨ n=5 := by omega
    obtain ⟨y,hy,rfl⟩ := hz
    exact (Set.disjoint_left.mp (regular_image_outside_spine c a hc ha.2.1 n hn')
      ⟨y,U_subset_spine c a hy,rfl⟩ hi).elim
  apply Subset.antisymm
  · rintro z ⟨hz,hi⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    by_cases hn6 : n.val < 6
    · exact H n.val hn6 z hn hi
    have he : n.val = 6+(n.val-6) := by omega
    have hm : z ∈ R c (6+(n.val-6)) '' U c a := he ▸ hn
    rw [six_plus_phase c a hc ha] at hm
    rcases hm with hm | hm
    · exact H (n.val-6) (by omega) z hm hi
    · exact (Set.disjoint_left.mp
        (phase_outside_spine c a hc ha.2.1 _ (by omega) (by omega)) hm hi).elim
  · intro z hz
    exact ⟨U_subset_S c a hz,U_subset_spine c a hz⟩

def innerGapBox := pointAfterAt grid 6 chart (pointBox 1 32)

theorem inner_gap_integer : 10*innerGapBox.hi < -grid := by decide +kernel

theorem inner_gap_return (c : ℝ) (hc : TipParameter c) :
    R c 6 (1/32) < -(1:ℝ)/10 := by
  have h := scaled_upper (-1) 10 (by decide)
    (eval_point_enclosed c hc 1 32 (by decide) 6) (by simpa [innerGapBox] using inner_gap_integer)
  simpa using h

theorem no_new_central_atoms (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    S c a ∩ Icc (-(1:ℝ)/32) (1/32) = K c := by
  have hK := K_in_spine c a hc ha.1
  have hends := source_critical_bounds c hc
  have hsp : Icc (-(1:ℝ)/32) (1/32) ⊆ I a := by
    intro x hx
    exact ⟨by linarith [ha.1,hx.1],by linarith [ha.1,hx.2]⟩
  apply Subset.antisymm
  · rintro x ⟨hx,hsmall⟩
    have hxU : x ∈ U c a := by
      rw [← S_trace_spine c a hc ha]
      exact ⟨hx,hsp hsmall⟩
    rw [U_unfold c a hK] at hxU
    rcases hxU with h | h
    · exact h
    · have hr : R c 6 x ∈ I a := U_subset_spine c a h.2
      have hxabs : |x| ∈ Icc (0:ℝ) a :=
        ⟨abs_nonneg _,by have ht : |x| ≤ (1:ℝ)/32 := abs_le.mpr ⟨by linarith [hsmall.1],hsmall.2⟩; linarith [ha.1]⟩
      have ht : (1/32:ℝ) ∈ Icc 0 a := ⟨by norm_num,by linarith [ha.1]⟩
      have hle : |x| ≤ (1:ℝ)/32 := abs_le.mpr ⟨by linarith [hsmall.1],hsmall.2⟩
      have hm := (G2_positive_strictMono c a hc ha).monotoneOn hxabs ht hle
      have he : R c 6 x = R c 6 |x| := by
        rcases le_total 0 x with hp | hn
        · rw [abs_of_nonneg hp]
        · rw [abs_of_nonpos hn,R_even c 5]
      rw [← he] at hm
      exfalso
      linarith [hr.1,inner_gap_return c hc,ha.2.1]
  · intro x hx
    exact ⟨U_subset_S c a (K_subset_U c a hK hx),
      ⟨hends.2.2.2.1.le.trans hx.1,hx.2.trans hends.2.2.2.2.2.2.le⟩⟩

theorem central_gaps (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) :
    -(1:ℝ)/32 ∉ S c a ∧ (1:ℝ)/32 ∉ S c a := by
  have h := source_critical_bounds c hc
  constructor
  · intro hmem
    have hK : -(1:ℝ)/32 ∈ K c := by
      rw [← no_new_central_atoms c a hc ha]
      exact ⟨hmem,by constructor <;> norm_num⟩
    linarith [hK.1,h.2.2.2.1]
  · intro hmem
    have hK : (1:ℝ)/32 ∈ K c := by
      rw [← no_new_central_atoms c a hc ha]
      exact ⟨hmem,by constructor <;> norm_num⟩
    linarith [hK.2,h.2.2.2.2.2.2]

theorem terminal_exact_component (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a)
    (x : ℝ) (hx : x ∈ K c) :
    connectedComponentIn (S c a) x = K c := by
  have hKS : K c ⊆ S c a :=
    (K_subset_U c a (K_in_spine c a hc ha.1)).trans (U_subset_S c a)
  have hs := source_critical_bounds c hc
  have hx' : -(1:ℝ)/32 < x ∧ x < 1/32 :=
    ⟨hs.2.2.2.1.trans_le hx.1,hx.2.trans_lt hs.2.2.2.2.2.2⟩
  have hcx : x ∈ connectedComponentIn (S c a) x := mem_connectedComponentIn (hKS hx)
  apply Subset.antisymm
  · intro y hy
    have hyS := connectedComponentIn_subset (S c a) x hy
    have hsmall : y ∈ Icc (-(1:ℝ)/32) (1/32) := by
      constructor
      · by_contra hn
        have hm := isPreconnected_connectedComponentIn.Icc_subset hy hcx
          (show -(1:ℝ)/32 ∈ Icc y x from ⟨(lt_of_not_ge hn).le,hx'.1.le⟩)
        exact (central_gaps c a hc ha).1 (connectedComponentIn_subset _ _ hm)
      · by_contra hn
        have hm := isPreconnected_connectedComponentIn.Icc_subset hcx hy
          (show (1:ℝ)/32 ∈ Icc x y from ⟨hx'.2.le,(lt_of_not_ge hn).le⟩)
        exact (central_gaps c a hc ha).2 (connectedComponentIn_subset _ _ hm)
    rw [← no_new_central_atoms c a hc ha]
    exact ⟨hyS,hsmall⟩
  · exact isPreconnected_Icc.subset_connectedComponentIn hx hKS

/-! ## Exact physical phase components, including the noncentral ones -/

def D (c : ℝ) (n : ℕ) : Set ℝ := R c n '' K c

theorem D_compact (c : ℝ) (n : ℕ) : IsCompact (D c n) :=
  isCompact_Icc.image (R_continuous c n)

theorem D_connected (c : ℝ) (n : ℕ) : IsPreconnected (D c n) :=
  isPreconnected_Icc.image _ (R_continuous c n).continuousOn

theorem D_step (c : ℝ) (n : ℕ) : f c '' D c n = D c (n+1) := by
  rw [D,D,iterate_image_comp c n 1]
  rfl

theorem D_return (c : ℝ) (hc : TipParameter c) : D c 9 = K c :=
  terminal_return c hc

theorem D_in_S (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) (n : ℕ) (hn : n ≤ 9) :
    D c n ⊆ S c a := by
  by_cases h : n=9
  · rw [h,D_return c hc]
    exact (K_subset_U c a (K_in_spine c a hc ha.1)).trans (U_subset_S c a)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact S_phase c a n (by omega) ⟨x,K_subset_U c a (K_in_spine c a hc ha.1) hx,rfl⟩

theorem phase_anchor (c : ℝ) (hc : TipParameter c) (n : ℕ) : P c n ∈ D c n :=
  ⟨0,K_contains_zero c hc,rfl⟩

theorem D_avoids_zero (c : ℝ) (hc : TipParameter c) (n : ℕ)
    (hn : 0<n) (hn9 : n<9) : (0:ℝ) ∉ D c n := by
  intro h
  exact Set.disjoint_left.mp (phase_outside_spine c (1/16) hc (by norm_num) n hn hn9)
    h (show (0:ℝ) ∈ I (1/16) by constructor <;> norm_num)

/-- An actual noncritical real phase cannot acquire an extra atom
in its connected predecessor. Connectedness prevents changing
sign, and the quadratic is injective on either half-line. -/
private theorem no_extra_predecessor (c : ℝ) (B A : Set ℝ)
    (hB : IsPreconnected B) (hA : A ⊆ B) (h0 : (0:ℝ) ∉ A)
    (hm : MapsTo (f c) B (f c '' A)) : B ⊆ A := by
  have h0B : (0:ℝ) ∉ B := by
    intro h
    obtain ⟨z,hz,he⟩ := hm h
    have hz0 : z = 0 := by
      change z^2+c = 0^2+c at he
      nlinarith [sq_nonneg z]
    exact h0 (hz0 ▸ hz)
  intro y hy
  obtain ⟨z,hz,he⟩ := hm hy
  have hmul : (y-z)*(y+z)=0 := by
    change z^2+c = y^2+c at he
    nlinarith only [he]
  rcases mul_eq_zero.mp hmul with h | h
  · have he' : y=z := sub_eq_zero.mp h
    rwa [he']
  · have he' : y = -z := by linarith
    have hzB := hA hz
    exfalso
    apply h0B
    rcases le_total 0 z with hp | hn
    · exact hB.Icc_subset hy hzB ⟨by linarith, hp⟩
    · exact hB.Icc_subset hzB hy ⟨hn,by linarith⟩

theorem physical_phase_exact_components (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a = a) (n : ℕ) (hn : n ≤ 9) :
    connectedComponentIn (S c a) (P c n) = D c n := by
  have H (k : ℕ) (hk : k ≤ 8) :
      connectedComponentIn (S c a) (P c (9-k)) = D c (9-k) := by
    induction k with
    | zero =>
      simp only [Nat.sub_zero]
      rw [D_return c hc]
      apply terminal_exact_component c a hc ha
      rw [← D_return c hc]
      exact phase_anchor c hc 9
    | succ k ih =>
      have hj : 0 < 9-(k+1) := by omega
      have hj9 : 9-(k+1) < 9 := by omega
      let n := 9-(k+1)
      have he : n+1 = 9-k := by dsimp [n]; omega
      let B := connectedComponentIn (S c a) (P c n)
      have hD : D c n ⊆ B := (D_connected c n).subset_connectedComponentIn
        (phase_anchor c hc n) (D_in_S c a hc ha n (by dsimp [n]; omega))
      have hmaps : MapsTo (f c) B (D c (n+1)) := by
        have hC : IsPreconnected (f c '' B) :=
          isPreconnected_connectedComponentIn.image _ ((continuous_id.pow 2).add continuous_const).continuousOn
        have hsub : f c '' B ⊆ S c a := by
          rintro _ ⟨x,hx,rfl⟩
          exact S_forward c a hc ha (connectedComponentIn_subset _ _ hx)
        have hanchor : P c (n+1) ∈ f c '' B := ⟨P c n,hD (phase_anchor c hc n),rfl⟩
        have him := hC.subset_connectedComponentIn hanchor hsub
        have heq : connectedComponentIn (S c a) (P c (n+1)) = D c (n+1) := by
          rw [he]; exact ih (by omega)
        rw [heq] at him
        exact fun x hx => him ⟨x,hx,rfl⟩
      have hm' : MapsTo (f c) B (f c '' D c n) := by rw [D_step]; exact hmaps
      exact Subset.antisymm
        (no_extra_predecessor c B (D c n) isPreconnected_connectedComponentIn hD
          (D_avoids_zero c hc n hj hj9) hm') hD
  by_cases hn0 : n=0
  · subst n
    change connectedComponentIn (S c a) 0 = R c 0 '' K c
    have he : R c 0 '' K c = K c := by change id '' K c = K c; rw [image_id]
    rw [he]
    exact terminal_exact_component c a hc ha 0 (K_contains_zero c hc)
  · have hk : 9-n ≤ 8 := by omega
    have he : 9-(9-n)=n := by omega
    have hh := H (9-n) hk
    rw [he] at hh
    exact hh

theorem phase_iterate_cycle (c : ℝ) (hc : TipParameter c) (n : ℕ) :
    D c (9+n) = D c n := by
  rw [D,iterate_image_comp c 9 n,terminal_return c hc]
  rfl

/-! ## The canonical interval quotient of the forward saturation -/

def gapWeight (A : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if A.Nonempty then Metric.infDist x A else 1

theorem gapWeight_continuous (A : Set ℝ) : Continuous (gapWeight A) := by
  classical
  by_cases h : A.Nonempty
  · have he : gapWeight A = (fun x : ℝ => Metric.infDist x A) := by
      funext x
      simp [gapWeight,h]
    rw [he]
    exact Metric.continuous_infDist_pt A
  · have he : gapWeight A = (fun _ : ℝ => (1 : ℝ)) := by
      funext x
      simp [gapWeight,h]
    rw [he]
    exact continuous_const

theorem gapWeight_nonneg (A : Set ℝ) (x : ℝ) : 0 ≤ gapWeight A x := by
  classical
  by_cases h : A.Nonempty <;> simp [gapWeight,h,Metric.infDist_nonneg]

theorem gapWeight_zero_iff (A : Set ℝ) (hA : IsClosed A) (x : ℝ) :
    gapWeight A x = 0 ↔ x ∈ A := by
  classical
  by_cases h : A.Nonempty
  · simpa [gapWeight,h] using (hA.mem_iff_infDist_zero h (x := x)).symm
  · have hn : x ∉ A := fun hx => h ⟨x,hx⟩
    simp [gapWeight,h,hn]

def gapCoord (A : Set ℝ) (l x : ℝ) : ℝ := ∫ t in l..x, gapWeight A t

theorem gapCoord_continuous (A : Set ℝ) (l : ℝ) : Continuous (gapCoord A l) :=
  intervalIntegral.continuous_primitive
    (fun a b => (gapWeight_continuous A).intervalIntegrable a b) l

theorem gapCoord_mono (A : Set ℝ) (l : ℝ) : Monotone (gapCoord A l) := by
  intro x y hxy
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((gapWeight_continuous A).intervalIntegrable (μ := volume) l x)
    ((gapWeight_continuous A).intervalIntegrable (μ := volume) x y)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy
    (gapWeight_nonneg A)
  change gapCoord A l x ≤ gapCoord A l y
  unfold gapCoord
  linarith

theorem gapCoord_eq_iff (A : Set ℝ) (hA : IsClosed A) (l x y : ℝ)
    (hxy : x ≤ y) :
    gapCoord A l x = gapCoord A l y ↔ x=y ∨ Icc x y ⊆ A := by
  have he : gapCoord A l x + (∫ t in x..y, gapWeight A t) = gapCoord A l y :=
    intervalIntegral.integral_add_adjacent_intervals
      ((gapWeight_continuous A).intervalIntegrable l x)
      ((gapWeight_continuous A).intervalIntegrable x y)
  constructor
  · intro h
    by_cases h' : x=y
    · exact Or.inl h'
    · right
      intro t ht
      by_contra hn
      have hp : 0 < gapWeight A t :=
        lt_of_le_of_ne (gapWeight_nonneg A t)
          (Ne.symm (fun hz => hn ((gapWeight_zero_iff A hA t).1 hz)))
      have hi : 0 < ∫ s in x..y, gapWeight A s :=
        intervalIntegral.integral_pos (lt_of_le_of_ne hxy h')
          (gapWeight_continuous A).continuousOn
          (fun u _ => gapWeight_nonneg A u) ⟨t,ht,hp⟩
      linarith
  · rintro (rfl | hsub)
    · rfl
    · have hz : (∫ t in x..y, gapWeight A t) = 0 := by
        calc
          (∫ t in x..y, gapWeight A t) = ∫ _ in x..y, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hxy] at ht
            exact (gapWeight_zero_iff A hA t).2 (hsub ht)
          _ = 0 := intervalIntegral.integral_zero
      linarith

def q (c a x : ℝ) : ℝ := gapCoord (S c a) c x

theorem q_continuous (c a : ℝ) : Continuous (q c a) :=
  gapCoord_continuous _ _

theorem q_mono (c a : ℝ) : Monotone (q c a) :=
  gapCoord_mono _ _

theorem q_equal_iff (c a x y : ℝ) :
    q c a x = q c a y ↔ x=y ∨ uIcc x y ⊆ S c a := by
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]
    exact gapCoord_eq_iff _ (S_compact c a).isClosed _ _ _ h
  · rw [uIcc_of_ge h]
    constructor
    · intro he
      rcases (gapCoord_eq_iff _ (S_compact c a).isClosed _ _ _ h).1 he.symm with rfl | hsub
      · exact Or.inl rfl
      · exact Or.inr hsub
    · intro he
      exact ((gapCoord_eq_iff _ (S_compact c a).isClosed _ _ _ h).2
        (he.elim (fun hh => Or.inl hh.symm) Or.inr)).symm

theorem q_component_fiber (c a : ℝ) (hc : TipParameter c) (ha : a < 1/10)
    (x : ℝ) (hx : x ∈ S c a) :
    core c ∩ q c a ⁻¹' {q c a x} = connectedComponentIn (S c a) x := by
  apply Subset.antisymm
  · rintro y ⟨hy,he⟩
    have he' : q c a x = q c a y := (show q c a y = q c a x from he).symm
    rcases (q_equal_iff c a x y).1 he' with rfl | hsub
    · exact mem_connectedComponentIn hx
    · exact isPreconnected_uIcc.subset_connectedComponentIn
        (left_mem_uIcc) hsub (right_mem_uIcc)
  · intro y hy
    have hyS := connectedComponentIn_subset (S c a) x hy
    refine ⟨S_in_core c a hc ha hyS,?_⟩
    have he : uIcc x y ⊆ connectedComponentIn (S c a) x := by
      rcases le_total x y with h | h
      · rw [uIcc_of_le h]
        exact isPreconnected_connectedComponentIn.Icc_subset (mem_connectedComponentIn hx) hy
      · rw [uIcc_of_ge h]
        exact isPreconnected_connectedComponentIn.Icc_subset hy (mem_connectedComponentIn hx)
    exact ((q_equal_iff c a x y).2
      (Or.inr (he.trans (connectedComponentIn_subset _ _)))).symm

theorem q_nonatom_fiber (c a x : ℝ) (hx : x ∈ core c) (hnot : x ∉ S c a) :
    core c ∩ q c a ⁻¹' {q c a x} = {x} := by
  ext y
  constructor
  · rintro ⟨hy,he⟩
    have he' : q c a x = q c a y := (show q c a y=q c a x from he).symm
    rcases (q_equal_iff c a x y).1 he' with heq | hsub
    · exact heq.symm
    · exact (hnot (hsub left_mem_uIcc)).elim
  · intro h
    have he : y=x := h
    subst y
    exact ⟨hx,rfl⟩

theorem q_respects_dynamics (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) (x y : ℝ)
    (he : q c a x=q c a y) :
    q c a (f c x)=q c a (f c y) := by
  rcases (q_equal_iff c a x y).1 he with rfl | hsub
  · rfl
  · apply (q_equal_iff c a _ _).2
    right
    have hconn : IsPreconnected (f c '' uIcc x y) :=
      isPreconnected_uIcc.image _ ((continuous_id.pow 2).add continuous_const).continuousOn
    have hI : uIcc (f c x) (f c y) ⊆ f c '' uIcc x y := by
      rcases le_total (f c x) (f c y) with h | h
      · rw [uIcc_of_le h]
        exact hconn.Icc_subset ⟨x,left_mem_uIcc,rfl⟩ ⟨y,right_mem_uIcc,rfl⟩
      · rw [uIcc_of_ge h]
        exact hconn.Icc_subset ⟨y,right_mem_uIcc,rfl⟩ ⟨x,left_mem_uIcc,rfl⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hI hz
    exact S_forward c a hc ha (hsub hw)

theorem q_respects_iterates (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a)
    (x y : ℝ) (he : q c a x=q c a y) (n : ℕ) :
    q c a (R c n x)=q c a (R c n y) := by
  induction n with
  | zero => exact he
  | succ n ih => exact q_respects_dynamics c a hc ha _ _ ih

theorem q_terminal_phase_fiber (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) (n : ℕ) (hn : n≤9) :
    core c ∩ q c a ⁻¹' {q c a (P c n)} = D c n := by
  have hmem := D_in_S c a hc ha n hn (phase_anchor c hc n)
  rw [q_component_fiber c a hc ha.2.1 _ hmem]
  exact physical_phase_exact_components c a hc ha n hn

theorem q_phase_distinct (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    Injective (fun n : Fin 9 => q c a (P c n.val)) := by
  intro i j he
  by_contra hn
  have H (m n : ℕ) (hmn : m<n) (hn9 : n<9)
      (he : q c a (P c m)=q c a (P c n)) : False := by
    have h := q_respects_iterates c a hc ha _ _ he (9-m)
    have hm : m+(9-m)=9 := by omega
    have hn' : n+(9-m)=9+(n-m) := by omega
    have h1 : R c (9-m) (P c m)=P c 9 := (R_add c m (9-m) 0).symm.trans (by rw [hm]; rfl)
    have h2 : R c (9-m) (P c n)=P c (9+(n-m)) :=
      (R_add c n (9-m) 0).symm.trans (by rw [hn']; rfl)
    rw [h1,h2] at h
    have hp := phase_anchor c hc (9+(n-m))
    rw [phase_iterate_cycle c hc] at hp
    have hpS := D_in_S c a hc ha _ (by omega) hp
    have hmem : P c (9+(n-m)) ∈ core c ∩ q c a ⁻¹' {q c a (P c 9)} :=
      ⟨S_in_core c a hc ha.2.1 hpS,h.symm⟩
    rw [q_terminal_phase_fiber c a hc ha 9 (by decide),D_return c hc] at hmem
    exact Set.disjoint_left.mp (phase_outside_spine c a hc ha.2.1 (n-m) (by omega) (by omega))
      hp (K_in_spine c a hc ha.1 hmem)
  have hne : i.val ≠ j.val := fun h => hn (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact H i.val j.val h j.isLt he
  · exact H j.val i.val h i.isLt he.symm

def T (c a : ℝ) : Set ℝ := Icc (q c a c) (q c a (f c c))

def pi (c a : ℝ) (x : core c) : T c a :=
  ⟨q c a x.val,⟨q_mono c a x.property.1,q_mono c a x.property.2⟩⟩

theorem pi_continuous (c a : ℝ) : Continuous (pi c a) :=
  ((q_continuous c a).comp continuous_subtype_val).subtype_mk _

theorem pi_surjective (c a : ℝ) : Surjective (pi c a) := by
  have hle : c ≤ f c c := by unfold f; linarith [sq_nonneg c]
  have hc : IsPreconnected (q c a '' core c) :=
    isPreconnected_Icc.image _ (q_continuous c a).continuousOn
  have hcov : T c a ⊆ q c a '' core c :=
    hc.Icc_subset ⟨c,⟨le_rfl,hle⟩,rfl⟩ ⟨f c c,⟨hle,le_rfl⟩,rfl⟩
  intro t
  obtain ⟨x,hx,he⟩ := hcov t.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem T_nondegenerate (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    q c a c < q c a (f c c) := by
  have hle : c < f c c := by
    have h := parameter_coarse c hc
    unfold f
    nlinarith [sq_pos_of_ne_zero (show c ≠ 0 by linarith [h.2])]
  refine lt_of_le_of_ne (q_mono c a hle.le) ?_
  intro he
  rcases (q_equal_iff c a c (f c c)).1 he with hh | hh
  · exact hle.ne hh
  · have hmem : (1/32:ℝ) ∈ core c :=
      spine_in_core c a hc ha.2.1 ⟨by linarith [ha.1],by linarith [ha.1]⟩
    rw [uIcc_of_le hle.le] at hh
    exact (central_gaps c a hc ha).2 (hh hmem)

theorem pi_connected_fibers (c a : ℝ) (hc : TipParameter c) (ha : a < 1/10)
    (t : T c a) : IsPreconnected (pi c a ⁻¹' {t}) := by
  obtain ⟨x,rfl⟩ := pi_surjective c a t
  let C := core c ∩ q c a ⁻¹' {q c a x.val}
  have hC : IsPreconnected C := by
    by_cases hx : x.val ∈ S c a
    · change IsPreconnected (core c ∩ q c a ⁻¹' {q c a x.val})
      rw [q_component_fiber c a hc ha _ hx]
      exact isPreconnected_connectedComponentIn
    · change IsPreconnected (core c ∩ q c a ⁻¹' {q c a x.val})
      rw [q_nonatom_fiber c a _ x.property hx]
      exact isPreconnected_singleton
  have he : pi c a ⁻¹' {pi c a x} = (Subtype.val : core c → ℝ) ⁻¹' C := by
    ext y
    constructor
    · intro hy
      exact ⟨y.property,congrArg Subtype.val (show pi c a y=pi c a x from hy)⟩
    · intro hy
      exact Subtype.ext (show q c a y.val=q c a x.val from hy.2)
  rw [he]
  exact IsInducing.subtypeVal.isPreconnected_image.mp
    (by
      have him : (Subtype.val : core c → ℝ) '' ((Subtype.val : core c → ℝ) ⁻¹' C) = C := by
        apply Subset.antisymm (image_preimage_subset _ _)
        intro z hz
        exact ⟨⟨z,hz.1⟩,hz,rfl⟩
      rwa [him])

theorem pi_usc (c a : ℝ) (t : T c a) (O : Set (core c))
    (hO : IsOpen O) (hsub : pi c a ⁻¹' {t} ⊆ O) :
    ∃ V : Set (T c a), IsOpen V ∧ t ∈ V ∧ pi c a ⁻¹' V ⊆ O := by
  letI : CompactSpace (core c) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨(pi c a '' Oᶜ)ᶜ,
    ((pi_continuous c a).isClosedMap _ hO.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxt⟩
    exact hx (hsub hxt)
  · intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

def F (c : ℝ) (hc : TipParameter c) (x : core c) : core c :=
  ⟨f c x.val,core_invariant c hc x.property⟩

theorem F_continuous (c : ℝ) (hc : TipParameter c) : Continuous (F c hc) :=
  (((continuous_subtype_val : Continuous (Subtype.val : core c → ℝ)).pow 2).add
    continuous_const).subtype_mk _

/-- A fixed continuous quotient map on the actual enlarged carrier,
with a unique continuous factor of the actual polynomial. The
factor for nine physical steps is its ninth iterate. -/
def tau (c a : ℝ) (hc : TipParameter c) (t : T c a) : T c a :=
  pi c a (F c hc (Classical.choose (pi_surjective c a t)))

theorem tau_commutes (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) (x : core c) :
    tau c a hc (pi c a x) = pi c a (F c hc x) := by
  unfold tau
  apply Subtype.ext
  apply q_respects_dynamics c a hc ha
  exact congrArg Subtype.val (Classical.choose_spec (pi_surjective c a (pi c a x)))

theorem tau_continuous (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) : Continuous (tau c a hc) := by
  letI : CompactSpace (core c) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : tau c a hc ∘ pi c a = pi c a ∘ F c hc :=
    funext (tau_commutes c a hc ha)
  have hcomp : Continuous (tau c a hc ∘ pi c a) := by
    rw [he]
    exact (pi_continuous c a).comp (F_continuous c hc)
  apply continuous_iff_isClosed.mpr
  intro A hA
  have he' : tau c a hc ⁻¹' A = pi c a '' ((tau c a hc ∘ pi c a) ⁻¹' A) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := pi_surjective c a y
      refine ⟨x,?_,hx⟩
      change tau c a hc (pi c a x) ∈ A
      rwa [hx]
    · rintro ⟨x,hx,rfl⟩
      exact hx
  rw [he']
  exact (pi_continuous c a).isClosedMap _ (hA.preimage hcomp)

theorem physical_iterate_semiconjugacy (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) (x : core c) (n : ℕ) :
    ((tau c a hc)^[n] (pi c a x)).val = q c a (R c n x.val) := by
  have hiter (n : ℕ) : R c n x.val ∈ core c := by
    induction n with
    | zero => exact x.property
    | succ n ih => exact core_invariant c hc ih
  have H (n : ℕ) : (tau c a hc)^[n] (pi c a x) = pi c a ⟨R c n x.val,hiter n⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,tau_commutes c a hc ha]
      rfl
  exact congrArg Subtype.val (H n)

/-- Gate landings in the *original six intrinsic source records*.
The two terminal upper-side and two terminal lower-side records
are kept rather than selecting a collision-free sublist. -/
inductive Gate
  | left | loUpper | hiUpper | right | hiLower | loLower
  deriving DecidableEq, Fintype

def landing (c a : ℝ) : Gate → ℝ
  | .left => -a
  | .right => a
  | .loUpper | .loLower => P c 9
  | .hiUpper | .hiLower => P c 18

def side : Gate → Bool
  | .loUpper | .hiUpper | .left => true
  | _ => false

def gateSignature (c a : ℝ) (g : Gate) : ℝ × Bool :=
  (q c a (landing c a g),side g)

/-- Enlarging the real hull and changing the return time does not
separate the two original upper-side flags of one collapsed atom.
The exact same issue holds on the lower side. No conclusion about
an enlarged complex carrier is asserted. -/
theorem original_gate_collision (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    gateSignature c a .loUpper = gateSignature c a .hiUpper ∧
      gateSignature c a .loLower = gateSignature c a .hiLower := by
  have h := source_critical_bounds c hc
  have hle : P c 9 ≤ P c 18 := by linarith [h.2.2.2.2.1,h.2.2.2.2.2.1]
  have he : q c a (P c 9)=q c a (P c 18) :=
    (gapCoord_eq_iff _ (S_compact c a).isClosed _ _ _ hle).2
      (Or.inr ((K_subset_U c a (K_in_spine c a hc ha.1)).trans (U_subset_S c a)))
  exact ⟨Prod.ext he rfl,Prod.ext he rfl⟩

theorem original_gate_list_not_injective (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    ¬ Injective (gateSignature c a) := by
  intro hi
  have he := hi (original_gate_collision c a hc ha).1
  cases he


/-! ## A finite marked path with actual cellular dynamics -/

/-- These are the actual forward orbit of the critical point and the
two source dividing endpoints. The critical orbit closes after its
strict preperiod and the two dividing endpoint orbits coincide after
one step. No vertex representing a conjectured translation cell is
invented here. -/
def physicalMarks (c a : ℝ) : Set ℝ :=
  range (fun n : Fin 19 => P c n.val) ∪
    (range (fun n : Fin 3 => R c n.val a) ∪ {-a})

theorem physicalMarks_finite (c a : ℝ) : (physicalMarks c a).Finite :=
  (finite_range _).union ((finite_range _).union (finite_singleton _))

theorem physicalMarks_forward (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    MapsTo (f c) (physicalMarks c a) (physicalMarks c a) := by
  intro x hx
  rcases hx with ⟨n,rfl⟩ | (⟨n,rfl⟩ | hx)
  · left
    by_cases h : n.val+1<19
    · exact ⟨⟨n.val+1,h⟩,rfl⟩
    · have hn : n.val=18 := by omega
      refine ⟨10,?_⟩
      change P c 10=P c (n.val+1)
      rw [hn]
      exact (P_periodic_tail c hc 0).symm
  · right
    left
    by_cases h : n.val+1<3
    · exact ⟨⟨n.val+1,h⟩,rfl⟩
    · have hn : n.val=2 := by omega
      refine ⟨0,?_⟩
      change a=R c (n.val+1) a
      rw [hn,ha.2.2]
  · have he : x = -a := hx
    rw [he]
    exact Or.inr (Or.inl ⟨1,by change f c a = f c (-a); simp [f]⟩)

theorem physicalMarks_in_S (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    physicalMarks c a ⊆ S c a := by
  have h0 : (0:ℝ) ∈ S c a := U_subset_S c a
    (K_subset_U c a (K_in_spine c a hc ha.1) (K_contains_zero c hc))
  have hl := U_subset_S c a (endpoints_in_U c a ha).1
  have hr := U_subset_S c a (endpoints_in_U c a ha).2
  intro x hx
  rcases hx with ⟨n,rfl⟩ | (⟨n,rfl⟩ | hx)
  · exact S_all_iterates c a hc ha n.val h0
  · exact S_all_iterates c a hc ha n.val hr
  · have he : x = -a := hx
    rwa [he]

private theorem range_ncard_le {X Y : Type*} [Finite X] (g : X → Y) :
    (range g).ncard ≤ Nat.card X := by
  rw [← image_univ,← Set.ncard_univ X]
  exact Set.ncard_image_le (Set.toFinite (univ : Set X))

theorem physicalMarks_bound (c a : ℝ) : (physicalMarks c a).ncard ≤ 23 := by
  have h1 : (range (fun n : Fin 19 => P c n.val)).ncard ≤ 19 := by
    simpa [Nat.card_eq_fintype_card] using range_ncard_le (fun n : Fin 19 => P c n.val)
  have h2 : (range (fun n : Fin 3 => R c n.val a)).ncard ≤ 3 := by
    simpa [Nat.card_eq_fintype_card] using range_ncard_le (fun n : Fin 3 => R c n.val a)
  have h3 := Set.ncard_union_le (range (fun n : Fin 3 => R c n.val a)) ({-a} : Set ℝ)
  have h4 := Set.ncard_union_le (range (fun n : Fin 19 => P c n.val))
    (range (fun n : Fin 3 => R c n.val a) ∪ {-a})
  rw [Set.ncard_singleton] at h3
  unfold physicalMarks
  omega

def vertices (c a : ℝ) : Set ℝ := q c a '' physicalMarks c a

theorem vertices_finite (c a : ℝ) : (vertices c a).Finite :=
  (physicalMarks_finite c a).image _

theorem vertices_bound (c a : ℝ) : (vertices c a).ncard ≤ 23 :=
  (Set.ncard_image_le (physicalMarks_finite c a)).trans (physicalMarks_bound c a)

theorem vertices_in_T (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) : vertices c a ⊆ T c a := by
  rintro _ ⟨x,hx,rfl⟩
  exact (pi c a ⟨x,S_in_core c a hc ha.2.1 (physicalMarks_in_S c a hc ha hx)⟩).property

theorem endpoint_vertices (c a : ℝ) :
    q c a c ∈ vertices c a ∧ q c a (f c c) ∈ vertices c a := by
  constructor
  · exact ⟨c,Or.inl ⟨1,by simp [P,R,f]⟩,rfl⟩
  · exact ⟨f c c,Or.inl ⟨2,by simp [P,R,f]⟩,rfl⟩

theorem nine_phase_vertices (c a : ℝ) (n : Fin 9) :
    q c a (P c n.val) ∈ vertices c a :=
  ⟨P c n.val,Or.inl ⟨⟨n.val,by omega⟩,rfl⟩,rfl⟩

theorem tau_preserves_vertices (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) (t : T c a)
    (ht : t.val ∈ vertices c a) :
    (tau c a hc t).val ∈ vertices c a := by
  obtain ⟨x,hx,he⟩ := ht
  let z : core c := ⟨x,S_in_core c a hc ha.2.1 (physicalMarks_in_S c a hc ha hx)⟩
  have hpi : pi c a z = t := Subtype.ext he
  rw [← hpi,tau_commutes c a hc ha]
  exact ⟨f c x,physicalMarks_forward c a hc ha hx,rfl⟩

theorem all_iterates_preserve_vertices (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a)
    (t : T c a) (ht : t.val ∈ vertices c a) (n : ℕ) :
    ((tau c a hc)^[n] t).val ∈ vertices c a := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact tau_preserves_vertices c a hc ha _ ih

/-- The geometric edges are the consecutive closed subintervals
between the actual finite marked vertices. -/
def pathEdges (V : Set ℝ) : Set (ℝ × ℝ) :=
  {e | e.1 ∈ V ∧ e.2 ∈ V ∧ e.1<e.2 ∧ Disjoint V (Ioo e.1 e.2)}

theorem pathEdges_finite (V : Set ℝ) (hV : V.Finite) : (pathEdges V).Finite :=
  (hV.prod hV).subset (fun _ h => ⟨h.1,h.2.1⟩)

theorem finite_path_cover (V : Set ℝ) (hV : V.Finite) (l r : ℝ)
    (hl : l ∈ V) (hr : r ∈ V) (x : ℝ) (hx : x ∈ Icc l r) :
    x ∈ V ∨ ∃ e ∈ pathEdges V, x ∈ Ioo e.1 e.2 := by
  by_cases hm : x∈V
  · exact Or.inl hm
  right
  obtain ⟨u,hu⟩ := ((hV.subset (inter_subset_left : V ∩ Iic x ⊆ V)).isCompact).exists_isGreatest
    ⟨l,hl,hx.1⟩
  obtain ⟨v,hv⟩ := ((hV.subset (inter_subset_left : V ∩ Ici x ⊆ V)).isCompact).exists_isLeast
    ⟨r,hr,hx.2⟩
  have hu' : u < x := lt_of_le_of_ne hu.1.2 (fun he => hm (he ▸ hu.1.1))
  have hv' : x < v := lt_of_le_of_ne hv.1.2 (fun he => hm (he.symm ▸ hv.1.1))
  refine ⟨(u,v),⟨hu.1.1,hv.1.1,hu'.trans hv',?_⟩,⟨hu',hv'⟩⟩
  apply Set.disjoint_left.mpr
  intro y hyV hy
  rcases le_total y x with h | h
  · exact (not_le_of_gt hy.1) (hu.2 ⟨hyV,h⟩)
  · exact (not_le_of_gt hy.2) (hv.2 ⟨hyV,h⟩)

theorem path_edge_interiors_disjoint (V : Set ℝ) (e d : ℝ × ℝ)
    (he : e∈pathEdges V) (hd : d∈pathEdges V) (hne : e≠d) :
    Disjoint (Ioo e.1 e.2) (Ioo d.1 d.2) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hleft : e.1=d.1 := by
    rcases lt_trichotomy e.1 d.1 with h | h | h
    · exact (Set.disjoint_left.mp he.2.2.2 hd.1 ⟨h,hy.1.trans hx.2⟩).elim
    · exact h
    · exact (Set.disjoint_left.mp hd.2.2.2 he.1 ⟨h,hx.1.trans hy.2⟩).elim
  have hright : e.2=d.2 := by
    rcases lt_trichotomy e.2 d.2 with h | h | h
    · exact (Set.disjoint_left.mp hd.2.2.2 he.2.1 ⟨hy.1.trans hx.2,h⟩).elim
    · exact h
    · exact (Set.disjoint_left.mp he.2.2.2 hd.2.1 ⟨hx.1.trans hy.2,h⟩).elim
  exact hne (Prod.ext hleft hright)

theorem physical_path_cover (c a : ℝ) (x : T c a) :
    x.val ∈ vertices c a ∨
      ∃ e ∈ pathEdges (vertices c a), x.val ∈ Ioo e.1 e.2 :=
  finite_path_cover _ (vertices_finite c a) _ _
    (endpoint_vertices c a).1 (endpoint_vertices c a).2 _ x.property

theorem physical_path_minimal (c a : ℝ) (A : Set ℝ) (hA : IsPreconnected A)
    (hm : vertices c a ⊆ A) : T c a ⊆ A :=
  hA.Icc_subset (hm (endpoint_vertices c a).1) (hm (endpoint_vertices c a).2)

/-- The enlargement does not merge two distinct original spine atoms:
equality of the fixed observations on I is still exactly containment
of the intervening interval in the original compactum. -/
theorem original_spine_exact_trace (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a)
    (x y : ℝ) (hx : x∈I a) (hy : y∈I a) :
    q c a x=q c a y ↔ x=y ∨ uIcc x y ⊆ U c a := by
  rw [q_equal_iff]
  have hI : uIcc x y ⊆ I a := by
    rcases le_total x y with h | h
    · rw [uIcc_of_le h]
      exact Icc_subset_Icc hx.1 hy.2
    · rw [uIcc_of_ge h]
      exact Icc_subset_Icc hy.1 hx.2
  constructor
  · rintro (h | hsub)
    · exact Or.inl h
    · right
      rw [← S_trace_spine c a hc ha]
      exact fun z hz => ⟨hsub hz,hI hz⟩
  · rintro (h | hsub)
    · exact Or.inl h
    · exact Or.inr (hsub.trans (U_subset_S c a))

/-- A nonvacuous positive physical theorem on a fixed algebraic
polynomial. This certifies the nine-phase path and its full
polynomial dynamics, not membership in the still unspecified
native virtual-Molecule proof-use catalogue. -/
theorem actual_tip_nine_phase_path :
    let c := tip
    let a := aTip
    f c '' S c a = S c a ∧
    S c a ∩ I a = U c a ∧
    (∀ n : Fin 9, core c ∩ q c a ⁻¹' {q c a (P c n.val)} = D c n.val) ∧
    Injective (fun n : Fin 9 => q c a (P c n.val)) ∧
    Continuous (pi c a) ∧ Surjective (pi c a) ∧
    (∀ t, IsPreconnected (pi c a ⁻¹' {t})) ∧
    (vertices c a).Finite ∧ (vertices c a).ncard ≤ 23 ∧
    Continuous (tau c a tip_parameter) ∧
    (∀ x : core c, ∀ n : ℕ,
      ((tau c a tip_parameter)^[n] (pi c a x)).val = q c a (R c n x.val)) ∧
    (∀ t : T c a, t.val ∈ vertices c a →
      ((tau c a tip_parameter)^[9] t).val ∈ vertices c a) := by
  dsimp only
  exact ⟨S_image_exact tip aTip tip_parameter aTip_spec,
    S_trace_spine tip aTip tip_parameter aTip_spec,
    fun n => q_terminal_phase_fiber tip aTip tip_parameter aTip_spec n.val (by omega),
    q_phase_distinct tip aTip tip_parameter aTip_spec,
    pi_continuous _ _,pi_surjective _ _,
    pi_connected_fibers tip aTip tip_parameter aTip_spec.2.1,
    vertices_finite _ _,vertices_bound _ _,
    tau_continuous tip aTip tip_parameter aTip_spec,
    physical_iterate_semiconjugacy tip aTip tip_parameter aTip_spec,
    fun t ht => all_iterates_preserve_vertices tip aTip tip_parameter aTip_spec t ht 9⟩

end
end LoopsTipNinePhaseSaturation
