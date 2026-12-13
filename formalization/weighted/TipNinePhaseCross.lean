import TipNinePhaseSaturation

/-!
# The actual central ninth-preimage cross at the 3/9 tip

Construct the two real and two imaginary arms by the polynomial, using
the existing certified parameter and dividing fixed point. No model
tree, inverse chart, or native virtual-block record is an input.

The selected central component is the whole cross. Its four local
sectors separate the four original terminal endpoint access records.
These are physical intrinsic accesses, not an identification of the
complete native Wave catalogue or of its usable translation cells.
-/

namespace LoopsTipNinePhaseCross

open Set Function Topology
open LoopsTipNinePhaseSaturation LoopsDepthThreeReal
open LoopsFormal.Period27 QuadraticEscape LoopsStationaryFiberDynamics
open LoopsQuadraticEscapeFullness

noncomputable section

def axis (t : ℝ) : ℂ := (t : ℂ) * Complex.I

@[simp] theorem axis_re (t : ℝ) : (axis t).re = 0 := by
  simp [axis,Complex.mul_re]

@[simp] theorem axis_im (t : ℝ) : (axis t).im = t := by
  simp [axis,Complex.mul_im]

theorem axis_continuous : Continuous axis :=
  Complex.continuous_ofReal.mul continuous_const

def planar (A : Set ℝ) : Set ℂ := Complex.ofReal '' A

def step (c : ℝ) (z : ℂ) : ℂ := z^2+(c:ℂ)

theorem step_continuous (c : ℝ) : Continuous (step c) :=
  (continuous_id.pow 2).add continuous_const

theorem step_real (c x : ℝ) : step c (x:ℂ) = (f c x : ℂ) := by
  simp [step,f,Complex.ofReal_add,Complex.ofReal_pow]

theorem step_axis (c t : ℝ) : step c (axis t) = ((c-t^2 : ℝ):ℂ) := by
  unfold step axis
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring

def near (c : ℝ) : Set ℝ := Icc (c-1/1024) (c+1/400)

def nearBox : Bounds :=
  ⟨chart.lo-grid/1024, chart.hi+(pointBox 1 400).hi⟩

private theorem near_enclosed (c u : ℝ) (hc : TipParameter c)
    (hu : u∈near c) : RealEnclosed grid nearBox u := by
  have hs := parameter_enclosed c hc
  have hg := chart_scale_real_pos
  have hl : ((grid/1024:Int):ℝ) = (grid:ℝ)/1024 := by norm_num [grid]
  have hr := (pointBox_enclosed 1 400 (by decide)).2
  change ((chart.lo-grid/1024:Int):ℝ) ≤ u*(grid:ℝ) ∧
    u*(grid:ℝ) ≤ ((chart.hi+(pointBox 1 400).hi:Int):ℝ)
  push_cast
  rw [hl]
  have hl' := mul_le_mul_of_nonneg_right hu.1 hg.le
  have hr' := mul_le_mul_of_nonneg_right hu.2 hg.le
  constructor <;> linarith only [hs.1,hs.2,hl',hr',hr]

def nearImageBox (n : ℕ) : Bounds := pointAfterAt grid n chart nearBox

theorem near_sign_integer :
    (nearImageBox 0).hi < 0 ∧ 0 < (nearImageBox 1).lo ∧
    0 < (nearImageBox 2).lo ∧ (nearImageBox 3).hi < 0 ∧
    0 < (nearImageBox 4).lo ∧ (nearImageBox 5).hi < 0 ∧
    (nearImageBox 6).hi < 0 ∧ 0 < (nearImageBox 7).lo := by
  decide +kernel

private theorem real_pos {B : Bounds} {x : ℝ} (hx : RealEnclosed grid B x)
    (h : 0 < B.lo) : 0 < x := by
  have hh : (0:ℝ) < (B.lo:ℝ) := by exact_mod_cast h
  exact pos_of_mul_pos_left (hh.trans_le hx.1) chart_scale_real_pos.le

private theorem real_neg {B : Bounds} {x : ℝ} (hx : RealEnclosed grid B x)
    (h : B.hi < 0) : x < 0 := by
  have hh : (B.hi:ℝ) < (0:ℝ) := by exact_mod_cast h
  exact neg_of_mul_neg_left (hx.2.trans_lt hh) chart_scale_real_pos.le

private theorem lower_bound {B : Bounds} {x : ℝ} (m k : Int) (hk : 0 < k)
    (hx : RealEnclosed grid B x) (h : m*grid < k*B.lo) : (m:ℝ)/(k:ℝ) < x := by
  have h' : (m:ℝ)*(grid:ℝ) < (k:ℝ)*(B.lo:ℝ) := by exact_mod_cast h
  have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  apply (div_lt_iff₀ hk').2
  apply (mul_lt_mul_iff_right₀ chart_scale_real_pos).1
  have hh := mul_le_mul_of_nonneg_left hx.1 hk'.le
  nlinarith only [h',hh]

private theorem upper_bound {B : Bounds} {x : ℝ} (m k : Int) (hk : 0 < k)
    (hx : RealEnclosed grid B x) (h : k*B.hi < m*grid) : x < (m:ℝ)/(k:ℝ) := by
  have h' : (k:ℝ)*(B.hi:ℝ) < (m:ℝ)*(grid:ℝ) := by exact_mod_cast h
  have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  apply (lt_div_iff₀ hk').2
  apply (mul_lt_mul_iff_right₀ chart_scale_real_pos).1
  have hh := mul_le_mul_of_nonneg_left hx.2 hk'.le
  nlinarith only [h',hh]

theorem near_iterate_signs (c u : ℝ) (hc : TipParameter c) (hu : u∈near c) :
    u < 0 ∧ 0 < R c 1 u ∧ 0 < R c 2 u ∧ R c 3 u < 0 ∧
    0 < R c 4 u ∧ R c 5 u < 0 ∧ R c 6 u < 0 ∧ 0 < R c 7 u := by
  have H (n : ℕ) : RealEnclosed grid (nearImageBox n) (R c n u) :=
    R_enclosed grid chart_scale_pos chart nearBox c u (parameter_enclosed c hc)
      (near_enclosed c u hc hu) n
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := near_sign_integer
  exact ⟨real_neg (H 0) h0,real_pos (H 1) h1,real_pos (H 2) h2,
    real_neg (H 3) h3,real_pos (H 4) h4,real_neg (H 5) h5,
    real_neg (H 6) h6,real_pos (H 7) h7⟩

private theorem quad_pos (c x y : ℝ) (hx : 0≤x) (h : x < y) : f c x < f c y := by
  unfold f
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < y+x by linarith)]

private theorem quad_neg (c x y : ℝ) (hy : y≤0) (h : x < y) : f c y < f c x := by
  unfold f
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 <  -x-y by linarith)]

/-- Eight regular stages following the critical step are strictly
increasing on the entire relevant real target interval. -/
theorem eight_strictMono (c : ℝ) (hc : TipParameter c) :
    StrictMonoOn (R c 8) (near c) := by
  intro x hx y hy hxy
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ := near_iterate_signs c x hc hx
  obtain ⟨y0,y1,y2,y3,y4,y5,y6,y7⟩ := near_iterate_signs c y hc hy
  have h1 : R c 1 y < R c 1 x := quad_neg c x y y0.le hxy
  have h2 : R c 2 y < R c 2 x := quad_pos c _ _ y1.le h1
  have h3 : R c 3 y < R c 3 x := quad_pos c _ _ y2.le h2
  have h4 : R c 4 x < R c 4 y := quad_neg c _ _ x3.le h3
  have h5 : R c 5 x < R c 5 y := quad_pos c _ _ x4.le h4
  have h6 : R c 6 y < R c 6 x := quad_neg c _ _ y5.le h5
  have h7 : R c 7 x < R c 7 y := quad_neg c _ _ x6.le h6
  exact quad_pos c _ _ x7.le h7

def imagReturn (c t : ℝ) : ℝ := R c 8 (c-t^2)

theorem imagReturn_continuous (c : ℝ) : Continuous (imagReturn c) :=
  (R_continuous c 8).comp (continuous_const.sub (continuous_id.pow 2))

theorem imagReturn_even (c t : ℝ) : imagReturn c (-t)=imagReturn c t := by
  simp [imagReturn]

theorem imagReturn_zero (c : ℝ) : imagReturn c 0=P c 9 := by
  change R c 8 (c-0^2)=R c 9 0
  rw [R_shift c 8 0]
  simp [f]

theorem real_first_near (c x : ℝ) (hx : x∈Icc (0:ℝ) (1/20)) :
    f c x∈near c := by
  change c-1/1024≤x^2+c ∧ x^2+c≤c+1/400
  have hs := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  constructor <;> nlinarith [sq_nonneg x]

theorem imag_first_near (c x : ℝ) (hx : x∈Icc (0:ℝ) (1/32)) :
    c-x^2∈near c := by
  change c-1/1024≤c-x^2 ∧ c-x^2≤c+1/400
  have hs := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  constructor <;> nlinarith [sq_nonneg x]

theorem real_nine_strictMono (c : ℝ) (hc : TipParameter c) :
    StrictMonoOn (R c 9) (Icc (0:ℝ) (1/20)) := by
  intro x hx y hy hxy
  rw [R_shift c 8 x,R_shift c 8 y]
  exact eight_strictMono c hc (real_first_near c x hx) (real_first_near c y hy)
    (quad_pos c x y hx.1 hxy)

theorem imag_nine_strictAnti (c : ℝ) (hc : TipParameter c) :
    StrictAntiOn (imagReturn c) (Icc (0:ℝ) (1/32)) := by
  intro x hx y hy hxy
  apply eight_strictMono c hc (imag_first_near c y hy) (imag_first_near c x hx)
  have h := mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith [hx.1])
  nlinarith

/-- The exact same dyadic engine encloses the imaginary branch after
the first step. A separate complex numerical solver is unnecessary. -/
def imagStartBox (k : Int) : Bounds :=
  ⟨chart.lo-(pointBox 1 (k*k)).hi,chart.hi-(pointBox 1 (k*k)).lo⟩

def imagEndpointBox (k : Int) : Bounds := pointAfterAt grid 8 chart (imagStartBox k)

private theorem imag_endpoint_enclosed (c : ℝ) (hc : TipParameter c)
    (k : Int) (hk : 0 < k) :
    RealEnclosed grid (imagEndpointBox k) (imagReturn c (1/(k:ℝ))) := by
  have hs := parameter_enclosed c hc
  have ht : RealEnclosed grid (pointBox 1 (k*k)) ((1:ℝ)/((k*k:Int):ℝ)) := by
    simpa only [Int.cast_one] using pointBox_enclosed 1 (k*k) (Int.mul_pos hk hk)
  have he : (1:ℝ)/((k*k:Int):ℝ) = (1/(k:ℝ))^2 := by
    push_cast
    ring
  rw [he] at ht
  unfold imagEndpointBox imagReturn
  apply R_enclosed grid chart_scale_pos chart (imagStartBox k) c _
    hs
  change ((chart.lo-(pointBox 1 (k*k)).hi:Int):ℝ) ≤
      (c-(1/(k:ℝ))^2)*(grid:ℝ) ∧
    (c-(1/(k:ℝ))^2)*(grid:ℝ) ≤ ((chart.hi-(pointBox 1 (k*k)).lo:Int):ℝ)
  push_cast
  constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]

def realEndpointBox (k : Int) := pointAfterAt grid 9 chart (pointBox 1 k)

private theorem real_endpoint_enclosed (c : ℝ) (hc : TipParameter c)
    (k : Int) (hk : 0 < k) :
    RealEnclosed grid (realEndpointBox k) (R c 9 (1/(k:ℝ))) := by
  have h : RealEnclosed grid (pointBox 1 k) (1/(k:ℝ)) := by
    simpa only [Int.cast_one] using pointBox_enclosed 1 k hk
  exact R_enclosed grid chart_scale_pos chart (pointBox 1 k) c _
    (parameter_enclosed c hc) h 9

theorem endpoint_cross_integer :
    32*(realEndpointBox 32).hi < 3*grid ∧ grid < 10*(realEndpointBox 20).lo ∧
    -3*grid < 32*(imagEndpointBox 40).lo ∧ 10*(imagEndpointBox 32).hi <  -grid := by
  decide +kernel

theorem endpoint_cross_bounds (c : ℝ) (hc : TipParameter c) :
    R c 9 (1/32) < (3:ℝ)/32 ∧ (1:ℝ)/10 < R c 9 (1/20) ∧
    -(3:ℝ)/32 < imagReturn c (1/40) ∧ imagReturn c (1/32) <  -(1:ℝ)/10 := by
  obtain ⟨h1,h2,h3,h4⟩ := endpoint_cross_integer
  refine ⟨?_,?_,?_,?_⟩
  · simpa using upper_bound 3 32 (by decide) (real_endpoint_enclosed c hc 32 (by decide)) h1
  · simpa using lower_bound 1 10 (by decide) (real_endpoint_enclosed c hc 20 (by decide)) h2
  · simpa using lower_bound (-3) 32 (by decide) (imag_endpoint_enclosed c hc 40 (by decide)) h3
  · simpa using upper_bound (-1) 10 (by decide) (imag_endpoint_enclosed c hc 32 (by decide))
      (by simpa using h4)

private theorem root_between (F : ℝ→ℝ) (hF : Continuous F) (l r v : ℝ)
    (hlr : l < r) (hl : F l < v) (hr : v < F r) :
    ∃ x, l < x ∧ x < r ∧ F x=v := by
  obtain ⟨x,hx,he⟩ := (intermediate_value_Icc hlr.le hF.continuousOn)
    (show v∈Icc (F l) (F r) from ⟨hl.le,hr.le⟩)
  refine ⟨x,?_,?_,he⟩
  · exact lt_of_le_of_ne hx.1 (fun h => (ne_of_lt hl) (h ▸ he))
  · exact lt_of_le_of_ne hx.2 (fun h => (ne_of_gt hr) (h ▸ he))

/-- These are actual endpoint equations at the original dividing
target, not endpoints prescribed on a candidate tree. -/
theorem cross_lengths_exist (c a : ℝ) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    ∃ r s : ℝ, 1/32 < r ∧ r < 1/20 ∧ 1/40 < s ∧ s < 1/32 ∧
      R c 9 r=a ∧ imagReturn c s= -a := by
  obtain ⟨h1,h2,h3,h4⟩ := endpoint_cross_bounds c hc
  obtain ⟨r,hr1,hr2,hr⟩ := root_between (R c 9) (R_continuous c 9)
    (1/32) (1/20) a (by norm_num) (h1.trans ha.1) (ha.2.1.trans h2)
  obtain ⟨s,hs1,hs2,hs⟩ := root_between (fun t => -imagReturn c t)
    (imagReturn_continuous c).neg (1/40) (1/32) a (by norm_num)
    (by linarith) (by linarith)
  exact ⟨r,s,hr1,hr2,hs1,hs2,hr,by linarith⟩

structure CrossLengths (c a : ℝ) where
  r : ℝ
  s : ℝ
  r_lo : 1/32 < r
  r_hi : r < 1/20
  s_lo : 1/40 < s
  s_hi : s < 1/32
  real_end : R c 9 r=a
  imag_end : imagReturn c s= -a

def actualLengths : CrossLengths tip aTip := by
  let h := cross_lengths_exist tip aTip tip_parameter aTip_spec
  let r := Classical.choose h
  let hr := Classical.choose_spec h
  let s := Classical.choose hr
  have hs := Classical.choose_spec hr
  exact ⟨r,s,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2⟩

variable {c a : ℝ}

def realArm (L : CrossLengths c a) : Set ℂ := planar (Icc (-L.r) L.r)
def imagArm (L : CrossLengths c a) : Set ℂ := axis '' Icc (-L.s) L.s
def cross (L : CrossLengths c a) : Set ℂ := realArm L ∪ imagArm L
def firstTarget (L : CrossLengths c a) : Set ℝ := Icc (c-L.s^2) (c+L.r^2)

theorem firstTarget_near (L : CrossLengths c a) : firstTarget L ⊆ near c := by
  intro x hx
  have hs : L.s^2 ≤ (1/32:ℝ)^2 := by
    have hh := mul_nonneg (show 0≤1/32-L.s by linarith [L.s_hi])
      (show 0≤1/32+L.s by linarith [L.s_lo])
    nlinarith
  have hr : L.r^2 ≤ (1/20:ℝ)^2 := by
    have hh := mul_nonneg (show 0≤1/20-L.r by linarith [L.r_hi])
      (show 0≤1/20+L.r by linarith [L.r_lo])
    nlinarith
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem zero_in_cross (L : CrossLengths c a) : (0:ℂ)∈cross L :=
  Or.inl ⟨0,⟨by linarith [L.r_lo],by linarith [L.r_lo]⟩,by simp⟩

theorem cross_compact (L : CrossLengths c a) : IsCompact (cross L) :=
  (isCompact_Icc.image Complex.continuous_ofReal).union
    (isCompact_Icc.image axis_continuous)

theorem cross_connected (L : CrossLengths c a) : IsConnected (cross L) := by
  have hR : IsConnected (realArm L) :=
    (isConnected_Icc (by linarith [L.r_lo] : -L.r≤L.r)).image _
      Complex.continuous_ofReal.continuousOn
  have hI : IsConnected (imagArm L) :=
    (isConnected_Icc (by linarith [L.s_lo] : -L.s≤L.s)).image _
      axis_continuous.continuousOn
  have hi : (realArm L ∩ imagArm L).Nonempty :=
    ⟨0,⟨⟨0,⟨by linarith [L.r_lo],by linarith [L.r_lo]⟩,by simp⟩,
      ⟨0,⟨by linarith [L.s_lo],by linarith [L.s_lo]⟩,by simp [axis]⟩⟩⟩
  exact IsConnected.union hi hR hI

private theorem square_bound (x r : ℝ) (hx : x∈Icc (-r) r) : x^2≤r^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤r+x by linarith [hx.1])]

private theorem bound_of_square (x r : ℝ) (hr : 0 < r) (h : x^2≤r^2) :
    x∈Icc (-r) r := by
  constructor
  · by_contra hn
    have hh := mul_pos (show 0 <  -r-x by linarith) (show 0 < r-x by linarith)
    nlinarith
  · by_contra hn
    have hh := mul_pos (show 0 < x-r by linarith) (show 0 < x+r by linarith)
    nlinarith

/-- Exact full inverse of the interval crossing the critical value.
The nonreal arms are required by the polynomial itself. -/
theorem step_preimage_cross (L : CrossLengths c a) :
    step c ⁻¹' planar (firstTarget L) = cross L := by
  ext z
  constructor
  · rintro ⟨x,hx,he⟩
    have hi := congrArg Complex.im he
    have hre := congrArg Complex.re he
    simp [step,pow_two,Complex.mul_im] at hi
    simp [step,pow_two,Complex.mul_re] at hre
    have hprod : z.re*z.im=0 := by linarith
    rcases mul_eq_zero.mp hprod with hr | hi'
    · have hz : z=axis z.im := by
        apply Complex.ext <;> simp [hr]
      have hsq : z.im^2≤L.s^2 := by nlinarith [hx.1,hre,hr]
      exact Or.inr ⟨z.im,bound_of_square _ _ (by linarith [L.s_lo]) hsq,hz.symm⟩
    · have hz : z=(z.re:ℂ) := by
        apply Complex.ext <;> simp [hi']
      have hsq : z.re^2≤L.r^2 := by nlinarith [hx.2,hre,hi']
      exact Or.inl ⟨z.re,bound_of_square _ _ (by linarith [L.r_lo]) hsq,hz.symm⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · refine ⟨f c x,?_,(step_real c x).symm⟩
      change c-L.s^2≤x^2+c ∧ x^2+c≤c+L.r^2
      constructor <;> nlinarith [sq_nonneg x,sq_nonneg L.s,square_bound x L.r hx]
    · refine ⟨c-x^2,?_,(step_axis c x).symm⟩
      constructor <;> nlinarith [sq_nonneg x,sq_nonneg L.r,square_bound x L.s hx]

theorem firstTarget_image_nine (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    R c 8 '' firstTarget L=I a := by
  have hlow : R c 8 (c-L.s^2)= -a := L.imag_end
  have hhigh : R c 8 (c+L.r^2)=a := by
    calc
      R c 8 (c+L.r^2) = R c 8 (f c L.r) := by rw [f,add_comm c]
      _ = R c 9 L.r := (R_shift c 8 L.r).symm
      _ = a := L.real_end
  have hl : c-L.s^2≤c+L.r^2 := by linarith [sq_nonneg L.s,sq_nonneg L.r]
  have hleft : c-L.s^2∈firstTarget L := ⟨le_rfl,hl⟩
  have hright : c+L.r^2∈firstTarget L := ⟨hl,le_rfl⟩
  have hm := (eight_strictMono c hc).monotoneOn
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨hlow ▸ hm (firstTarget_near L hleft) (firstTarget_near L hx) hx.1,
      hhigh ▸ hm (firstTarget_near L hx) (firstTarget_near L hright) hx.2⟩
  · have hconn : IsPreconnected (R c 8 '' firstTarget L) :=
      isPreconnected_Icc.image _ (R_continuous c 8).continuousOn
    exact hconn.Icc_subset ⟨_,hleft,hlow⟩ ⟨_,hright,hhigh⟩

theorem orbit_axis (c t : ℝ) (n : ℕ) :
    orbit (c:ℂ) (n+1) (axis t) = (R c n (c-t^2):ℂ) := by
  rw [← orbit_shift]
  change orbit (c:ℂ) n (step c (axis t))=_
  rw [step_axis,complex_R]

theorem cross_maps_to_spine (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    MapsTo (orbit (c:ℂ) 9) (cross L) (planar (I a)) := by
  intro z hz
  rw [← step_preimage_cross L] at hz
  obtain ⟨x,hx,he⟩ := hz
  rw [← orbit_shift]
  change orbit (c:ℂ) 8 (step c z) ∈ planar (I a)
  rw [← he,complex_R]
  have hmem : R c 8 x∈I a := by
    rw [← firstTarget_image_nine L hc ha]
    exact ⟨x,hx,rfl⟩
  exact ⟨_,hmem,rfl⟩

/-- Connected inverse sets through a noncritical real interval
cannot pick up the opposite square-root branch. This is a statement
about actual complex sets, not a real-only restriction. -/
private theorem no_extra_complex (c : ℝ) (A : Set ℝ) (B : Set ℂ)
    (hB : IsPreconnected B) (hA : planar A ⊆ B) (h0 : (0:ℝ)∉A)
    (hm : MapsTo (step c) B (planar (f c '' A))) : B⊆planar A := by
  have H (z : ℂ) (hz : z∈B) :
      ∃ x∈A, z=(x:ℂ) ∨ z=-(x:ℂ) := by
    obtain ⟨u,⟨x,hx,rfl⟩,he⟩ := hm hz
    have he' : ((x:ℂ)^2+(c:ℂ))=z^2+(c:ℂ) := by
      simpa [step,f,Complex.ofReal_add,Complex.ofReal_pow] using he
    have hh : (z-(x:ℂ))*(z+(x:ℂ))=0 := by linear_combination -he'
    exact ⟨x,hx,(mul_eq_zero.mp hh).imp sub_eq_zero.mp (fun h => eq_neg_of_add_eq_zero_left h)⟩
  have hzero : ¬∃ z∈B, z.re=0 := by
    rintro ⟨z,hz,hre⟩
    obtain ⟨x,hx,hz'⟩ := H z hz
    have hh : x=0 := by
      rcases hz' with he | he
      · simpa [he] using hre
      · simpa [he] using hre
    exact h0 (hh ▸ hx)
  intro z hz
  obtain ⟨x,hx,he | he⟩ := H z hz
  · exact ⟨x,hx,he.symm⟩
  · exfalso
    apply hzero
    have hxB : (x:ℂ)∈B := hA ⟨x,hx,rfl⟩
    have hc : IsPreconnected (Complex.re '' B) :=
      hB.image _ Complex.continuous_re.continuousOn
    have hpos : x∈Complex.re '' B := ⟨(x:ℂ),hxB,by simp⟩
    have hneg : -x∈Complex.re '' B := ⟨z,hz,by simp [he]⟩
    rcases le_total 0 x with hp | hn
    · exact hc.Icc_subset hneg hpos ⟨by linarith,hp⟩
    · exact hc.Icc_subset hpos hneg ⟨hn,by linarith⟩

def preimage (c a : ℝ) (n : ℕ) : Set ℂ := orbit (c:ℂ) n ⁻¹' planar (I a)

theorem preimage_succ (c a : ℝ) (n : ℕ) :
    preimage c a (n+1) = step c ⁻¹' preimage c a n := by
  ext z
  change orbit (c:ℂ) (n+1) z ∈ planar (I a) ↔
    orbit (c:ℂ) n (z^2+(c:ℂ)) ∈ planar (I a)
  rw [orbit_shift]

private theorem planar_step_image (c : ℝ) (A : Set ℝ) :
    step c '' planar A = planar (f c '' A) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨f c x,⟨x,hx,rfl⟩,(step_real c x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨(x:ℂ),⟨x,hx,rfl⟩,step_real c x⟩

private theorem image_component_into (c : ℝ) (X Y : Set ℂ)
    (x : ℂ) (hx : x∈X) (hm : MapsTo (step c) X Y) :
    MapsTo (step c) (connectedComponentIn X x)
      (connectedComponentIn Y (step c x)) := by
  have hC : IsPreconnected (step c '' connectedComponentIn X x) :=
    isPreconnected_connectedComponentIn.image _ (step_continuous c).continuousOn
  have hsub : step c '' connectedComponentIn X x ⊆ Y := by
    rintro _ ⟨z,hz,rfl⟩
    exact hm (connectedComponentIn_subset _ _ hz)
  have hmem : step c x∈step c '' connectedComponentIn X x :=
    ⟨x,mem_connectedComponentIn hx,rfl⟩
  exact fun z hz => hC.subset_connectedComponentIn hmem hsub ⟨z,hz,rfl⟩

def regularPhase (L : CrossLengths c a) (n : ℕ) : Set ℝ :=
  R c n '' firstTarget L

private theorem regularPhase_step (L : CrossLengths c a) (n : ℕ) :
    f c '' regularPhase L n = regularPhase L (n+1) := by
  rw [regularPhase,regularPhase,iterate_image_comp c n 1]
  rfl

private theorem regularPhase_anchor (L : CrossLengths c a) (n : ℕ) :
    P c (n+1) ∈ regularPhase L n := by
  refine ⟨c,⟨by linarith [sq_nonneg L.s],by linarith [sq_nonneg L.r]⟩,?_⟩
  unfold P
  rw [R_shift]
  simp [f]

private theorem regularPhase_no_zero (L : CrossLengths c a) (hc : TipParameter c)
    (n : ℕ) (hn : n < 8) : (0:ℝ)∉regularPhase L n := by
  rintro ⟨x,hx,he⟩
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := near_iterate_signs c x hc (firstTarget_near L hx)
  interval_cases n
  · change x=0 at he
    linarith
  all_goals linarith

private theorem regularPhase_in_preimage (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) (n : ℕ) (hn : n≤8) :
    planar (regularPhase L n) ⊆ preimage c a (8-n) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change orbit (c:ℂ) (8-n) ((R c n x:ℝ):ℂ)∈planar (I a)
  rw [complex_R,← R_add]
  have he : n+(8-n)=8 := by omega
  rw [he]
  exact ⟨_,by rw [← firstTarget_image_nine L hc ha]; exact ⟨x,hx,rfl⟩,rfl⟩

/-- The eight regular predecessors are exact components in the
actual complex plane. The terminal induction starts at the actual
target spine, not at a hypothetical component census. -/
theorem regular_phase_component (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) (n : ℕ) (hn : n≤8) :
    connectedComponentIn (preimage c a (8-n)) (P c (n+1):ℂ) =
      planar (regularPhase L n) := by
  have H (k : ℕ) (hk : k≤8) :
      connectedComponentIn (preimage c a k) (P c (9-k):ℂ) =
        planar (regularPhase L (8-k)) := by
    induction k with
    | zero =>
      simp only [Nat.sub_zero]
      rw [regularPhase,firstTarget_image_nine L hc ha]
      have hpre : preimage c a 0=planar (I a) := rfl
      rw [hpre]
      have hp : (P c 9:ℂ)∈planar (I a) :=
        ⟨P c 9,K_in_spine c a hc ha.1
          ⟨le_rfl,(le_of_lt (by
            have h := source_critical_bounds c hc
            linarith [h.2.2.2.2.1,h.2.2.2.2.2.1] : P c 9 < P c 18))⟩,rfl⟩
      apply Subset.antisymm (connectedComponentIn_subset _ _)
      have hconn : IsPreconnected (planar (I a)) :=
        isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
      exact hconn.subset_connectedComponentIn hp (fun _ h => h)
    | succ k ih =>
      let j := 8-(k+1)
      have hj : j+1=8-k := by dsimp [j]; omega
      have hj' : j+1=9-(k+1) := by dsimp [j]; omega
      have hsub : planar (regularPhase L j)⊆preimage c a (k+1) := by
        have h := regularPhase_in_preimage L hc ha j (by dsimp [j]; omega)
        have he : 8-j=k+1 := by dsimp [j]; omega
        rwa [he] at h
      have hp : (P c (j+1):ℂ)∈planar (regularPhase L j) :=
        ⟨_,regularPhase_anchor L j,rfl⟩
      let B := connectedComponentIn (preimage c a (k+1)) (P c (j+1):ℂ)
      have hAB : planar (regularPhase L j)⊆B :=
        ((isPreconnected_Icc.image _ (R_continuous c j).continuousOn).image _
          Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn hp hsub
      have hm : MapsTo (step c) (preimage c a (k+1)) (preimage c a k) := by
        rw [preimage_succ]
        exact fun _ h => h
      have hmap := image_component_into c _ _ _ (hsub hp) hm
      have hstep : step c (P c (j+1):ℂ)=(P c (9-k):ℂ) := by
        rw [step_real]
        have he : j+2=9-k := by omega
        change (P c (j+2):ℂ) = (P c (9-k):ℂ)
        rw [he]
      rw [hstep,ih (by omega),← hj,← regularPhase_step] at hmap
      have heq : B=planar (regularPhase L j) :=
        Subset.antisymm (no_extra_complex c _ B isPreconnected_connectedComponentIn
          hAB (regularPhase_no_zero L hc j (by dsimp [j]; omega)) hmap) hAB
      simpa only [B,j,← hj'] using heq
  have he : 8-(8-n)=n := by omega
  have he' : 9-(8-n)=n+1 := by omega
  simpa only [he,he'] using H (8-n) (by omega)

/-- The central connected component at physical depth nine is
precisely the four-arm cross, including both nonreal arms. -/
theorem central_ninth_component (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    connectedComponentIn (preimage c a 9) (0:ℂ)=cross L := by
  have hsub : cross L⊆preimage c a 9 := cross_maps_to_spine L hc ha
  have h0 := zero_in_cross L
  have hAC : cross L⊆connectedComponentIn (preimage c a 9) (0:ℂ) :=
    (cross_connected L).isPreconnected.subset_connectedComponentIn h0 hsub
  have hm : MapsTo (step c) (preimage c a 9) (preimage c a 8) := by
    rw [show (9:ℕ)=8+1 by decide,preimage_succ]
    exact fun _ h => h
  have hmap := image_component_into c _ _ _ (hsub h0) hm
  have he : step c 0=(P c 1:ℂ) := by simp [step,P,R,f]
  have hreg := regular_phase_component L hc ha 0 (by decide)
  have hphase : regularPhase L 0=firstTarget L := by
    change id '' firstTarget L=firstTarget L
    rw [image_id]
  rw [he,hreg,hphase] at hmap
  apply Subset.antisymm _ hAC
  intro z hz
  rw [← step_preimage_cross L]
  exact hmap hz

theorem actual_ninth_cross :
    connectedComponentIn (preimage tip aTip 9) (0:ℂ)=cross actualLengths :=
  central_ninth_component actualLengths tip_parameter aTip_spec

theorem cross_contains_terminal (L : CrossLengths c a) (hc : TipParameter c) :
    planar (K c)⊆cross L := by
  have h := source_critical_bounds c hc
  rintro _ ⟨x,hx,rfl⟩
  exact Or.inl ⟨x,⟨by linarith [L.r_lo,hx.1,h.2.2.2.1],
    by linarith [L.r_lo,hx.2,h.2.2.2.2.2.2]⟩,rfl⟩

theorem cross_contains_nonreal (L : CrossLengths c a) :
    ∃ z∈cross L, z.im≠0 := by
  refine ⟨axis L.s,Or.inr ⟨L.s,⟨by linarith [L.s_lo],le_rfl⟩,rfl⟩,?_⟩
  rw [axis_im]
  linarith [L.s_lo]

theorem cross_in_filled (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    cross L⊆quadraticFilled (c:ℂ) := by
  have hback (n : ℕ) (z : ℂ) :
      orbit (c:ℂ) n z ∈ quadraticFilled (c:ℂ) → z∈quadraticFilled (c:ℂ) := by
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro h
      have h' : orbit (c:ℂ) n z∈quadraticFilled (c:ℂ) :=
        (quadratic_filled_complete_invariant _ _).1 h
      exact ih h'
  intro z hz
  apply hback 9
  obtain ⟨x,hx,he⟩ := cross_maps_to_spine L hc ha hz
  rw [← he]
  exact core_in_actual_filled c hc
    ⟨x,spine_in_core c a hc ha.2.1 hx,rfl⟩

theorem cross_full_Julia (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a)
    (he : interior (quadraticFilled (c:ℂ))=∅) :
    IsConnected (cross L) ∧ IsCompact (cross L) ∧
      IsConnected (cross L)ᶜ ∧ cross L⊆frontier (quadraticFilled (c:ℂ)) := by
  have hf := quadratic_filled_compact_subcarrier_full (c:ℂ) _ (cross_compact L)
    (cross_in_filled L hc ha) he
  refine ⟨cross_connected L,cross_compact L,hf.2,?_⟩
  rw [frontier,(quadratic_filled_compact (c:ℂ)).isClosed.closure_eq,he,Set.sdiff_empty]
  exact cross_in_filled L hc ha


/-! ## The exact pulled-back terminal atom -/

theorem planar_real_mem (A : Set ℝ) (x : ℝ) :
    (x:ℂ)∈planar A ↔ x∈A := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [Complex.ofReal_injective he] at hy
    exact hy
  · intro hx
    exact ⟨x,hx,rfl⟩

def pulledInventory (L : CrossLengths c a) : Set ℂ :=
  cross L ∩ orbit (c:ℂ) 9 ⁻¹' planar (U c a)

theorem pulledInventory_compact (L : CrossLengths c a) :
    IsCompact (pulledInventory L) :=
  (cross_compact L).inter_right
    (((U_compact c a).image Complex.continuous_ofReal).isClosed.preimage
      ((orbit_continuous 9).comp (continuous_const.prodMk continuous_id)))

private theorem k_pos (hc : TipParameter c) : 0 < P c 18 :=
  (source_critical_bounds c hc).2.2.2.2.2.1

private theorem k_cap (hc : TipParameter c) : P c 18 < 1/32 :=
  (source_critical_bounds c hc).2.2.2.2.2.2

theorem K_symmetric (hc : TipParameter c) : K c = Icc (-P c 18) (P c 18) := by
  have h : P c 9= -P c 18 := by linarith [tip_equation c hc]
  exact congrArg (fun x : ℝ => Icc x (P c 18)) h

theorem endpoint_terminal_return (hc : TipParameter c) :
    R c 9 (P c 18)=P c 18 := by
  have h := P_periodic_tail c hc 8
  exact (R_add c 18 9 0).symm.trans h

private theorem real_nine_abs (c x : ℝ) : R c 9 x=R c 9 |x| := by
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn,R_even c 8]

private theorem imag_nine_abs (c x : ℝ) : imagReturn c x=imagReturn c |x| := by
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn,imagReturn_even]

/-- The exact preimage of the terminal interval inside the central
complex component is the same terminal interval. The imaginary
arms, except the critical point itself, are outside this atom. -/
theorem cross_preimage_terminal (L : CrossLengths c a) (hc : TipParameter c) :
    cross L ∩ orbit (c:ℂ) 9 ⁻¹' planar (K c) = planar (K c) := by
  apply Subset.antisymm
  · rintro z ⟨hz,hm⟩
    rcases hz with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · rw [mem_preimage,complex_R,planar_real_mem] at hm
      have hle : |x|≤P c 18 := by
        by_contra hn
        have h1 : P c 18∈Icc (0:ℝ) (1/20) :=
          ⟨(k_pos hc).le,by linarith [k_cap hc]⟩
        have h2 : |x|∈Icc (0:ℝ) (1/20) :=
          ⟨abs_nonneg _,(abs_le.mpr hx).trans L.r_hi.le⟩
        have hlt := real_nine_strictMono c hc h1 h2 (lt_of_not_ge hn)
        rw [endpoint_terminal_return hc,←real_nine_abs] at hlt
        exact (not_lt_of_ge hm.2) hlt
      rw [K_symmetric hc]
      exact ⟨x,abs_le.mp hle,rfl⟩
    · rw [mem_preimage,show (9:ℕ)=8+1 by decide,orbit_axis,planar_real_mem] at hm
      change imagReturn c x∈K c at hm
      have hx0 : x=0 := by
        by_contra hn
        have h1 : (0:ℝ)∈Icc 0 (1/32) := by constructor <;> norm_num
        have h2 : |x|∈Icc (0:ℝ) (1/32) :=
          ⟨abs_nonneg _,(abs_le.mpr hx).trans L.s_hi.le⟩
        have hlt := imag_nine_strictAnti c hc h1 h2 (abs_pos.mpr hn)
        rw [imagReturn_zero,←imag_nine_abs] at hlt
        exact (not_lt_of_ge hm.1) hlt
      subst x
      exact ⟨0,K_contains_zero c hc,by simp [axis]⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨cross_contains_terminal L hc ⟨x,hx,rfl⟩,?_⟩
    rw [mem_preimage,complex_R,planar_real_mem]
    have hh : R c 9 x∈R c 9 '' K c := ⟨x,hx,rfl⟩
    rwa [terminal_return c hc] at hh

theorem terminal_in_pulledInventory (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32 < a ∧ a < 1/10 ∧ R c 3 a=a) :
    planar (K c) ⊆ pulledInventory L := by
  intro z hz
  have hm : z∈cross L ∩ orbit (c:ℂ) 9 ⁻¹' planar (K c) := by
    rwa [cross_preimage_terminal L hc]
  refine ⟨hm.1,?_⟩
  obtain ⟨x,hx,he⟩ := hm.2
  exact ⟨x,K_subset_U c a (K_in_spine c a hc ha.1) hx,he⟩

private theorem component_image_bound {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (W : Set X) (V : Set Y) (F : X→Y) (hF : Continuous F)
    (hm : MapsTo F W V) (x : X) (hx : x∈W) :
    MapsTo F (connectedComponentIn W x) (connectedComponentIn V (F x)) := by
  have hC : IsPreconnected (F '' connectedComponentIn W x) :=
    isPreconnected_connectedComponentIn.image _ hF.continuousOn
  have hsub : F '' connectedComponentIn W x⊆V := by
    rintro _ ⟨z,hz,rfl⟩
    exact hm (connectedComponentIn_subset W x hz)
  have ha : F x∈F '' connectedComponentIn W x :=
    ⟨x,mem_connectedComponentIn hx,rfl⟩
  exact fun z hz => hC.subset_connectedComponentIn ha hsub ⟨z,hz,rfl⟩

private theorem orbit_zero_re (c : ℝ) (n : ℕ) :
    (orbit (c:ℂ) n 0).re=P c n := by
  have h := complex_R c n 0
  simpa only [Complex.ofReal_zero,Complex.ofReal_re,P] using congrArg Complex.re h

private theorem pulled_image_in_S (L : CrossLengths c a) :
    MapsTo (fun z : ℂ => (orbit (c:ℂ) 9 z).re) (pulledInventory L) (S c a) := by
  intro z hz
  obtain ⟨x,hx,he⟩ := hz.2
  change (orbit (c:ℂ) 9 z).re∈S c a
  have hh := congrArg Complex.re he
  rw [Complex.ofReal_re] at hh
  rw [←hh]
  exact U_subset_S c a hx

private theorem component_image_bound_at {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (W : Set X) (V J : Set Y) (F : X→Y) (hF : Continuous F)
    (hm : MapsTo F W V) (x : X) (hx : x∈W)
    (y : Y) (hy : F x=y) (hJ : connectedComponentIn V y=J) :
    MapsTo F (connectedComponentIn W x) J := by
  have h := component_image_bound W V F hF hm x hx
  rw [hy,hJ] at h
  exact h

private theorem orbit_re_continuous (c : ℝ) (n : ℕ) :
    Continuous (fun z : ℂ => (orbit (c:ℂ) n z).re) :=
  Complex.continuous_re.comp ((orbit_continuous n).comp
    (continuous_const.prodMk continuous_id))

private theorem pulled_zero_mem (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32<a ∧ a<1/10 ∧ R c 3 a=a) :
    (0:ℂ)∈pulledInventory L :=
  terminal_in_pulledInventory L hc ha ⟨0,K_contains_zero c hc,by simp⟩

private theorem left_terminal_component (hc : TipParameter c)
    (ha : 3/32<a ∧ a<1/10 ∧ R c 3 a=a) :
    connectedComponentIn (S c a) (P c 9)=K c := by
  apply terminal_exact_component c a hc ha
  exact ⟨le_rfl,le_trans (source_critical_bounds c hc).2.2.2.2.1.le (k_pos hc).le⟩

private theorem orbit_component_bound (c : ℝ) (n : ℕ)
    (W : Set ℂ) (V J : Set ℝ)
    (hm : MapsTo (fun z : ℂ => (orbit (c:ℂ) n z).re) W V)
    (hx : (0:ℂ)∈W) (hJ : connectedComponentIn V (P c n)=J) :
    MapsTo (fun z : ℂ => (orbit (c:ℂ) n z).re)
      (connectedComponentIn W (0:ℂ)) J :=
  component_image_bound_at W V J _ (orbit_re_continuous c n)
    hm 0 hx (P c n) (orbit_zero_re c n) hJ

private theorem pulled_component_image_K (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32<a ∧ a<1/10 ∧ R c 3 a=a) :
    MapsTo (fun z : ℂ => (orbit (c:ℂ) 9 z).re)
      (connectedComponentIn (pulledInventory L) (0:ℂ)) (K c) :=
  orbit_component_bound c 9 (pulledInventory L) (S c a) (K c)
    (pulled_image_in_S L) (pulled_zero_mem L hc ha) (left_terminal_component hc ha)

theorem central_pulled_atom (L : CrossLengths c a) (hc : TipParameter c)
    (ha : 3/32<a ∧ a<1/10 ∧ R c 3 a=a) :
    connectedComponentIn (pulledInventory L) (0:ℂ)=planar (K c) := by
  have hK := terminal_in_pulledInventory L hc ha
  have h0 : (0:ℂ)∈planar (K c) := ⟨0,K_contains_zero c hc,by simp⟩
  have hconn : IsPreconnected (planar (K c)) :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  apply Subset.antisymm _ (hconn.subset_connectedComponentIn h0 hK)
  intro z hz
  have hzW : z∈pulledInventory L := connectedComponentIn_subset _ _ hz
  have hmem : (orbit (c:ℂ) 9 z).re∈K c := pulled_component_image_K L hc ha hz
  obtain ⟨x,hx,he⟩ := hzW.2
  have hre : x=(orbit (c:ℂ) 9 z).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re he
  have hxK : x∈K c := hre.symm ▸ hmem
  have hp : z∈cross L ∩ orbit (c:ℂ) 9 ⁻¹' planar (K c) :=
    ⟨hzW.1,⟨x,hxK,he⟩⟩
  exact (cross_preimage_terminal L hc) ▸ hp

theorem actual_central_pulled_atom :
    connectedComponentIn (pulledInventory actualLengths) (0:ℂ)=planar (K tip) :=
  central_pulled_atom actualLengths tip_parameter aTip_spec

/-! ## Four physical sectors and the two types of original lifts -/

def cart (x y : ℝ) : ℂ := (x:ℂ)+axis y

@[simp] theorem cart_re (x y : ℝ) : (cart x y).re=x := by simp [cart]
@[simp] theorem cart_im (x y : ℝ) : (cart x y).im=y := by simp [cart]

theorem cart_coordinates (z : ℂ) : cart z.re z.im=z := by
  apply Complex.ext <;> simp

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def sideInterval (b : Bool) (r : ℝ) : Set ℝ :=
  if b then Ioo 0 r else Ioo (-r) 0

def quadrant (L : CrossLengths c a) (g : Bool×Bool) : Set ℂ :=
  {z | z.re∈sideInterval g.1 L.r ∧ z.im∈sideInterval g.2 L.s}

def box (L : CrossLengths c a) : Set ℂ :=
  {z | z.re∈Ioo (-L.r) L.r ∧ z.im∈Ioo (-L.s) L.s}

private theorem sideInterval_preconnected (b : Bool) (r : ℝ) :
    IsPreconnected (sideInterval b r) := by cases b <;> simp [sideInterval,isPreconnected_Ioo]

private theorem sideInterval_nonzero (b : Bool) (r x : ℝ)
    (hx : x∈sideInterval b r) : x≠0 := by
  cases b <;> simp [sideInterval] at hx <;> linarith

private theorem signed_in_side (b : Bool) (r t : ℝ) (ht : 0 < t) (htr : t < r) :
    signed b t∈sideInterval b r := by
  cases b <;> simp [signed,sideInterval,ht,htr]

private theorem sideInterval_in_box (b : Bool) (r x : ℝ)
    (hx : x∈sideInterval b r) : x∈Ioo (-r) r := by
  cases b <;> simp [sideInterval] at hx
  · exact ⟨hx.1,by linarith [hx.1,hx.2]⟩
  · exact ⟨by linarith [hx.1,hx.2],hx.2⟩

theorem quadrant_preconnected (L : CrossLengths c a) (g : Bool×Bool) :
    IsPreconnected (quadrant L g) := by
  let F : ℝ×ℝ→ℂ := fun z => cart z.1 z.2
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      (axis_continuous.comp continuous_snd)
  have he : quadrant L g=F '' (sideInterval g.1 L.r ×ˢ sideInterval g.2 L.s) := by
    ext z
    constructor
    · intro h
      exact ⟨(z.re,z.im),h,cart_coordinates z⟩
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      change (cart x y).re∈sideInterval g.1 L.r ∧
        (cart x y).im∈sideInterval g.2 L.s
      exact ⟨by rw [cart_re]; exact h.1,by rw [cart_im]; exact h.2⟩
  rw [he]
  exact ((sideInterval_preconnected g.1 L.r).prod
    (sideInterval_preconnected g.2 L.s)).image _ hF.continuousOn

theorem quadrant_off_cross (L : CrossLengths c a) (g : Bool×Bool) :
    quadrant L g⊆box L \ cross L := by
  intro z hz
  refine ⟨⟨sideInterval_in_box _ _ _ hz.1,sideInterval_in_box _ _ _ hz.2⟩,?_⟩
  rintro (⟨x,_,rfl⟩ | ⟨x,_,rfl⟩)
  · exact sideInterval_nonzero _ _ _ hz.2 (by simp)
  · exact sideInterval_nonzero _ _ _ hz.1 (by simp)

private theorem box_off_axes (L : CrossLengths c a) (z : ℂ)
    (hz : z∈box L \ cross L) : z.re≠0 ∧ z.im≠0 := by
  constructor
  · intro h
    have he : axis z.im=z := by apply Complex.ext <;> simp [h]
    exact hz.2 (Or.inr ⟨z.im,⟨hz.1.2.1.le,hz.1.2.2.le⟩,he⟩)
  · intro h
    have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [h]
    exact hz.2 (Or.inl ⟨z.re,⟨hz.1.1.1.le,hz.1.1.2.le⟩,he⟩)

private theorem side_sign_eq (b d : Bool) (r x : ℝ)
    (hb : x∈sideInterval b r) (hd : x∈sideInterval d r) : b=d := by
  cases b <;> cases d <;> simp_all [sideInterval] <;> linarith

/-- A connected subset of the physical rectangular complement cannot
cross either actual axis arm. Thus the four quadrants are the exact
local complementary components, not four assigned names. -/
theorem quadrant_exact_component (L : CrossLengths c a) (g : Bool×Bool)
    (x : ℂ) (hx : x∈quadrant L g) :
    connectedComponentIn (box L \ cross L) x = quadrant L g := by
  have hsub := quadrant_off_cross L g
  have hC : IsPreconnected (connectedComponentIn (box L \ cross L) x) :=
    isPreconnected_connectedComponentIn
  have hxC : x∈connectedComponentIn (box L \ cross L) x :=
    mem_connectedComponentIn (hsub hx)
  apply Subset.antisymm _ ((quadrant_preconnected L g).subset_connectedComponentIn hx hsub)
  intro z hz
  have hzB := connectedComponentIn_subset (box L \ cross L) x hz
  have hno := box_off_axes L z hzB
  have H (f : ℂ→ℝ) (hf : Continuous f) (hn : ∀ w∈box L \ cross L, f w≠0)
      (b : Bool) (r : ℝ) (hx' : f x∈sideInterval b r)
      (hz' : f z∈Ioo (-r) r) : f z∈sideInterval b r := by
    have hC' : IsPreconnected (f '' connectedComponentIn (box L \ cross L) x) :=
      hC.image _ hf.continuousOn
    have hx'': f x∈f '' connectedComponentIn (box L \ cross L) x := ⟨x,hxC,rfl⟩
    have hz'': f z∈f '' connectedComponentIn (box L \ cross L) x := ⟨z,hz,rfl⟩
    have hz0 := hn z hzB
    cases b
    · change f x∈Ioo (-r) 0 at hx'
      change f z∈Ioo (-r) 0
      refine ⟨hz'.1,?_⟩
      by_contra hh
      obtain ⟨w,hw,he⟩ := hC'.Icc_subset hx'' hz'' ⟨hx'.2.le,le_of_not_gt hh⟩
      exact hn w (connectedComponentIn_subset _ _ hw) he
    · change f x∈Ioo 0 r at hx'
      change f z∈Ioo 0 r
      refine ⟨?_,hz'.2⟩
      by_contra hh
      obtain ⟨w,hw,he⟩ := hC'.Icc_subset hz'' hx'' ⟨le_of_not_gt hh,hx'.1.le⟩
      exact hn w (connectedComponentIn_subset _ _ hw) he
  exact ⟨H Complex.re Complex.continuous_re
    (fun w hw => (box_off_axes L w hw).1) g.1 L.r hx.1 hzB.1.1,
    H Complex.im Complex.continuous_im
    (fun w hw => (box_off_axes L w hw).2) g.2 L.s hx.2 hzB.1.2⟩

theorem distinct_quadrants (L : CrossLengths c a) (g h : Bool×Bool)
    (hg : g≠h) : Disjoint (quadrant L g) (quadrant L h) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact hg (Prod.ext (side_sign_eq _ _ _ _ hz.1 hw.1)
    (side_sign_eq _ _ _ _ hz.2 hw.2))

/-- Four endpoint crosscut germs at the endpoints of the physical
terminal interval, with their actual upper/lower sides. -/
def endpointGerm (c : ℝ) (g : Bool×Bool) (t : ℝ) : ℂ :=
  cart (signed g.1 (P c 18)) (signed g.2 t)

/-- Four critical crosscut germs at zero, in the four sectors of the
actual critical cross. -/
def criticalGerm (g : Bool×Bool) (t : ℝ) : ℂ :=
  cart (signed g.1 t) (signed g.2 t)

theorem endpoint_germ_sector (L : CrossLengths c a) (hc : TipParameter c)
    (g : Bool×Bool) (t : ℝ) (ht : 0 < t) (hs : t < L.s) :
    endpointGerm c g t∈quadrant L g := by
  change (cart (signed g.1 (P c 18)) (signed g.2 t)).re∈sideInterval g.1 L.r ∧
    (cart (signed g.1 (P c 18)) (signed g.2 t)).im∈sideInterval g.2 L.s
  simp only [cart_re,cart_im]
  exact ⟨signed_in_side _ _ _ (k_pos hc) ((k_cap hc).trans L.r_lo),
    signed_in_side _ _ _ ht hs⟩

theorem critical_germ_sector (L : CrossLengths c a) (g : Bool×Bool)
    (t : ℝ) (ht : 0 < t) (hr : t < L.r) (hs : t < L.s) :
    criticalGerm g t∈quadrant L g := by
  change (cart (signed g.1 t) (signed g.2 t)).re∈sideInterval g.1 L.r ∧
    (cart (signed g.1 t) (signed g.2 t)).im∈sideInterval g.2 L.s
  simp only [cart_re,cart_im]
  exact ⟨signed_in_side _ _ _ ht hr,signed_in_side _ _ _ ht hs⟩

/-- The two previous same-side endpoint collisions are genuinely
separated in the complex carrier's four local sectors. -/
theorem endpoint_sectors_injective (L : CrossLengths c a) (hc : TipParameter c)
    (t : ℝ) (ht : 0 < t) (hs : t < L.s) :
    Injective (fun g : Bool×Bool =>
      connectedComponentIn (box L \ cross L) (endpointGerm c g t)) := by
  intro g h he
  change connectedComponentIn (box L \ cross L) (endpointGerm c g t) =
    connectedComponentIn (box L \ cross L) (endpointGerm c h t) at he
  rw [quadrant_exact_component L g _ (endpoint_germ_sector L hc g t ht hs),
    quadrant_exact_component L h _ (endpoint_germ_sector L hc h t ht hs)] at he
  by_contra hn
  have hm := endpoint_germ_sector L hc g t ht hs
  exact Set.disjoint_left.mp (distinct_quadrants L g h hn) hm (he ▸ hm)

theorem two_lift_types_same_sector (L : CrossLengths c a) (hc : TipParameter c)
    (g : Bool×Bool) (t : ℝ) (ht : 0 < t) (hr : t < L.r) (hs : t < L.s) :
    connectedComponentIn (box L \ cross L) (endpointGerm c g t) =
      connectedComponentIn (box L \ cross L) (criticalGerm g t) := by
  rw [quadrant_exact_component L g _ (endpoint_germ_sector L hc g t ht hs),
    quadrant_exact_component L g _ (critical_germ_sector L g t ht hr hs)]

/-- Both kinds of gate land on the same exact terminal atom, but
their original physical germs are different. -/
theorem endpoint_landing (hc : TipParameter c) (g : Bool×Bool) :
    endpointGerm c g 0∈planar (K c) := by
  rw [K_symmetric hc]
  refine ⟨signed g.1 (P c 18),?_,?_⟩
  · cases g.1 <;> simp [signed] <;> linarith [k_pos hc]
  · simp [endpointGerm,cart,signed,axis]

theorem critical_landing (g : Bool×Bool) : criticalGerm g 0=0 := by
  simp [criticalGerm,cart,signed,axis]

theorem lifted_germs_different (hc : TipParameter c) (g : Bool×Bool) :
    endpointGerm c g≠criticalGerm g := by
  intro he
  have h := congrArg (fun F : ℝ→ℂ => (F 0).re) he
  rw [critical_landing] at h
  change (cart (signed g.1 (P c 18)) (signed g.2 0)).re=0 at h
  rw [cart_re] at h
  rcases g with ⟨b,d⟩
  cases b <;> simp [signed] at h <;> linarith [k_pos hc]

theorem endpoint_landing_image (hc : TipParameter c) (g : Bool×Bool) :
    orbit (c:ℂ) 9 (endpointGerm c g 0)=(P c 18:ℂ) := by
  have he : endpointGerm c g 0=(signed g.1 (P c 18):ℂ) := by
    simp [endpointGerm,cart,signed,axis]
  rw [he,complex_R]
  apply congrArg Complex.ofReal
  cases g.1 <;> simp [signed,R_even c 8,endpoint_terminal_return hc]

theorem critical_landing_image (g : Bool×Bool) :
    orbit (c:ℂ) 9 (criticalGerm g 0)=(P c 9:ℂ) := by
  rw [critical_landing,←Complex.ofReal_zero,complex_R]
  rfl

/-! ## A quotient-independent four-branch capacity bound -/

def tailArm (L : CrossLengths c a) (k : ℝ) (i : Fin 4) : Set ℂ :=
  ![planar (Ico (-L.r) (-k)),axis '' Ioc 0 L.s,
    planar (Ioc k L.r),axis '' Ico (-L.s) 0] i

theorem tailArm_preconnected (L : CrossLengths c a) (k : ℝ) (i : Fin 4) :
    IsPreconnected (tailArm L k i) := by
  fin_cases i
  · exact isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn
  · exact isPreconnected_Ioc.image _ axis_continuous.continuousOn
  · exact isPreconnected_Ioc.image _ Complex.continuous_ofReal.continuousOn
  · exact isPreconnected_Ico.image _ axis_continuous.continuousOn

theorem tailArm_subset (L : CrossLengths c a) (hc : TipParameter c) (i : Fin 4) :
    tailArm L (P c 18) i ⊆ cross L \ planar (K c) := by
  have hk := k_pos hc
  have hkr := (k_cap hc).trans L.r_lo
  fin_cases i
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨Or.inl ⟨x,⟨hx.1,by linarith [hx.2]⟩,rfl⟩,?_⟩
    rw [planar_real_mem,K_symmetric hc]
    intro h
    linarith [h.1,hx.2]
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨Or.inr ⟨x,⟨by linarith [L.s_lo,hx.1],hx.2⟩,rfl⟩,?_⟩
    rintro ⟨u,hu,he⟩
    have him := congrArg Complex.im he
    simp at him
    linarith [hx.1]
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨Or.inl ⟨x,⟨by linarith [hx.1],hx.2⟩,rfl⟩,?_⟩
    rw [planar_real_mem,K_symmetric hc]
    intro h
    linarith [h.2,hx.1]
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨Or.inr ⟨x,⟨hx.1,by linarith [L.s_lo,hx.2]⟩,rfl⟩,?_⟩
    rintro ⟨u,hu,he⟩
    have him := congrArg Complex.im he
    simp at him
    linarith [hx.2]

theorem cut_cross_cover (L : CrossLengths c a) (hc : TipParameter c) :
    cross L \ planar (K c) = ⋃ i : Fin 4, tailArm L (P c 18) i := by
  apply Subset.antisymm _ (iUnion_subset (tailArm_subset L hc))
  rintro z ⟨hz,hnot⟩
  rcases hz with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · rw [planar_real_mem,K_symmetric hc] at hnot
    by_cases h : x <  -P c 18
    · exact mem_iUnion.mpr ⟨0,x,⟨hx.1,h⟩,rfl⟩
    · have h' : P c 18 < x := by
        by_contra hn
        exact hnot ⟨le_of_not_gt h,le_of_not_gt hn⟩
      exact mem_iUnion.mpr ⟨2,x,⟨h',hx.2⟩,rfl⟩
  · have hx0 : x≠0 := by
      intro he
      subst x
      exact hnot ⟨0,K_contains_zero c hc,by simp [axis]⟩
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact mem_iUnion.mpr ⟨3,x,⟨hx.1,h⟩,rfl⟩
    · exact mem_iUnion.mpr ⟨1,x,⟨h,hx.2⟩,rfl⟩

/-- No continuous surjection with the actual terminal interval as
an exact fiber can produce five distinct branches at that fiber.
The proof uses the physical four-arm cut, not any chosen quotient. -/
theorem arbitrary_quotient_four_branch_bound
    {Y : Type*} [TopologicalSpace Y] (L : CrossLengths c a) (hc : TipParameter c)
    (p : cross L→Y) (v : Y) (hp : Continuous p) (hs : Surjective p)
    (hf : ∀ z : cross L, p z=v ↔ z.val∈planar (K c))
    (g : Fin 5→Y) (hg : ∀ i, g i≠v) :
    ∃ i j : Fin 5, i≠j ∧ g j∈connectedComponentIn ({v}ᶜ : Set Y) (g i) := by
  classical
  let x : Fin 5→cross L := fun i => Classical.choose (hs (g i))
  have hx (i : Fin 5) : p (x i)=g i := Classical.choose_spec (hs (g i))
  have hcover (i : Fin 5) : ∃ k : Fin 4, (x i).val∈tailArm L (P c 18) k := by
    apply mem_iUnion.mp
    rw [←cut_cross_cover L hc]
    exact ⟨(x i).property,fun h => hg i ((hx i).symm.trans ((hf (x i)).2 h))⟩
  let k : Fin 5→Fin 4 := fun i => Classical.choose (hcover i)
  have hk (i : Fin 5) : (x i).val∈tailArm L (P c 18) (k i) :=
    Classical.choose_spec (hcover i)
  have hn : ¬ Injective k := by
    intro hi
    have hcard := Fintype.card_le_of_injective k hi
    simpa using hcard
  have hpair : ∃ i j : Fin 5, k i=k j ∧ i≠j := by
    by_contra hh
    apply hn
    intro i j he
    by_contra hne
    exact hh ⟨i,j,he,hne⟩
  obtain ⟨i,j,he,hne⟩ := hpair
  let A : Set (cross L) := (Subtype.val : cross L→ℂ) ⁻¹' tailArm L (P c 18) (k i)
  have hA : IsPreconnected A := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have heA : (Subtype.val : cross L→ℂ) '' A=tailArm L (P c 18) (k i) := by
      apply Subset.antisymm (image_preimage_subset _ _)
      intro z hz
      exact ⟨⟨z,(tailArm_subset L hc (k i) hz).1⟩,hz,rfl⟩
    rw [heA]
    exact tailArm_preconnected L _ _
  have hY : p '' A⊆({v}ᶜ : Set Y) := by
    rintro _ ⟨z,hz,rfl⟩ heq
    exact (tailArm_subset L hc (k i) hz).2 ((hf z).1 heq)
  have hi : g i∈p '' A := ⟨x i,hk i,hx i⟩
  have hj : g j∈p '' A := ⟨x j,by change (x j).val∈tailArm L (P c 18) (k i)
                                  rw [he]; exact hk j,hx j⟩
  exact ⟨i,j,hne,(hA.image _ hp.continuousOn).subset_connectedComponentIn hi hY hj⟩

/-- In particular eight independently retained sector flags at one
terminal vertex cannot be assigned eight distinct branch components
in any such quotient. A finite ribbon tree has exactly one sector
flag for each incident branch. -/
theorem complete_eight_flag_no_go
    {Y : Type*} [TopologicalSpace Y] (L : CrossLengths c a) (hc : TipParameter c)
    (p : cross L→Y) (v : Y) (hp : Continuous p) (hs : Surjective p)
    (hf : ∀ z : cross L, p z=v ↔ z.val∈planar (K c))
    (g : Fin 8→Y) (hg : ∀ i, g i≠v) :
    ¬ ∀ i j : Fin 8, i≠j →
      g j∉connectedComponentIn ({v}ᶜ : Set Y) (g i) := by
  intro h
  let e : Fin 5→Fin 8 := fun i => ⟨i.val,by omega⟩
  obtain ⟨i,j,hne,hm⟩ := arbitrary_quotient_four_branch_bound L hc p v hp hs hf
    (g∘e) (fun i => hg (e i))
  have hne' : e i≠e j := fun he => hne (Fin.ext (congrArg (fun k : Fin 8 => k.val) he))
  exact h (e i) (e j) hne' hm



/-! ## Physical transport of the two types of crosscut germs -/

def stageRe (c : ℝ) (n : ℕ) (z : ℂ) : ℝ := (orbit (c:ℂ) n z).re

theorem stageRe_continuous (c : ℝ) (n : ℕ) : Continuous (stageRe c n) :=
  Complex.continuous_re.comp ((orbit_continuous n).comp
    (continuous_const.prodMk continuous_id))

def regularRegion (c : ℝ) : Set ℂ :=
  {z | stageRe c 1 z < 0 ∧ 0 < stageRe c 2 z ∧
    0 < stageRe c 3 z ∧ stageRe c 4 z < 0 ∧
    0 < stageRe c 5 z ∧ stageRe c 6 z < 0 ∧
    stageRe c 7 z < 0 ∧ 0 < stageRe c 8 z}

theorem regularRegion_open (c : ℝ) : IsOpen (regularRegion c) := by
  exact (isOpen_lt (stageRe_continuous c 1) continuous_const).inter
    ((isOpen_lt continuous_const (stageRe_continuous c 2)).inter
      ((isOpen_lt continuous_const (stageRe_continuous c 3)).inter
        ((isOpen_lt (stageRe_continuous c 4) continuous_const).inter
          ((isOpen_lt continuous_const (stageRe_continuous c 5)).inter
            ((isOpen_lt (stageRe_continuous c 6) continuous_const).inter
              ((isOpen_lt (stageRe_continuous c 7) continuous_const).inter
                (isOpen_lt continuous_const (stageRe_continuous c 8))))))))

theorem cross_in_regularRegion (L : CrossLengths c a) (hc : TipParameter c) :
    cross L⊆regularRegion c := by
  intro z hz
  rw [←step_preimage_cross L] at hz
  obtain ⟨x,hx,he⟩ := hz
  have H (n : ℕ) : stageRe c (n+1) z=R c n x := by
    unfold stageRe
    rw [←orbit_shift]
    change (orbit (c:ℂ) n (step c z)).re=_
    rw [←he,complex_R,Complex.ofReal_re]
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := near_iterate_signs c x hc (firstTarget_near L hx)
  exact ⟨by rw [H 0]; exact h0,by rw [H 1]; exact h1,by rw [H 2]; exact h2,
    by rw [H 3]; exact h3,by rw [H 4]; exact h4,by rw [H 5]; exact h5,
    by rw [H 6]; exact h6,by rw [H 7]; exact h7⟩

def regularGain (c : ℝ) (z : ℂ) : ℝ :=
  2^8 * (stageRe c 1 z * stageRe c 4 z) *
    (stageRe c 6 z * stageRe c 7 z) *
      stageRe c 2 z * stageRe c 3 z * stageRe c 5 z * stageRe c 8 z

theorem regularGain_pos (c : ℝ) (z : ℂ) (hz : z∈regularRegion c) :
    0 < regularGain c z := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hz
  have h14 : 0 < stageRe c 1 z * stageRe c 4 z := mul_pos_of_neg_of_neg h1 h4
  have h67 : 0 < stageRe c 6 z * stageRe c 7 z := mul_pos_of_neg_of_neg h6 h7
  unfold regularGain
  positivity

theorem orbit_im_step (c : ℝ) (z : ℂ) (n : ℕ) :
    (orbit (c:ℂ) (n+1) z).im =
      2*stageRe c n z*(orbit (c:ℂ) n z).im := by
  change (((orbit (c:ℂ) n z)^2)+(c:ℂ)).im=_
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,pow_two,Complex.mul_im,stageRe]
  ring

/-- The sign of the two coordinates of a source crosscut controls its
actual ninth-iterate target side. The eight regular stages contribute
a strictly positive gain, so only the critical quadratic step changes
the sector multiplicity. -/
theorem ninth_im_formula (c : ℝ) (z : ℂ) :
    (orbit (c:ℂ) 9 z).im=regularGain c z*(2*z.re*z.im) := by
  rw [orbit_im_step c z 8,orbit_im_step c z 7,orbit_im_step c z 6,
    orbit_im_step c z 5,orbit_im_step c z 4,orbit_im_step c z 3,
    orbit_im_step c z 2,orbit_im_step c z 1,orbit_im_step c z 0]
  have h0 : stageRe c 0 z=z.re := rfl
  have h00 : (orbit (c:ℂ) 0 z).im=z.im := rfl
  rw [h0,h00]
  unfold regularGain
  ring

theorem ninth_upper_side_iff (c : ℝ) (z : ℂ) (hz : z∈regularRegion c) :
    0 < (orbit (c:ℂ) 9 z).im ↔ 0 < z.re*z.im := by
  rw [ninth_im_formula]
  have hp := regularGain_pos c z hz
  constructor
  · intro h
    have h' := pos_of_mul_pos_right h hp.le
    linarith only [show (2:ℝ)*z.re*z.im=2*(z.re*z.im) by ring,h']
  · intro h
    exact mul_pos hp (by nlinarith only [h])

private theorem signed_continuous (b : Bool) : Continuous (signed b) := by
  cases b
  · exact continuous_id.neg
  · exact continuous_id

private theorem endpointGerm_continuous (c : ℝ) (g : Bool×Bool) :
    Continuous (endpointGerm c g) :=
  continuous_const.add (axis_continuous.comp (signed_continuous g.2))

private theorem criticalGerm_continuous (g : Bool×Bool) : Continuous (criticalGerm g) :=
  (Complex.continuous_ofReal.comp (signed_continuous g.1)).add
    (axis_continuous.comp (signed_continuous g.2))

private theorem small_tail_open (O : Set ℂ) (hO : IsOpen O)
    (F : ℝ→ℂ) (hF : Continuous F) (h0 : F 0∈O) :
    ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t → t < e → F t∈O := by
  obtain ⟨e,he,hsub⟩ := Metric.isOpen_iff.mp (hO.preimage hF) 0 h0
  refine ⟨e,he,fun t ht hte => hsub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact hte

private theorem signed_product_pos (b d : Bool) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < signed b x*signed d y ↔ b=d := by
  have h := mul_pos hx hy
  cases b <;> cases d <;> simp [signed,mul_neg,neg_mul,h,not_lt_of_ge h.le]

/-- The original endpoint accesses have two distinct local lifts to
the upper/lower target sides at the periodic endpoint. At the
critical point the two lifts of each target side alternate in the
four physical quadrants. Both assertions are polynomial-side
identities, not an assumed orientation of a symbolic branch. -/
theorem ninth_gate_side_transport (L : CrossLengths c a) (hc : TipParameter c)
    (g : Bool×Bool) :
    ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t → t < e →
      ((0 < (orbit (c:ℂ) 9 (endpointGerm c g t)).im ↔ g.1=g.2) ∧
       (0 < (orbit (c:ℂ) 9 (criticalGerm g t)).im ↔ g.1=g.2)) := by
  have h0E := cross_contains_terminal L hc (endpoint_landing hc g)
  have h0C : criticalGerm g 0∈cross L := by rw [critical_landing]; exact zero_in_cross L
  obtain ⟨e,he,hE⟩ := small_tail_open _ (regularRegion_open c)
    _ (endpointGerm_continuous c g) (cross_in_regularRegion L hc h0E)
  obtain ⟨d,hd,hC⟩ := small_tail_open _ (regularRegion_open c)
    _ (criticalGerm_continuous g) (cross_in_regularRegion L hc h0C)
  refine ⟨min e d,lt_min he hd,?_⟩
  intro t ht htd
  have hre := hE t ht (htd.trans_le (min_le_left _ _))
  have hrc := hC t ht (htd.trans_le (min_le_right _ _))
  constructor
  · rw [ninth_upper_side_iff c _ hre]
    change 0 < (cart (signed g.1 (P c 18)) (signed g.2 t)).re*
      (cart (signed g.1 (P c 18)) (signed g.2 t)).im ↔ g.1=g.2
    rw [cart_re,cart_im]
    exact signed_product_pos _ _ _ _ (k_pos hc) ht
  · rw [ninth_upper_side_iff c _ hrc]
    change 0 < (cart (signed g.1 t) (signed g.2 t)).re*
      (cart (signed g.1 t) (signed g.2 t)).im ↔ g.1=g.2
    rw [cart_re,cart_im]
    exact signed_product_pos _ _ _ _ ht ht

def liftedGerm (c : ℝ) (g : Bool×(Bool×Bool)) : ℝ→ℂ :=
  if g.1 then endpointGerm c g.2 else criticalGerm g.2

theorem eight_lifted_germs_injective (L : CrossLengths c a) (hc : TipParameter c) :
    Injective (liftedGerm c) := by
  intro g h he
  let t := min L.r L.s/2
  have ht : 0 < t := by
    dsimp [t]
    have h := lt_min (by linarith [L.r_lo] : 0 < L.r)
      (by linarith [L.s_lo] : 0 < L.s)
    linarith
  have hr : t < L.r := by dsimp [t]; linarith [min_le_left L.r L.s,L.r_lo]
  have hs : t < L.s := by dsimp [t]; linarith [min_le_right L.r L.s,L.s_lo]
  have H (u : Bool×(Bool×Bool)) : liftedGerm c u t∈quadrant L u.2 := by
    rcases u with ⟨b,u⟩
    cases b
    · exact critical_germ_sector L u t ht hr hs
    · exact endpoint_germ_sector L hc u t ht hs
  have hq : g.2=h.2 := by
    by_contra hn
    have hm := H g
    have hm' := H h
    rw [congrFun he t] at hm
    exact Set.disjoint_left.mp (distinct_quadrants L g.2 h.2 hn) hm hm'
  rcases g with ⟨b,g⟩
  rcases h with ⟨d,h⟩
  change g=h at hq
  subst h
  cases b <;> cases d
  · rfl
  · exact (lifted_germs_different hc g he.symm).elim
  · exact (lifted_germs_different hc g he).elim
  · rfl

theorem actual_eight_intrinsic_germs :
    Injective (liftedGerm tip) ∧
      Fintype.card (Bool×(Bool×Bool))=8 ∧
      ∀ g : Bool×Bool, ∃ e : ℝ, 0 < e ∧
        ∀ t : ℝ, 0 < t → t < e →
          ((0 < (orbit (tip:ℂ) 9 (endpointGerm tip g t)).im ↔ g.1=g.2) ∧
           (0 < (orbit (tip:ℂ) 9 (criticalGerm g t)).im ↔ g.1=g.2)) := by
  exact ⟨eight_lifted_germs_injective actualLengths tip_parameter,by decide,
    ninth_gate_side_transport actualLengths tip_parameter⟩

/-! ## Enlarging a connected terminal fiber cannot increase cut capacity -/

def radialPoint (i : Fin 4) (t : ℝ) : ℂ :=
  ![((-t:ℝ):ℂ),axis t,(t:ℂ),axis (-t)] i
def radialCoord (i : Fin 4) (z : ℂ) : ℝ :=
  ![-z.re,z.im,z.re,-z.im] i
def radialCap (L : CrossLengths c a) (i : Fin 4) : ℝ :=
  ![L.r,L.s,L.r,L.s] i

theorem radialPoint_continuous (i : Fin 4) : Continuous (radialPoint i) := by
  fin_cases i
  · exact Complex.continuous_ofReal.comp continuous_id.neg
  · exact axis_continuous
  · exact Complex.continuous_ofReal
  · exact axis_continuous.comp continuous_id.neg

theorem radialCoord_continuous (i : Fin 4) : Continuous (radialCoord i) := by
  fin_cases i
  · exact Complex.continuous_re.neg
  · exact Complex.continuous_im
  · exact Complex.continuous_re
  · exact Complex.continuous_im.neg

theorem radial_coord_point (i : Fin 4) (t : ℝ) : radialCoord i (radialPoint i t)=t := by
  fin_cases i <;> simp [radialCoord,radialPoint]

theorem radial_coord_zero (i : Fin 4) : radialCoord i 0=0 := by
  fin_cases i <;> simp [radialCoord]

theorem radial_mem_cross (L : CrossLengths c a) (i : Fin 4) (t : ℝ)
    (ht : t∈Icc 0 (radialCap L i)) : radialPoint i t∈cross L := by
  fin_cases i
  · exact Or.inl ⟨-t,⟨by have h := ht.2; change t≤L.r at h; linarith,
      by have h := ht.1; linarith [L.r_lo]⟩,rfl⟩
  · exact Or.inr ⟨t,⟨by have h := ht.1; linarith [L.s_lo],ht.2⟩,rfl⟩
  · exact Or.inl ⟨t,⟨by have h := ht.1; linarith [L.r_lo],ht.2⟩,rfl⟩
  · exact Or.inr ⟨-t,⟨by have h := ht.2; change t≤L.s at h; linarith,
      by have h := ht.1; linarith [L.s_lo]⟩,rfl⟩

theorem radial_point_unique (L : CrossLengths c a) (i : Fin 4) (z : ℂ)
    (hz : z∈cross L) (hp : 0 < radialCoord i z) :
    radialPoint i (radialCoord i z)=z := by
  rcases hz with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;>
    fin_cases i <;> simp [radialCoord,radialPoint] at hp ⊢

theorem radial_cover_nonzero (L : CrossLengths c a) (z : ℂ)
    (hz : z∈cross L) (hn : z≠0) :
    ∃ i : Fin 4, ∃ t∈Ioc 0 (radialCap L i), radialPoint i t=z := by
  rcases hz with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · have hx0 : x≠0 := fun h => hn (by simp [h])
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨0,-x,⟨by linarith,by change -x≤L.r; linarith [hx.1]⟩,by simp [radialPoint]⟩
    · exact ⟨2,x,⟨h,hx.2⟩,rfl⟩
  · have hx0 : x≠0 := fun h => hn (by simp [axis,h])
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨3,-x,⟨by linarith,by change -x≤L.s; linarith [hx.1]⟩,by simp [radialPoint]⟩
    · exact ⟨1,x,⟨h,hx.2⟩,rfl⟩

private theorem five_into_four_collision (k : Fin 5→Fin 4) :
    ∃ i j : Fin 5, i≠j ∧ k i=k j := by
  classical
  by_contra hn
  have hi : Injective k := by
    intro i j he
    by_contra hne
    exact hn ⟨i,j,hne,he⟩
  have hc := Fintype.card_le_of_injective k hi
  simpa using hc

/-- A connected terminal fiber can grow, but on this exact cross its
intersection with any radial arm is an initial interval. Thus its
complement has at most four connected arm pieces. -/
theorem connected_fiber_radial_bound
    {Y : Type*} [TopologicalSpace Y] (L : CrossLengths c a)
    (p : cross L→Y) (v : Y) (hp : Continuous p) (hs : Surjective p)
    (hf : IsPreconnected (p ⁻¹' {v}))
    (hzero : p ⟨0,zero_in_cross L⟩=v)
    (g : Fin 5→Y) (hg : ∀ i, g i≠v) :
    ∃ i j : Fin 5, i≠j ∧ g j∈connectedComponentIn ({v}ᶜ : Set Y) (g i) := by
  classical
  let F : Set (cross L) := p ⁻¹' {v}
  let coord (i : Fin 4) : cross L→ℝ := fun z => radialCoord i z.val
  let B (i : Fin 4) : Set ℝ := Ioc 0 (radialCap L i) \ (coord i '' F)
  have hF (i : Fin 4) : IsPreconnected (coord i '' F) :=
    hf.image _ ((radialCoord_continuous i).comp continuous_subtype_val).continuousOn
  have h0 (i : Fin 4) : 0∈coord i '' F :=
    ⟨⟨0,zero_in_cross L⟩,hzero,radial_coord_zero i⟩
  have hB (i : Fin 4) : IsPreconnected (B i) := by
    apply isPreconnected_iff_ordConnected.2
    constructor
    intro x hx y hy t ht
    refine ⟨⟨hx.1.1.trans_le ht.1,ht.2.trans hy.1.2⟩,?_⟩
    intro htF
    exact hx.2 ((hF i).Icc_subset (h0 i) htF ⟨hx.1.1.le,ht.1⟩)
  let A (i : Fin 4) : Set (cross L) :=
    (Subtype.val : cross L→ℂ) ⁻¹' (radialPoint i '' B i)
  have hsub (i : Fin 4) : radialPoint i '' B i⊆cross L := by
    rintro _ ⟨t,ht,rfl⟩
    exact radial_mem_cross L i t ⟨ht.1.1.le,ht.1.2⟩
  have hA (i : Fin 4) : IsPreconnected (A i) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have he : (Subtype.val : cross L→ℂ) '' A i=radialPoint i '' B i := by
      apply Subset.antisymm (image_preimage_subset _ _)
      intro z hz
      exact ⟨⟨z,hsub i hz⟩,hz,rfl⟩
    rw [he]
    exact (hB i).image _ (radialPoint_continuous i).continuousOn
  have hY (i : Fin 4) : p '' A i⊆({v}ᶜ : Set Y) := by
    rintro _ ⟨z,hz,rfl⟩ he
    obtain ⟨t,ht,htz⟩ := hz
    apply ht.2
    refine ⟨z,he,?_⟩
    change radialCoord i z.val=t
    rw [←htz,radial_coord_point]
  have hcover (z : cross L) (hz : p z≠v) : ∃ i : Fin 4, z∈A i := by
    have hn : z.val≠0 := by
      intro he
      have he' : z=⟨0,zero_in_cross L⟩ := Subtype.ext he
      exact hz (he'.symm ▸ hzero)
    obtain ⟨i,t,ht,htz⟩ := radial_cover_nonzero L z.val z.property hn
    refine ⟨i,t,⟨ht,?_⟩,htz⟩
    rintro ⟨w,hw,he⟩
    have hpos : 0 < radialCoord i w.val := by
      change radialCoord i w.val=t at he
      rw [he]
      exact ht.1
    have hww : radialPoint i t=w.val := by
      change radialCoord i w.val=t at he
      rw [←he]
      exact radial_point_unique L i w.val w.property hpos
    have hwz : w=z := Subtype.ext (hww.symm.trans htz)
    exact hz (hwz ▸ hw)
  let x : Fin 5→cross L := fun i => Classical.choose (hs (g i))
  have hx (i : Fin 5) : p (x i)=g i := Classical.choose_spec (hs (g i))
  have hchoice (i : Fin 5) : ∃ k : Fin 4, x i∈A k :=
    hcover (x i) (by rw [hx]; exact hg i)
  let k : Fin 5→Fin 4 := fun i => Classical.choose (hchoice i)
  have hk (i : Fin 5) : x i∈A (k i) := Classical.choose_spec (hchoice i)
  obtain ⟨i,j,hne,he⟩ := five_into_four_collision k
  have hi : g i∈p '' A (k i) := ⟨x i,hk i,hx i⟩
  have hj : g j∈p '' A (k i) := ⟨x j,by rw [he]; exact hk j,hx j⟩
  exact ⟨i,j,hne,((hA (k i)).image _ hp.continuousOn).subset_connectedComponentIn
    hi (hY (k i)) hj⟩

/-- A monotone quotient of the whole actual central ninth-preimage
cannot retain all eight intrinsic gates as separate flags at the
terminal atom, even if its connected fiber absorbs additional arms.
No finite graph or candidate observation is chosen as a hypothesis. -/
theorem actual_connected_fiber_eight_flag_no_go
    {Y : Type*} [TopologicalSpace Y] (p : cross actualLengths→Y)
    (v : Y) (hp : Continuous p) (hs : Surjective p)
    (hf : IsPreconnected (p ⁻¹' {v}))
    (hK : ∀ z : cross actualLengths, z.val∈planar (K tip) → p z=v)
    (g : Fin 8→Y) (hg : ∀ i, g i≠v) :
    ¬ ∀ i j : Fin 8, i≠j →
      g j∉connectedComponentIn ({v}ᶜ : Set Y) (g i) := by
  intro h
  have h0 : p ⟨0,zero_in_cross actualLengths⟩=v :=
    hK _ ⟨0,K_contains_zero tip tip_parameter,by simp⟩
  let e : Fin 5→Fin 8 := fun i => ⟨i.val,by omega⟩
  obtain ⟨i,j,hne,hm⟩ := connected_fiber_radial_bound actualLengths p v hp hs hf h0
    (g∘e) (fun i => hg (e i))
  have hne' : e i≠e j := fun he => hne (Fin.ext (congrArg (fun k : Fin 8 => k.val) he))
  exact h (e i) (e j) hne' hm



/-- The cross is forced by the four actual endpoint lifts in the
prescribed ninth preimage, even if the carrier is not stipulated to
be maximal. No other connected enlargement inside that inverse
set can change the central carrier. -/
theorem forced_cross_of_endpoints (A : Set ℂ) (hA : IsPreconnected A)
    (h0 : (0:ℂ)∈A) (hsub : A⊆preimage tip aTip 9)
    (hends : ∀ i : Fin 4, radialPoint i (radialCap actualLengths i)∈A) :
    A=cross actualLengths := by
  have hAC : A⊆cross actualLengths :=
    actual_ninth_cross ▸ (hA.subset_connectedComponentIn h0 hsub)
  apply Subset.antisymm hAC
  intro z hz
  by_cases he : z=0
  · exact he.symm ▸ h0
  obtain ⟨i,t,ht,heq⟩ := radial_cover_nonzero actualLengths z hz he
  have hc : IsPreconnected (radialCoord i '' A) :=
    hA.image _ (radialCoord_continuous i).continuousOn
  have ha : (0:ℝ)∈radialCoord i '' A := ⟨0,h0,radial_coord_zero i⟩
  have hb : radialCap actualLengths i∈radialCoord i '' A :=
    ⟨radialPoint i _,hends i,radial_coord_point i _⟩
  obtain ⟨w,hw,hew⟩ := hc.Icc_subset ha hb ⟨ht.1.le,ht.2⟩
  have hpos : 0 < radialCoord i w := hew.symm ▸ ht.1
  have huni := radial_point_unique actualLengths i w (hAC hw) hpos
  rw [hew,heq] at huni
  exact huni.symm ▸ hw

end
end LoopsTipNinePhaseCross
