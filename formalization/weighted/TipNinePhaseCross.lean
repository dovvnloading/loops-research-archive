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

end
end LoopsTipNinePhaseCross
