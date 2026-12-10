import DyadicOrbitBalls
import PersistenceDefects

/-!
# An actual finite escape wall near the period-two root

The wall and both endpoint trapping disks are checked by integer
arithmetic with universal outward-rounding soundness. No external
ray-landing or critical-basin theorem is used for this finite witness.
-/
namespace LoopsBasilicaFiniteBarrier

open Set Metric
open LoopsDyadicOrbitBalls LoopsPersistentParameterJoins
open LoopsRationalParameterGrid LoopsPersistenceDefects LoopsPersistentDiskGraph
open LoopsQuadraticTrappingEscape LoopsQuadraticTransversality

def wallRe : ℤ := -13835058055282163712

noncomputable def wallParam (y : ℝ) : ℂ := ⟨-3/4,y⟩
def mid (lo hi : ℕ) : ℕ := (lo+hi)/2
def width (lo hi : ℕ) : ℕ := max (mid lo hi-lo) (hi-mid lo hi)

theorem mid_bounds (lo hi : ℕ) (h : lo ≤ hi) :
    lo ≤ mid lo hi ∧ mid lo hi ≤ hi := by
  unfold mid
  omega

theorem wall_input_ball (lo hi : ℕ) (y : ℝ) (h : lo ≤ hi)
    (hl : (lo:ℝ)/SR ≤ y) (hh : y ≤ (hi:ℝ)/SR) :
    ‖wallParam y-point wallRe (mid lo hi:ℤ)‖ ≤ (width lo hi:ℝ)/SR := by
  obtain ⟨hmlo,hmhi⟩ := mid_bounds lo hi h
  have h₁ : mid lo hi ≤ lo+width lo hi := by
    have ht := le_max_left (mid lo hi-lo) (hi-mid lo hi)
    unfold width
    omega
  have h₂ : hi ≤ mid lo hi+width lo hi := by
    have ht := le_max_right (mid lo hi-lo) (hi-mid lo hi)
    unfold width
    omega
  have h₁' : (mid lo hi:ℝ) ≤ (lo:ℝ)+(width lo hi:ℝ) := by exact_mod_cast h₁
  have h₂' : (hi:ℝ) ≤ (mid lo hi:ℝ)+(width lo hi:ℝ) := by exact_mod_cast h₂
  have h₁d := div_le_div_of_nonneg_right h₁' SR_pos.le
  have h₂d := div_le_div_of_nonneg_right h₂' SR_pos.le
  rw [add_div] at h₁d h₂d
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hre : (wallParam y-point wallRe (mid lo hi:ℤ)).re = 0 := by
    norm_num [wallParam,point,wallRe,SR,S,Complex.sub_re]
  rw [hre,abs_zero,zero_add]
  change |y-((mid lo hi:ℤ):ℝ)/SR| ≤ (width lo hi:ℝ)/SR
  push_cast
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def bandCheck (N lo hi : ℕ) : Bool :=
  escapeFrom wallRe (mid lo hi:ℤ) (width lo hi) N zero

def wallCheck (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,lo,hi => bandCheck N lo hi
  | f+1,lo,hi =>
    if bandCheck N lo hi then true
    else wallCheck N f lo (mid lo hi) && wallCheck N f (mid lo hi) hi

theorem bandCheck_sound (N lo hi : ℕ) (y : ℝ) (h : lo ≤ hi)
    (hl : (lo:ℝ)/SR ≤ y) (hh : y ≤ (hi:ℝ)/SR)
    (hb : bandCheck N lo hi = true) :
    ∃ k ≤ N, 5 < ‖QuadraticEscape.orbit (wallParam y) k 0‖ :=
  escapeFrom_sound wallRe (mid lo hi:ℤ) (width lo hi) (wallParam y)
    (wall_input_ball lo hi y h hl hh) N zero 0 zero_encloses hb

theorem wallCheck_sound (N fuel lo hi : ℕ) (y : ℝ) (h : lo ≤ hi)
    (hl : (lo:ℝ)/SR ≤ y) (hh : y ≤ (hi:ℝ)/SR)
    (hb : wallCheck N fuel lo hi = true) :
    ∃ k ≤ N, 5 < ‖QuadraticEscape.orbit (wallParam y) k 0‖ := by
  induction fuel generalizing lo hi with
  | zero => exact bandCheck_sound N lo hi y h hl hh hb
  | succ f ih =>
    by_cases hband : bandCheck N lo hi = true
    · exact bandCheck_sound N lo hi y h hl hh hband
    · have hp : wallCheck N f lo (mid lo hi) = true ∧
          wallCheck N f (mid lo hi) hi = true := by
        simpa [wallCheck,hband] using hb
      obtain ⟨hmlo,hmhi⟩ := mid_bounds lo hi h
      by_cases hy : y ≤ (mid lo hi:ℝ)/SR
      · exact ih lo (mid lo hi) hmlo hl hy hp.1
      · exact ih (mid lo hi) hi hmhi (le_of_not_ge hy) hh hp.2

/-- Exact interval certification of a continuous wall, not a set of
sampled parameters. The recursive checker may split its input interval. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wall_certificate :
    wallCheck 54 16 (S/16) (3*S/16) = true := by decide +kernel

theorem wall_escape (y : ℝ) (hl : 1/16 ≤ y) (hh : y ≤ 3/16) :
    ∃ k ≤ 54, 5 < ‖QuadraticEscape.orbit (wallParam y) k 0‖ := by
  apply wallCheck_sound 54 16 (S/16) (3*S/16) y (by decide)
  · norm_num [SR,S]
    exact hl
  · norm_num [SR,S]
    exact hh
  · exact wall_certificate

theorem wall_absent_stage (y : ℝ) (hl : 1/16 ≤ y) (hh : y ≤ 3/16) :
    wallParam y ∉ stage 54 := by
  obtain ⟨k,hk,he⟩ := wall_escape y hl hh
  intro h
  exact (not_lt_of_ge (((stage_iff 54 (wallParam y)).mp h).2 k hk)) he

/-- Quadratic displacement about an arbitrary approximate center. -/
theorem displacement_bound (c w z : ℂ) (U R : ℝ) (hU : 0 ≤ U)
    (hR : 0 ≤ R) (hw : ‖w‖ ≤ U) (hz : ‖z-w‖ ≤ R) :
    ‖(z^2+c)-(w^2+c)‖ ≤ (2*U+R)*R := by
  have hsum : ‖z+w‖ ≤ 2*U+R := by
    have htr : ‖z+w‖ ≤ ‖z-w‖+‖w+w‖ := by
      rw [show z+w=(z-w)+(w+w) by abel]
      exact norm_add_le _ _
    linarith [norm_add_le w w]
  rw [show (z^2+c)-(w^2+c)=(z-w)*(z+w) by ring,norm_mul]
  calc
    _ ≤ R*(2*U+R) := mul_le_mul hz hsum (norm_nonneg _) hR
    _ = _ := by ring

theorem trap_one (c w : ℂ) (U R E : ℝ)
    (hU : 0 ≤ U) (hR : 0 ≤ R) (hw : ‖w‖ ≤ U)
    (he : ‖w^2+c-w‖ ≤ E) (htrap : E+(2*U+R)*R ≤ R) :
    ∀ z : ℂ, ‖z-w‖ ≤ R → ‖QuadraticEscape.orbit c 1 z-w‖ ≤ R := by
  intro z hz
  change ‖z^2+c-w‖ ≤ R
  rw [show z^2+c-w=((z^2+c)-(w^2+c))+(w^2+c-w) by ring]
  exact (norm_add_le _ _).trans
    ((add_le_add (displacement_bound c w z U R hU hR hw hz) he).trans
      (by linarith))

theorem trap_two (c w : ℂ) (U V R E : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (hw : ‖w‖ ≤ U) (hv : ‖w^2+c‖ ≤ V)
    (he : ‖(w^2+c)^2+c-w‖ ≤ E)
    (htrap : E+(2*V+(2*U+R)*R)*((2*U+R)*R) ≤ R) :
    ∀ z : ℂ, ‖z-w‖ ≤ R → ‖QuadraticEscape.orbit c 2 z-w‖ ≤ R := by
  intro z hz
  have h1 := displacement_bound c w z U R hU hR hw hz
  have hD : 0 ≤ (2*U+R)*R := by positivity
  have h2 := displacement_bound c (w^2+c) (z^2+c) V ((2*U+R)*R)
    hV hD hv h1
  change ‖(z^2+c)^2+c-w‖ ≤ R
  rw [show (z^2+c)^2+c-w=
    (((z^2+c)^2+c)-((w^2+c)^2+c))+((w^2+c)^2+c-w) by ring]
  exact (norm_add_le _ _).trans ((add_le_add h2 he).trans (by linarith))

/-- A critical orbit which enters a verified positive-return trap belongs
to the actual bounded critical-orbit parameter set. -/
theorem trapped_parameter (c w : ℂ) (R : ℝ) (n p : ℕ) (hp : 0 < p)
    (hentry : ‖QuadraticEscape.orbit c n 0-w‖ ≤ R)
    (htrap : ∀ z : ℂ, ‖z-w‖ ≤ R → ‖QuadraticEscape.orbit c p z-w‖ ≤ R) :
    c ∈ parameterSet := by
  let z := QuadraticEscape.orbit c n 0
  have hdist : ∀ k : ℕ, ‖returnOrbit c z (p*k)-w‖ ≤ R := by
    intro k
    induction k with
    | zero => simpa only [Nat.mul_zero,returnOrbit] using hentry
    | succ k ih =>
      rw [Nat.mul_succ,returnOrbit_add_steps,← escapeOrbit_eq_returnOrbit]
      exact htrap _ ih
  have hbound : ∀ k : ℕ, ‖returnOrbit c z (p*k)‖ ≤ ‖w‖+R := by
    intro k
    have htr : ‖returnOrbit c z (p*k)‖ ≤
        ‖returnOrbit c z (p*k)-w‖+‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (returnOrbit c z (p*k)-w) w
    linarith [hdist k]
  have hz := escape_zero_of_bounded_return_subsequence c z p hp (‖w‖+R) hbound
  have he := QuadraticEscape.escape_iterate c 0 n
  change QuadraticEscape.escape c (QuadraticEscape.orbit c n 0) = 0 at hz
  rw [hz] at he
  have hc : QuadraticEscape.escape c 0 = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  exact (QuadraticEscape.escape_zero_iff_bounded c 0).mp hc

def aRe : ℤ := -13546827679130451968
def bRe : ℤ := -14555633995661443072
def yIm : ℤ := 2305843009213693952
def waRe : ℤ := -9115395144915353600
def waIm : ℤ := 1159709795175890944
def wbRe : ℤ := -3844890702320238592
def wbIm : ℤ := -3954210605031751680

noncomputable def a : ℂ := point aRe yIm
noncomputable def b : ℂ := point bRe yIm
noncomputable def wa : ℂ := point waRe waIm
noncomputable def wb : ℂ := point wbRe wbIm

theorem a_coordinates : a.re = -47/64 ∧ a.im = 1/8 := by
  norm_num [a,point,aRe,yIm,SR,S]

theorem b_coordinates : b.re = -101/128 ∧ b.im = 1/8 := by
  norm_num [b,point,bRe,yIm,SR,S]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem a_entry_check : hit (trace aRe yIm 0 1312) waRe waIm (S/512) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem b_entry_check : hit (trace bRe yIm 0 366) wbRe wbIm (S/256) := by
  decide +kernel

theorem norm_le_of_coordinates (z : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : z.re^2+z.im^2 ≤ R^2) : ‖z‖ ≤ R := by
  apply (sq_le_sq₀ (norm_nonneg _) hR).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [h]

theorem a_mem_parameter : a ∈ parameterSet := by
  have ht := trace_sound aRe yIm 0 a (by simp [a]) 1312
  have he := hit_sound _ _ waRe waIm (S/512) ht a_entry_check
  apply trapped_parameter a wa (1/512) 1312 1 (by decide)
  · norm_num [wa,SR,S] at he ⊢
    exact he
  · apply trap_one a wa (49813/100000) (1/512) (1/100000000000)
      (by norm_num) (by norm_num)
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wa,point,waRe,waIm,SR,S]
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wa,a,point,waRe,waIm,aRe,yIm,SR,S,pow_two,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im]
    · norm_num

theorem b_mem_parameter : b ∈ parameterSet := by
  have ht := trace_sound bRe yIm 0 b (by simp [b]) 366
  have he := hit_sound _ _ wbRe wbIm (S/256) ht b_entry_check
  apply trapped_parameter b wb (1/256) 366 2 (by decide)
  · norm_num [wb,SR,S] at he ⊢
    exact he
  · apply trap_two b wb (74747/250000) (820079/1000000) (1/256)
      (1/100000000000) (by norm_num) (by norm_num) (by norm_num)
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wb,point,wbRe,wbIm,SR,S]
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wb,b,point,wbRe,wbIm,bRe,yIm,SR,S,pow_two,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wb,b,point,wbRe,wbIm,bRe,yIm,SR,S,pow_two,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im]
    · norm_num

theorem pair_gap : dist a b = 7/128 := by
  have h : a-b = ((7/128:ℝ):ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re,a_coordinates.1,b_coordinates.1,Complex.ofReal_re]
      norm_num
    · rw [Complex.sub_im,a_coordinates.2,b_coordinates.2,Complex.ofReal_im]
      norm_num
  rw [dist_eq_norm,h,Complex.norm_real,Real.norm_eq_abs]
  norm_num

/-- The two actual bounded parameters are separated in the clipped
54-step carrier by the entire verified vertical escape wall. -/
theorem stage54_obstruction : ¬ JoinWithin (stage 54) (1/16) a b := by
  intro h
  have ha : a ∈ stage 54 := by
    have hm := a_mem_parameter
    rw [← stage_limit] at hm
    exact mem_iInter.mp hm 54
  let C := connectedComponentIn (stage 54 ∩ closedBall a (1/16)) a
  let U : Set ℂ := {z | -3/4 < z.re}
  let V : Set ℂ := {z | z.re < -3/4}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hcov : C ⊆ U ∪ V := by
    intro z hz
    have hsub := connectedComponentIn_subset _ _ hz
    by_cases h1 : -3/4 < z.re
    · exact Or.inl h1
    · by_cases h2 : z.re < -3/4
      · exact Or.inr h2
      · exfalso
        have hre : z.re = -3/4 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
        have hi : |z.im-1/8| ≤ 1/16 := by
          have hh := Complex.abs_im_le_norm (z-a)
          rw [Complex.sub_im,a_coordinates.2] at hh
          have hh' : ‖z-a‖ ≤ 1/16 := by simpa only [mem_closedBall,dist_eq_norm] using hsub.2
          exact hh.trans hh'
        have hy : 1/16 ≤ z.im ∧ z.im ≤ 3/16 := by
          obtain ⟨hlo,hhi⟩ := abs_le.mp hi
          constructor <;> linarith
        have he : z = wallParam z.im := by
          apply Complex.ext
          · exact hre
          · rfl
        have hm := hsub.1
        rw [he] at hm
        exact wall_absent_stage z.im hy.1 hy.2 hm
  have haC : a ∈ C := mem_connectedComponentIn ⟨ha,mem_closedBall_self (by norm_num)⟩
  have haU : a ∈ U := by change -3/4 < a.re; rw [a_coordinates.1]; norm_num
  have hbV : b ∈ V := by change b.re < -3/4; rw [b_coordinates.1]; norm_num
  obtain ⟨z,_,hzU,hzV⟩ := hC U V hU hV hcov ⟨a,haC,haU⟩ ⟨b,h,hbV⟩
  change -3/4 < z.re at hzU
  change z.re < -3/4 at hzV
  linarith

/-- The obstruction survives every endpoint clock, including clocks
arbitrarily far beyond the finite separating carrier. -/
theorem stage54_failure_all_endpoint_clocks (m : ℕ) (δ : ℝ) (hd : 7/128 < δ) :
    ¬ StageTest stage (1/16) δ 54 m := by
  intro h
  have ha := a_mem_parameter
  have hb := b_mem_parameter
  rw [← stage_limit] at ha hb
  exact stage54_obstruction
    (h a (mem_iInter.mp ha m) b (mem_iInter.mp hb m) (by rwa [pair_gap]))

theorem actual_parameter_obstruction (δ : ℝ) (hd : 7/128 < δ) :
    ¬ GoodAt parameterSet (1/16) δ := by
  intro h
  have hj := h a a_mem_parameter b b_mem_parameter (by rwa [pair_gap])
  apply stage54_obstruction
  apply connectedComponentIn_mono a ?_ hj
  intro z hz
  have hm := hz.1
  rw [← stage_limit] at hm
  exact ⟨mem_iInter.mp hm 54,hz.2⟩

/-- The finite wall persists through all later continuous carrier clocks. -/
theorem stage_failure_all_later_clocks (n m : ℕ) (hn : 54 ≤ n)
    (δ : ℝ) (hd : 7/128 < δ) : ¬ StageTest stage (1/16) δ n m := by
  intro h
  exact stage54_failure_all_endpoint_clocks m δ hd
    (stageTest_mono stage stage_antitone le_rfl le_rfl hn le_rfl h)

/-- A finite physical wall gives an explicit finite-graph bound, not
merely a nonconstructive sufficiently-late carrier clock. -/
theorem wall_forces_grid_failure (n m : ℕ) (hn : 54 ≤ n)
    (r δ : ℝ) (hr : r+mesh n+mesh m ≤ 1/16)
    (hd : 7/128+2*mesh m < δ) : ¬ GridTest rationalGrid r δ n m := by
  intro h
  have ha_m := interior_subset (rationalGrid_padding m a_mem_parameter)
  have hb_m := interior_subset (rationalGrid_padding m b_mem_parameter)
  have ha_n := interior_subset (rationalGrid_padding n a_mem_parameter)
  have hb_n := interior_subset (rationalGrid_padding n b_mem_parameter)
  obtain ⟨x,hx,hax⟩ := (mem_carrier_iff rationalGrid m a).mp ha_m
  obtain ⟨y,hy,hby⟩ := (mem_carrier_iff rationalGrid m b).mp hb_m
  obtain ⟨u,hu,hau⟩ := (mem_carrier_iff rationalGrid n a).mp ha_n
  obtain ⟨v,hv,hbv⟩ := (mem_carrier_iff rationalGrid n b).mp hb_n
  have h1 : dist a x ≤ mesh m := hax
  have h2 : dist b y ≤ mesh m := hby
  have hxy : dist x y < δ := by
    have ht := dist_triangle x a y
    rw [dist_comm x a] at ht
    linarith [dist_triangle a b y,pair_gap]
  have hreach := h x hx y hy hxy u hu v hv ⟨a,hau,hax⟩ ⟨b,hbv,hby⟩
  have hj := localReach_join rationalGrid n x r hreach hau hbv
  apply stage54_obstruction
  apply connectedComponentIn_mono a ?_ hj
  intro z hz
  have hs := localCarrier_subset rationalGrid n x r hz
  refine ⟨stage_antitone hn (rationalGrid_upper n hs.1),?_⟩
  have hzx : dist z x ≤ r+mesh n := hs.2
  change dist z a ≤ 1/16
  linarith [dist_triangle_right z a x]

theorem late_mesh_bound (n : ℕ) (hn : 54 ≤ n) : mesh n ≤ 1/2048 := by
  have h := mesh_error n 2 (by omega)
  norm_num at h
  linarith

/-- Every sufficiently deep clock pair starting at 54 fails at these
explicit rational radii. At the same time the endpoint tolerance plus
both meshes fits inside the carrier radius: no clipping explanation. -/
theorem explicit_graph_failure (n m : ℕ) (hn : 54 ≤ n) (hm : n ≤ m) :
    ¬ GridTest rationalGrid (15/256) (29/512) n m ∧
      (29/512:ℝ)+mesh n+mesh m ≤ 15/256 := by
  have h₁ := late_mesh_bound n hn
  have h₂ := late_mesh_bound m (hn.trans hm)
  exact ⟨wall_forces_grid_failure n m hn _ _ (by linarith) (by linarith),
    by linarith⟩

/-- An exact threshold witness exists below the explicit squared bound
for every such pair of clocks, without enumerating the enormous graph. -/
theorem explicit_squared_defect (n m : ℕ) (hn : 54 ≤ n) (hm : n ≤ m) :
    ∃ s ∈ badSquared rationalGrid n m (15/256), s < (29/512:ℝ)^2 := by
  by_contra h
  push_neg at h
  exact (explicit_graph_failure n m hn hm).1
    ((gridTest_iff_squared_spectrum rationalGrid n m (15/256) (29/512)
      (by norm_num)).mpr h)

end LoopsBasilicaFiniteBarrier
