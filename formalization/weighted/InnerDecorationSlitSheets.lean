import RealDecorationMarkedCollar

/-!
# The inner period-three decoration: six-root inverse sheets

Actual f^6 is inverted by two selected six-square-root chains.
The interval calculation is uniform in the real parameter window.
The source-identified native inner puzzle and holomorphic principal
square-root domains are realized in the written proof at the 3/9 tip.
The full nine-phase exclusion keeps the physical f-clock distinct
from the stage clock G=f^3.
-/

namespace InnerDecorationSlitSheets

open Set QuadraticEscape RealDecorationSlitCertificate

theorem positive_root_enclosure (x l u : ℝ)
    (hx : 0 ≤ x) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlo : l^2 ≤ x^2) (hhi : x^2 ≤ u^2) : l ≤ x ∧ x ≤ u := by
  constructor
  · by_contra hn
    have hlt : x < l := lt_of_not_ge hn
    have hp := mul_pos (sub_pos.mpr hlt) (show 0 < l+x by linarith)
    nlinarith only [hp,hlo]
  · exact (abs_le.mp (abs_bound_of_square x u hu hhi)).2

/-- Positive real first and second selected roots on the whole
symmetric slit interval. The first lies below G(0), the second lies
strictly inside the slit interval. -/
theorem six_root_slit_bounds
    (a y t u v T U V : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : -1/8 ≤ y ∧ y ≤ 1/8)
    (ht : 0 ≤ t ∧ t^2 = a+y) (hu : 0 ≤ u ∧ u^2 = a+t)
    (hv : 0 ≤ v ∧ v^2 = a-u) (hT : 0 ≤ T ∧ T^2 = a+v)
    (hU : 0 ≤ U ∧ U^2 = a+T) (hV : 0 ≤ V ∧ V^2 = a-U) :
    7918/100000 ≤ v ∧ v ≤ 18139/100000 ∧
    2428/100000 ≤ V ∧ V ≤ 10541/100000 := by
  have b1 := positive_root_enclosure t (128899/100000) (138261/100000)
    ht.1 (by norm_num) (by norm_num)
    (by linarith only [ht.2,ha.1,hy.1])
    (by linarith only [ht.2,ha.2,hy.2])
  have b2 := positive_root_enclosure u (175370/100000) (178023/100000)
    hu.1 (by norm_num) (by norm_num)
    (by linarith only [hu.2,ha.1,b1.1])
    (by linarith only [hu.2,ha.2,b1.2])
  have b3 := positive_root_enclosure v (7918/100000) (18139/100000)
    hv.1 (by norm_num) (by norm_num)
    (by linarith only [hv.2,ha.1,b2.2])
    (by linarith only [hv.2,ha.2,b2.1])
  have b4 := positive_root_enclosure T (136589/100000) (140286/100000)
    hT.1 (by norm_num) (by norm_num)
    (by linarith only [hT.2,ha.1,b3.1])
    (by linarith only [hT.2,ha.2,b3.2])
  have b5 := positive_root_enclosure U (177549/100000) (178591/100000)
    hU.1 (by norm_num) (by norm_num)
    (by linarith only [hU.2,ha.1,b4.1])
    (by linarith only [hU.2,ha.2,b4.2])
  have b6 := positive_root_enclosure V (2428/100000) (10541/100000)
    hV.1 (by norm_num) (by norm_num)
    (by linarith only [hV.2,ha.1,b5.2])
    (by linarith only [hV.2,ha.2,b5.1])
  exact ⟨b3.1,b3.2,b6.1,b6.2⟩

theorem inner_derivative_slab_one
    (a y t u v T U V : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : -1/10 ≤ y ∧ y ≤ -1/20)
    (ht : 0 ≤ t ∧ t^2 = a+y) (hu : 0 ≤ u ∧ u^2 = a+t)
    (hv : 0 ≤ v ∧ v^2 = a-u) (hT : 0 ≤ T ∧ T^2 = a+v)
    (hU : 0 ≤ U ∧ U^2 = a+T) (hV : 0 ≤ V ∧ V^2 = a-U) :
    (25/12:ℝ) ≤ 64*(t*u*v*T*U*V) := by
  have b1 := positive_root_enclosure t (129865/100000) (131781/100000)
    ht.1 (by norm_num) (by norm_num)
    (by linarith only [ht.2,ha.1,hy.1])
    (by linarith only [ht.2,ha.2,hy.2])
  have b2 := positive_root_enclosure u (175645/100000) (176194/100000)
    hu.1 (by norm_num) (by norm_num)
    (by linarith only [hu.2,ha.1,b1.1])
    (by linarith only [hu.2,ha.2,b1.2])
  have b3 := positive_root_enclosure v (15671/100000) (17364/100000)
    hv.1 (by norm_num) (by norm_num)
    (by linarith only [hv.2,ha.1,b2.2])
    (by linarith only [hv.2,ha.2,b2.1])
  have b4 := positive_root_enclosure T (139399/100000) (140009/100000)
    hT.1 (by norm_num) (by norm_num)
    (by linarith only [hT.2,ha.1,b3.1])
    (by linarith only [hT.2,ha.2,b3.2])
  have b5 := positive_root_enclosure U (178339/100000) (178514/100000)
    hU.1 (by norm_num) (by norm_num)
    (by linarith only [hU.2,ha.1,b4.1])
    (by linarith only [hU.2,ha.2,b4.2])
  have b6 := positive_root_enclosure V (3687/100000) (5666/100000)
    hV.1 (by norm_num) (by norm_num)
    (by linarith only [hV.2,ha.1,b5.2])
    (by linarith only [hV.2,ha.2,b5.1])
  have p1 := mul_le_mul b1.1 b2.1
    (by norm_num : 0 ≤ (175645/100000:ℝ)) (ht.1)
  have p2 := mul_le_mul p1 b3.1
    (by norm_num : 0 ≤ (15671/100000:ℝ)) (mul_nonneg (ht.1) (hu.1))
  have p3 := mul_le_mul p2 b4.1
    (by norm_num : 0 ≤ (139399/100000:ℝ)) (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1))
  have p4 := mul_le_mul p3 b5.1
    (by norm_num : 0 ≤ (178339/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1))
  have p5 := mul_le_mul p4 b6.1
    (by norm_num : 0 ≤ (3687/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1)) (hU.1))
  calc
    (25/12:ℝ) ≤ 64*((129865/100000)*(175645/100000)*(15671/100000)*(139399/100000)*(178339/100000)*(3687/100000)) := by norm_num
    _ ≤ 64*(t*u*v*T*U*V) := mul_le_mul_of_nonneg_left p5 (by norm_num)

theorem inner_derivative_slab_two
    (a y t u v T U V : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : -1/20 ≤ y ∧ y ≤ 0)
    (ht : 0 ≤ t ∧ t^2 = a+y) (hu : 0 ≤ u ∧ u^2 = a+t)
    (hv : 0 ≤ v ∧ v^2 = a-u) (hT : 0 ≤ T ∧ T^2 = a+v)
    (hU : 0 ≤ U ∧ U^2 = a+T) (hV : 0 ≤ V ∧ V^2 = a-U) :
    (25/12:ℝ) ≤ 64*(t*u*v*T*U*V) := by
  have b1 := positive_root_enclosure t (131776/100000) (133664/100000)
    ht.1 (by norm_num) (by norm_num)
    (by linarith only [ht.2,ha.1,hy.1])
    (by linarith only [ht.2,ha.2,hy.2])
  have b2 := positive_root_enclosure u (176189/100000) (176727/100000)
    hu.1 (by norm_num) (by norm_num)
    (by linarith only [hu.2,ha.1,b1.1])
    (by linarith only [hu.2,ha.2,b1.2])
  have b3 := positive_root_enclosure v (13867/100000) (15720/100000)
    hv.1 (by norm_num) (by norm_num)
    (by linarith only [hv.2,ha.1,b2.2])
    (by linarith only [hv.2,ha.2,b2.1])
  have b4 := positive_root_enclosure T (138750/100000) (139421/100000)
    hT.1 (by norm_num) (by norm_num)
    (by linarith only [hT.2,ha.1,b3.1])
    (by linarith only [hT.2,ha.2,b3.2])
  have b5 := positive_root_enclosure U (178157/100000) (178349/100000)
    hU.1 (by norm_num) (by norm_num)
    (by linarith only [hU.2,ha.1,b4.1])
    (by linarith only [hU.2,ha.2,b4.2])
  have b6 := positive_root_enclosure V (5486/100000) (7093/100000)
    hV.1 (by norm_num) (by norm_num)
    (by linarith only [hV.2,ha.1,b5.2])
    (by linarith only [hV.2,ha.2,b5.1])
  have p1 := mul_le_mul b1.1 b2.1
    (by norm_num : 0 ≤ (176189/100000:ℝ)) (ht.1)
  have p2 := mul_le_mul p1 b3.1
    (by norm_num : 0 ≤ (13867/100000:ℝ)) (mul_nonneg (ht.1) (hu.1))
  have p3 := mul_le_mul p2 b4.1
    (by norm_num : 0 ≤ (138750/100000:ℝ)) (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1))
  have p4 := mul_le_mul p3 b5.1
    (by norm_num : 0 ≤ (178157/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1))
  have p5 := mul_le_mul p4 b6.1
    (by norm_num : 0 ≤ (5486/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1)) (hU.1))
  calc
    (25/12:ℝ) ≤ 64*((131776/100000)*(176189/100000)*(13867/100000)*(138750/100000)*(178157/100000)*(5486/100000)) := by norm_num
    _ ≤ 64*(t*u*v*T*U*V) := mul_le_mul_of_nonneg_left p5 (by norm_num)

theorem inner_derivative_slab_three
    (a y t u v T U V : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : 0 ≤ y ∧ y ≤ 1/20)
    (ht : 0 ≤ t ∧ t^2 = a+y) (hu : 0 ≤ u ∧ u^2 = a+t)
    (hv : 0 ≤ v ∧ v^2 = a-u) (hT : 0 ≤ T ∧ T^2 = a+v)
    (hU : 0 ≤ U ∧ U^2 = a+T) (hV : 0 ≤ V ∧ V^2 = a-U) :
    (25/12:ℝ) ≤ 64*(t*u*v*T*U*V) := by
  have b1 := positive_root_enclosure t (133660/100000) (135522/100000)
    ht.1 (by norm_num) (by norm_num)
    (by linarith only [ht.2,ha.1,hy.1])
    (by linarith only [ht.2,ha.2,hy.2])
  have b2 := positive_root_enclosure u (176722/100000) (177252/100000)
    hu.1 (by norm_num) (by norm_num)
    (by linarith only [hu.2,ha.1,b1.1])
    (by linarith only [hu.2,ha.2,b1.2])
  have b3 := positive_root_enclosure v (11823/100000) (13922/100000)
    hv.1 (by norm_num) (by norm_num)
    (by linarith only [hv.2,ha.1,b2.2])
    (by linarith only [hv.2,ha.2,b2.1])
  have b4 := positive_root_enclosure T (138011/100000) (138774/100000)
    hT.1 (by norm_num) (by norm_num)
    (by linarith only [hT.2,ha.1,b3.1])
    (by linarith only [hT.2,ha.2,b3.2])
  have b5 := positive_root_enclosure U (177949/100000) (178167/100000)
    hU.1 (by norm_num) (by norm_num)
    (by linarith only [hU.2,ha.1,b4.1])
    (by linarith only [hU.2,ha.2,b4.2])
  have b6 := positive_root_enclosure V (6949/100000) (8433/100000)
    hV.1 (by norm_num) (by norm_num)
    (by linarith only [hV.2,ha.1,b5.2])
    (by linarith only [hV.2,ha.2,b5.1])
  have p1 := mul_le_mul b1.1 b2.1
    (by norm_num : 0 ≤ (176722/100000:ℝ)) (ht.1)
  have p2 := mul_le_mul p1 b3.1
    (by norm_num : 0 ≤ (11823/100000:ℝ)) (mul_nonneg (ht.1) (hu.1))
  have p3 := mul_le_mul p2 b4.1
    (by norm_num : 0 ≤ (138011/100000:ℝ)) (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1))
  have p4 := mul_le_mul p3 b5.1
    (by norm_num : 0 ≤ (177949/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1))
  have p5 := mul_le_mul p4 b6.1
    (by norm_num : 0 ≤ (6949/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1)) (hU.1))
  calc
    (25/12:ℝ) ≤ 64*((133660/100000)*(176722/100000)*(11823/100000)*(138011/100000)*(177949/100000)*(6949/100000)) := by norm_num
    _ ≤ 64*(t*u*v*T*U*V) := mul_le_mul_of_nonneg_left p5 (by norm_num)

theorem inner_derivative_slab_four
    (a y t u v T U V : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : 1/20 ≤ y ∧ y ≤ 1/10)
    (ht : 0 ≤ t ∧ t^2 = a+y) (hu : 0 ≤ u ∧ u^2 = a+t)
    (hv : 0 ≤ v ∧ v^2 = a-u) (hT : 0 ≤ T ∧ T^2 = a+v)
    (hU : 0 ≤ U ∧ U^2 = a+T) (hV : 0 ≤ V ∧ V^2 = a-U) :
    (25/12:ℝ) ≤ 64*(t*u*v*T*U*V) := by
  have b1 := positive_root_enclosure t (135517/100000) (137354/100000)
    ht.1 (by norm_num) (by norm_num)
    (by linarith only [ht.2,ha.1,hy.1])
    (by linarith only [ht.2,ha.2,hy.2])
  have b2 := positive_root_enclosure u (177247/100000) (177768/100000)
    hu.1 (by norm_num) (by norm_num)
    (by linarith only [hu.2,ha.1,b1.1])
    (by linarith only [hu.2,ha.2,b1.2])
  have b3 := positive_root_enclosure v (9391/100000) (11887/100000)
    hv.1 (by norm_num) (by norm_num)
    (by linarith only [hv.2,ha.1,b2.2])
    (by linarith only [hv.2,ha.2,b2.1])
  have b4 := positive_root_enclosure T (137128/100000) (138039/100000)
    hT.1 (by norm_num) (by norm_num)
    (by linarith only [hT.2,ha.1,b3.1])
    (by linarith only [hT.2,ha.2,b3.2])
  have b5 := positive_root_enclosure U (177701/100000) (177961/100000)
    hU.1 (by norm_num) (by norm_num)
    (by linarith only [hU.2,ha.1,b4.1])
    (by linarith only [hU.2,ha.2,b4.2])
  have b6 := positive_root_enclosure V (8300/100000) (9793/100000)
    hV.1 (by norm_num) (by norm_num)
    (by linarith only [hV.2,ha.1,b5.2])
    (by linarith only [hV.2,ha.2,b5.1])
  have p1 := mul_le_mul b1.1 b2.1
    (by norm_num : 0 ≤ (177247/100000:ℝ)) (ht.1)
  have p2 := mul_le_mul p1 b3.1
    (by norm_num : 0 ≤ (9391/100000:ℝ)) (mul_nonneg (ht.1) (hu.1))
  have p3 := mul_le_mul p2 b4.1
    (by norm_num : 0 ≤ (137128/100000:ℝ)) (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1))
  have p4 := mul_le_mul p3 b5.1
    (by norm_num : 0 ≤ (177701/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1))
  have p5 := mul_le_mul p4 b6.1
    (by norm_num : 0 ≤ (8300/100000:ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht.1) (hu.1)) (hv.1)) (hT.1)) (hU.1))
  calc
    (25/12:ℝ) ≤ 64*((135517/100000)*(177247/100000)*(9391/100000)*(137128/100000)*(177701/100000)*(8300/100000)) := by norm_num
    _ ≤ 64*(t*u*v*T*U*V) := mul_le_mul_of_nonneg_left p5 (by norm_num)

/-- The product bound is checked on four closed rational slabs,
covering the entire actual inner real spine. -/
theorem inner_real_derivative_denominator
    (a y t u v T U V : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : -1/10 ≤ y ∧ y ≤ 1/10)
    (ht : 0 ≤ t ∧ t^2 = a+y) (hu : 0 ≤ u ∧ u^2 = a+t)
    (hv : 0 ≤ v ∧ v^2 = a-u) (hT : 0 ≤ T ∧ T^2 = a+v)
    (hU : 0 ≤ U ∧ U^2 = a+T) (hV : 0 ≤ V ∧ V^2 = a-U) :
    (25/12:ℝ) ≤ 64*(t*u*v*T*U*V) := by
  by_cases h1 : y ≤ -1/20
  · exact inner_derivative_slab_one a y t u v T U V ha ⟨hy.1,h1⟩
      ht hu hv hT hU hV
  · by_cases h2 : y ≤ 0
    · exact inner_derivative_slab_two a y t u v T U V ha
        ⟨le_of_lt (lt_of_not_ge h1),h2⟩ ht hu hv hT hU hV
    · by_cases h3 : y ≤ 1/20
      · exact inner_derivative_slab_three a y t u v T U V ha
          ⟨le_of_lt (lt_of_not_ge h2),h3⟩ ht hu hv hT hU hV
      · exact inner_derivative_slab_four a y t u v T U V ha
          ⟨le_of_lt (lt_of_not_ge h3),hy.2⟩ ht hu hv hT hU hV

theorem inner_real_inverse_rate
    (a y t u v T U V : ℝ)
    (ha : 17865/10000 ≤ a ∧ a ≤ 17866/10000)
    (hy : -1/10 ≤ y ∧ y ≤ 1/10)
    (ht : 0 ≤ t ∧ t^2 = a+y) (hu : 0 ≤ u ∧ u^2 = a+t)
    (hv : 0 ≤ v ∧ v^2 = a-u) (hT : 0 ≤ T ∧ T^2 = a+v)
    (hU : 0 ≤ U ∧ U^2 = a+T) (hV : 0 ≤ V ∧ V^2 = a-U) :
    1/(64*(t*u*v*T*U*V)) ≤ (12/25:ℝ) := by
  have h := inner_real_derivative_denominator a y t u v T U V ha hy ht hu hv hT hU hV
  have hp : 0 < 64*(t*u*v*T*U*V) := by linarith
  apply (div_le_iff₀ hp).2
  linarith only [h]

/-- Actual three-step inverse identities; the outer sign is not
fixed by this algebraic statement, only by the selected sheet. -/
theorem three_root_inverse (a y t u z : ℂ)
    (ht : t^2 = a+y) (hu : u^2 = a+t) (hz : z^2 = a-u) :
    orbit (-a) 1 z = -u ∧ orbit (-a) 2 z = t ∧ orbit (-a) 3 z = y := by
  have h1 : orbit (-a) 1 z = -u := by
    change z^2 + (-a) = -u
    rw [hz] <;> ring
  have h2 : orbit (-a) 2 z = t := by
    change (orbit (-a) 1 z)^2 + (-a) = t
    rw [h1,neg_sq,hu] <;> ring
  have h3 : orbit (-a) 3 z = y := by
    change (orbit (-a) 2 z)^2 + (-a) = y
    rw [h2,ht] <;> ring
  exact ⟨h1,h2,h3⟩

theorem six_root_inverse (a y t u v T U z : ℂ)
    (ht : t^2 = a+y) (hu : u^2 = a+t) (hv : v^2 = a-u)
    (hT : T^2 = a+v) (hU : U^2 = a+T) (hz : z^2 = a-U) :
    orbit (-a) 3 z = v ∧ orbit (-a) 6 z = y := by
  have h1 := (three_root_inverse a y t u v ht hu hv).2.2
  have h2 := (three_root_inverse a v T U z hT hU hz).2.2
  refine ⟨h2,?_⟩
  calc
    orbit (-a) 6 z = orbit (-a) 3 (orbit (-a) 3 z) :=
      LoopsSaturatedTelescope.quadratic_orbit_add (-a) 3 3 z
    _ = y := by rw [h2,h1]

/-- A bound for the complex orbit displacement, using the exact
quadratic identity rather than interval sampling in the plane. -/
theorem complex_orbit_deviation_step (c z : ℂ) (n : ℕ) (M D : ℝ)
    (hM : ‖orbit c n 0‖ ≤ M)
    (hD : ‖orbit c n z - orbit c n 0‖ ≤ D) :
    ‖orbit c (n+1) z - orbit c (n+1) 0‖ ≤ 2*M*D+D^2 := by
  let d := orbit c n z - orbit c n 0
  have hd : ‖d‖ ≤ D := hD
  have hp := mul_le_mul hM hd (norm_nonneg d) ((norm_nonneg _).trans hM)
  have hs := pow_le_pow_left₀ (norm_nonneg d) hd 2
  have he : orbit c (n+1) z - orbit c (n+1) 0 = 2*orbit c n 0*d+d^2 := by
    dsimp [d]
    change (orbit c n z)^2+c-((orbit c n 0)^2+c) = _
    ring
  rw [he]
  calc
    ‖2*orbit c n 0*d+d^2‖ ≤ ‖2*orbit c n 0*d‖+‖d^2‖ := norm_add_le _ _
    _ = 2*‖orbit c n 0‖*‖d‖+‖d‖^2 := by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_two]
    _ ≤ 2*M*D+D^2 := by nlinarith only [hp,hs]

/-- Whole complex phase images of the source-certified inner
radius 27/1024 have explicit displacement bounds. -/
theorem inner_complex_phase_disks (c : ℝ) (z : ℂ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hz : ‖z‖ ≤ 27/1024) :
    ‖orbit (c:ℂ) 3 z - (iter c 3 0:ℂ)‖ ≤ 71/10000 ∧
    ‖orbit (c:ℂ) 6 z - (iter c 6 0:ℂ)‖ ≤ 1/40 := by
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := first_six c hc
  have hcast (n : ℕ) : orbit (c:ℂ) n 0 = (iter c n 0:ℂ) := by
    simpa using iter_complex_cast c 0 n
  have hnorm (n : ℕ) (M : ℝ) (hm : |iter c n 0| ≤ M) :
      ‖orbit (c:ℂ) n 0‖ ≤ M := by
    rw [hcast,Complex.norm_real,Real.norm_eq_abs]
    exact hm
  have M1 := hnorm 1 (17866/10000) (abs_le.mpr
    ⟨by linarith [h1.1],by linarith [h1.2]⟩)
  have M2 := hnorm 2 (1405440/1000000) (abs_le.mpr
    ⟨by linarith [h2.1],h2.2⟩)
  have M3 := hnorm 3 (188762/1000000) (abs_le.mpr
    ⟨by linarith [h3.1],h3.2⟩)
  have M4 := hnorm 4 (1751491/1000000) (abs_le.mpr
    ⟨by linarith [h4.1],by linarith [h4.2]⟩)
  have M5 := hnorm 5 (1281221/1000000) (abs_le.mpr
    ⟨by linarith [h5.1],h5.2⟩)
  have d1 : ‖orbit (c:ℂ) 1 z - orbit (c:ℂ) 1 0‖ ≤ 7/10000 := by
    have he : orbit (c:ℂ) 1 z - orbit (c:ℂ) 1 0 = z^2 := by
      change z^2+(c:ℂ)-((0:ℂ)^2+(c:ℂ)) = z^2
      ring
    rw [he,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans (by norm_num)
  have d2 : ‖orbit (c:ℂ) 2 z - orbit (c:ℂ) 2 0‖ ≤ 251/100000 :=
    (complex_orbit_deviation_step (c:ℂ) z 1 _ _ M1 d1).trans (by norm_num)
  have d3 : ‖orbit (c:ℂ) 3 z - orbit (c:ℂ) 3 0‖ ≤ 71/10000 :=
    (complex_orbit_deviation_step (c:ℂ) z 2 _ _ M2 d2).trans (by norm_num)
  have d4 : ‖orbit (c:ℂ) 4 z - orbit (c:ℂ) 4 0‖ ≤ 274/100000 :=
    (complex_orbit_deviation_step (c:ℂ) z 3 _ _ M3 d3).trans (by norm_num)
  have d5 : ‖orbit (c:ℂ) 5 z - orbit (c:ℂ) 5 0‖ ≤ 962/100000 :=
    (complex_orbit_deviation_step (c:ℂ) z 4 _ _ M4 d4).trans (by norm_num)
  have d6 : ‖orbit (c:ℂ) 6 z - orbit (c:ℂ) 6 0‖ ≤ 1/40 :=
    (complex_orbit_deviation_step (c:ℂ) z 5 _ _ M5 d5).trans (by norm_num)
  rw [← hcast 3,← hcast 6]
  exact ⟨d3,d6⟩

theorem inner_phase_real_signs (c : ℝ) (z : ℂ)
    (hc : -17866/10000 ≤ c ∧ c ≤ -17865/10000)
    (hz : ‖z‖ ≤ 27/1024) :
    (1/10:ℝ) < (orbit (c:ℂ) 3 z).re ∧
    (orbit (c:ℂ) 6 z).re ≤ -29993/250000 := by
  obtain ⟨_,_,h3,_,_,h6⟩ := first_six c hc
  obtain ⟨d3,d6⟩ := inner_complex_phase_disks c z hc hz
  have h3re := abs_le.mp
    ((Complex.abs_re_le_norm (orbit (c:ℂ) 3 z - (iter c 3 0:ℂ))).trans d3)
  have h6re := abs_le.mp
    ((Complex.abs_re_le_norm (orbit (c:ℂ) 6 z - (iter c 6 0:ℂ))).trans d6)
  rw [Complex.sub_re,Complex.ofReal_re] at h3re h6re
  exact ⟨by linarith [h3.1,h3re.1],by linarith [h6.2,h6re.2]⟩

/-- Selected f^6 inverse avoidance for the actual internal clock:
the intermediate f^3 image has positive real part, while the
second inner phase has negative real part. -/
theorem selected_inverse_avoids_inner_carrier (c : ℂ) (K V : Set ℂ)
    (φ : ℂ → ℂ) (hreturn : MapsTo (orbit c 9) K K)
    (hV3 : Disjoint V (orbit c 3 '' K))
    (hV6 : Disjoint V (orbit c 6 '' K))
    (hpos : ∀ y ∈ V, 0 < (orbit c 3 (φ y)).re)
    (hneg : ∀ z ∈ orbit c 6 '' K, z.re < 0)
    (hinv : ∀ y ∈ V, orbit c 6 (φ y) = y) :
    Disjoint (φ '' V) (K ∪ orbit c 3 '' K ∪ orbit c 6 '' K) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨y,hy,rfl⟩ hz
  rcases hz with (hz|hz)|hz
  · exact Set.disjoint_left.mp hV6 hy ⟨φ y,hz,hinv y hy⟩
  · obtain ⟨x,hx,he⟩ := hz
    have hmem : orbit c 3 (φ y) ∈ orbit c 6 '' K := by
      refine ⟨x,hx,?_⟩
      calc
        orbit c 6 x = orbit c 3 (orbit c 3 x) :=
          LoopsSaturatedTelescope.quadratic_orbit_add c 3 3 x
        _ = orbit c 3 (φ y) := by rw [he]
    exact (not_lt_of_ge (hpos y hy).le) (hneg _ hmem)
  · obtain ⟨x,hx,he⟩ := hz
    have hmem : y ∈ orbit c 3 '' K := by
      refine ⟨orbit c 9 x,hreturn hx,?_⟩
      calc
        orbit c 3 (orbit c 9 x) = orbit c 12 x :=
          (LoopsSaturatedTelescope.quadratic_orbit_add c 9 3 x).symm
        _ = orbit c 6 (orbit c 6 x) :=
          LoopsSaturatedTelescope.quadratic_orbit_add c 6 6 x
        _ = orbit c 6 (φ y) := by rw [he]
        _ = y := hinv y hy
    exact Set.disjoint_left.mp hV3 hy hmem

theorem inner_carrier_forward (c : ℂ) (K : Set ℂ)
    (hreturn : MapsTo (orbit c 9) K K) :
    MapsTo (orbit c 3) (K ∪ orbit c 3 '' K ∪ orbit c 6 '' K)
      (K ∪ orbit c 3 '' K ∪ orbit c 6 '' K) := by
  intro z hz
  rcases hz with (hz|hz)|hz
  · exact Or.inl (Or.inr ⟨z,hz,rfl⟩)
  · obtain ⟨x,hx,rfl⟩ := hz
    exact Or.inr ⟨x,hx,LoopsSaturatedTelescope.quadratic_orbit_add c 3 3 x⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    left
    left
    rw [← LoopsSaturatedTelescope.quadratic_orbit_add c 6 3 x]
    exact hreturn hx

/-- The stage-clock three-phase protection plus containment in the
outer central domain protects against all nine physical phases.
The remaining six phases cannot be silently identified with the
three inner phases; the outer domain separation excludes them. -/
theorem full_nine_phase_avoidance (c : ℂ) (K D V : Set ℂ)
    (hK : K ⊆ D) (hK3 : orbit c 3 '' K ⊆ D)
    (hK6 : orbit c 6 '' K ⊆ D)
    (hD1 : Disjoint D (orbit c 1 '' D))
    (hD2 : Disjoint D (orbit c 2 '' D))
    (hVD : V ⊆ D)
    (hV : Disjoint V (K ∪ orbit c 3 '' K ∪ orbit c 6 '' K))
    (j : ℕ) (hj : j < 9) :
    Disjoint V (orbit c j '' K) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨x,hx,rfl⟩
  let k := j/3
  let rem := j%3
  have hk : k ≤ 2 := by dsimp [k]; omega
  have hr : rem < 3 := by dsimp [rem]; omega
  have hsplit : j = 3*k+rem := by dsimp [k,rem]; omega
  have hbase : orbit c (3*k) x ∈ K ∪ orbit c 3 '' K ∪ orbit c 6 '' K := by
    have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hcases with h|h|h
    · rw [h]
      change x ∈ K ∪ orbit c 3 '' K ∪ orbit c 6 '' K
      exact Or.inl (Or.inl hx)
    · rw [h]
      change orbit c 3 x ∈ K ∪ orbit c 3 '' K ∪ orbit c 6 '' K
      exact Or.inl (Or.inr ⟨x,hx,rfl⟩)
    · rw [h]
      change orbit c 6 x ∈ K ∪ orbit c 3 '' K ∪ orbit c 6 '' K
      exact Or.inr ⟨x,hx,rfl⟩
  have hbaseD : orbit c (3*k) x ∈ D := by
    rcases hbase with (h|h)|h
    · exact hK h
    · exact hK3 h
    · exact hK6 h
  have hz' : orbit c rem (orbit c (3*k) x) ∈ V := by
    rw [← LoopsSaturatedTelescope.quadratic_orbit_add,← hsplit]
    exact hz
  have hcases : rem=0 ∨ rem=1 ∨ rem=2 := by omega
  rcases hcases with h|h|h
  · rw [h] at hz'
    change orbit c (3*k) x ∈ V at hz'
    exact Set.disjoint_left.mp hV hz' hbase
  · rw [h] at hz'
    exact Set.disjoint_left.mp hD1 (hVD hz') ⟨orbit c (3*k) x,hbaseD,rfl⟩
  · rw [h] at hz'
    exact Set.disjoint_left.mp hD2 (hVD hz') ⟨orbit c (3*k) x,hbaseD,rfl⟩

theorem inner_dimension_comparison : (2:ℝ)^20*(12/25:ℝ)^19 < 1 := by norm_num

end InnerDecorationSlitSheets
