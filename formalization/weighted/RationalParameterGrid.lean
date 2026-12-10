import PersistentDiskGraph

/-! An explicit rational lattice inside padded quadratic orbit sublevels.
The disks need not be nested. Their unions contain an interior neighborhood
of the true parameter locus and lie inside the original padded stages. -/
namespace LoopsRationalParameterGrid

open Set Metric Filter Topology
open LoopsPersistentParameterJoins LoopsPersistentDiskGraph

noncomputable section
open scoped Classical

def scale (n : ℕ) : ℕ := 16^(n+1)
def mesh (n : ℕ) : ℝ := 2/(scale n : ℝ)

theorem scale_cast (n : ℕ) : (scale n : ℝ) = (16:ℝ)^n*16 := by
  simp [scale, pow_succ]

theorem scale_pos (n : ℕ) : 0 < (scale n : ℝ) := by
  rw [scale_cast]
  positivity

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  exact div_pos (by norm_num) (scale_pos n)

theorem mesh_error (n k : ℕ) (hk : k ≤ n) :
    (16:ℝ)^k * (2*mesh n) ≤ 1/4 := by
  have hpow : (16:ℝ)^k ≤ 16^n := pow_le_pow_right₀ (by norm_num) hk
  calc
    _ ≤ (16:ℝ)^n * (2*mesh n) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (by norm_num) (mesh_pos n).le)
    _ = 1/4 := by
      rw [mesh, scale_cast]
      have hp : (16:ℝ)^n ≠ 0 := by positivity
      field_simp <;> ring

theorem mesh_le (n : ℕ) : mesh n ≤ 1/8 := by
  have h := mesh_error n 0 (Nat.zero_le n)
  norm_num at h
  linarith

theorem mesh_as_power (n : ℕ) : mesh n = (1/8:ℝ)*(1/16)^n := by
  rw [mesh, scale_cast, div_pow, one_pow]
  have hp : (16:ℝ)^n ≠ 0 := by positivity
  field_simp <;> ring

theorem mesh_cofinal : ∀ ε > 0, ∃ N, ∀ n ≥ N, mesh n < ε := by
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1/16:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hT : Tendsto mesh atTop (𝓝 0) := by
    rw [show mesh = (fun n : ℕ => (1/8:ℝ)*(1/16)^n) from funext mesh_as_power]
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1/8:ℝ))).mul ht
  exact eventually_atTop.1 (hT.eventually (Iio_mem_nhds hε))

theorem orbit_perturbation (n : ℕ) (c d : ℂ)
    (href : ∀ k ≤ n, ‖QuadraticEscape.orbit c k 0‖ ≤ 5)
    (hclose : ‖d-c‖ ≤ 2*mesh n) :
    ∀ k ≤ n, ‖QuadraticEscape.orbit d k 0 -
      QuadraticEscape.orbit c k 0‖ ≤ (16:ℝ)^k * (2*mesh n) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [QuadraticEscape.orbit, sub_self, norm_zero, pow_zero, one_mul]
    exact mul_nonneg (by norm_num) (mesh_pos n).le
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let z := QuadraticEscape.orbit d k 0
    let w := QuadraticEscape.orbit c k 0
    let E := (16:ℝ)^k*(2*mesh n)
    have hm : 0 ≤ 2*mesh n := mul_nonneg (by norm_num) (mesh_pos n).le
    have hE : 0 ≤ E := mul_nonneg (by positivity) hm
    have hdif : ‖z-w‖ ≤ E := ih hk'
    have hsmall : E ≤ 1/4 := mesh_error n k hk'
    have hw : ‖w‖ ≤ 5 := href k hk'
    have hz : ‖z‖ ≤ 6 := by
      have hh : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z-w) w
      linarith
    have hsum : ‖z+w‖ ≤ 11 := (norm_add_le z w).trans (by linarith)
    have hpow : 1 ≤ (16:ℝ)^k := one_le_pow₀ (by norm_num)
    have hEge : 2*mesh n ≤ E := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow
        hm
    have hmul : ‖z-w‖*‖z+w‖ ≤ 11*E := by
      calc
        _ ≤ E*11 := mul_le_mul hdif hsum (norm_nonneg _) hE
        _ = 11*E := by ring
    change ‖(z^2+d)-(w^2+c)‖ ≤ (16:ℝ)^(k+1)*(2*mesh n)
    rw [show (z^2+d)-(w^2+c) = (z-w)*(z+w)+(d-c) by ring]
    have hh := norm_add_le ((z-w)*(z+w)) (d-c)
    rw [norm_mul] at hh
    have hnext : (16:ℝ)^(k+1)*(2*mesh n) = 16*E := by
      dsimp [E]; rw [pow_succ]; ring
    rw [hnext]
    linarith

def integerGrid (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(5*(scale n : ℤ))) (5*(scale n : ℤ))

def lattice (n : ℕ) : Finset ℂ :=
  ((integerGrid n).product (integerGrid n)).image
    (fun ij => (⟨(ij.1 : ℝ)/(scale n : ℝ),
      (ij.2 : ℝ)/(scale n : ℝ)⟩ : ℂ))

theorem floor_in_grid (n : ℕ) (v : ℝ) (hv : |v| ≤ 4) :
    ⌊v*(scale n : ℝ)⌋ ∈ integerGrid n ∧
      |v - (⌊v*(scale n : ℝ)⌋ : ℝ)/(scale n : ℝ)| ≤ 1/(scale n : ℝ) := by
  let L : ℝ := scale n
  have hL : 0 < L := scale_pos n
  have hL1 : 1 ≤ L := by
    change (1:ℝ) ≤ (scale n : ℝ)
    rw [scale_cast]
    have hp : (1:ℝ) ≤ 16^n := one_le_pow₀ (by norm_num)
    linarith
  have hlo := Int.floor_le (v*L)
  have hhi := Int.lt_floor_add_one (v*L)
  have hvl := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 hL.le
  have hvu := mul_le_mul_of_nonneg_right (abs_le.mp hv).2 hL.le
  change ⌊v*L⌋ ∈ integerGrid n ∧
    |v-(⌊v*L⌋ : ℝ)/L| ≤ 1/L
  constructor
  · unfold integerGrid
    apply Finset.mem_Icc.mpr
    constructor
    · have hreal : ((-(5*(scale n : ℤ)) : ℤ) : ℝ) ≤ (⌊v*L⌋ : ℝ) := by
        push_cast
        change -(5*L) ≤ (⌊v*L⌋ : ℝ)
        linarith
      exact_mod_cast hreal
    · have hreal : (⌊v*L⌋ : ℝ) ≤ ((5*(scale n : ℤ) : ℤ) : ℝ) := by
        push_cast
        change (⌊v*L⌋ : ℝ) ≤ 5*L
        linarith
      exact_mod_cast hreal
  · have hdown : (⌊v*L⌋ : ℝ)/L ≤ v := (div_le_iff₀ hL).mpr hlo
    rw [abs_of_nonneg (sub_nonneg.mpr hdown)]
    apply (le_div_iff₀ hL).mpr
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    linarith

theorem lattice_net (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 4) :
    ∃ q ∈ lattice n, dist z q ≤ mesh n := by
  let L : ℝ := scale n
  let i : ℤ := ⌊z.re*L⌋
  let j : ℤ := ⌊z.im*L⌋
  obtain ⟨hi, hdi⟩ := floor_in_grid n z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨hj, hdj⟩ := floor_in_grid n z.im ((Complex.abs_im_le_norm z).trans hz)
  let q : ℂ := ⟨(i:ℝ)/L,(j:ℝ)/L⟩
  refine ⟨q, ?_, ?_⟩
  · unfold lattice
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩
  · rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im (z-q)).trans
    change |z.re-(i:ℝ)/L| + |z.im-(j:ℝ)/L| ≤ 2/L
    have hdi' : |z.re-(i:ℝ)/L| ≤ 1/L := hdi
    have hdj' : |z.im-(j:ℝ)/L| ≤ 1/L := hdj
    calc
      _ ≤ 1/L + 1/L := add_le_add hdi' hdj'
      _ = 2/L := by ring

def accepted (n : ℕ) (c : ℂ) : Prop :=
  ‖c‖ ≤ 7/2 ∧ ∀ k ≤ n, ‖QuadraticEscape.orbit c k 0‖ ≤ 9/2

def rationalGrid : DiskSystem where
  centers n := (lattice n).filter (accepted n)
  radius := mesh
  positive := mesh_pos

theorem stage_iff (n : ℕ) (c : ℂ) :
    c ∈ stage n ↔ ‖c‖ ≤ 4 ∧ ∀ k ≤ n, ‖QuadraticEscape.orbit c k 0‖ ≤ 5 := by
  induction n with
  | zero =>
    change ‖c‖ ≤ 4 ↔ _
    simp [QuadraticEscape.orbit]
  | succ n ih =>
    constructor
    · intro h
      have h' := ih.mp h.1
      refine ⟨h'.1,fun k hk => ?_⟩
      by_cases hkn : k ≤ n
      · exact h'.2 k hkn
      · have he : k = n+1 := by omega
        subst k
        exact h.2
    · intro h
      exact ⟨ih.mpr ⟨h.1,fun k hk => h.2 k (hk.trans (Nat.le_succ n))⟩,
        h.2 (n+1) le_rfl⟩

theorem rationalGrid_upper (n : ℕ) : carrier rationalGrid n ⊆ stage n := by
  intro z hz
  obtain ⟨q,hq,hzq⟩ := (mem_carrier_iff rationalGrid n z).mp hz
  change q ∈ (lattice n).filter (accepted n) at hq
  have hacc : accepted n q := (Finset.mem_filter.mp hq).2
  have hzq' : ‖z-q‖ ≤ mesh n := by
    simpa only [cell, rationalGrid, mem_closedBall, dist_eq_norm] using hzq
  have hclose : ‖z-q‖ ≤ 2*mesh n := by linarith [mesh_pos n]
  have hpert := orbit_perturbation n q z
    (fun k hk => (hacc.2 k hk).trans (by norm_num)) hclose
  apply (stage_iff n z).mpr
  refine ⟨?_,fun k hk => ?_⟩
  · have hh : ‖z‖ ≤ ‖z-q‖+‖q‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z-q) q
    linarith [hacc.1,mesh_le n]
  · let u := QuadraticEscape.orbit z k 0
    let v := QuadraticEscape.orbit q k 0
    have hh : ‖u‖ ≤ ‖u-v‖+‖v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u-v) v
    have hdiff : ‖u-v‖ ≤ 1/4 := (hpert k hk).trans (mesh_error n k hk)
    have hv : ‖v‖ ≤ 9/2 := hacc.2 k hk
    change ‖u‖ ≤ 5
    linarith

theorem rationalGrid_padding (n : ℕ) :
    parameterSet ⊆ interior (carrier rationalGrid n) := by
  intro c hc
  have hb := parameter_bounds hc
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨mesh n,mesh_pos n,?_⟩
  intro z hz
  have hzc : ‖z-c‖ < mesh n := by
    simpa only [mem_ball, dist_eq_norm] using hz
  have hzn : ‖z‖ ≤ 4 := by
    have hh : ‖z‖ ≤ ‖z-c‖+‖c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z-c) c
    linarith [hb.1,mesh_le n]
  obtain ⟨q,hq,hzq⟩ := lattice_net n z hzn
  have hqc : ‖q-c‖ ≤ 2*mesh n := by
    rw [← dist_eq_norm]
    have ht := dist_triangle q z c
    rw [dist_comm q z, dist_eq_norm z c] at ht
    linarith
  have hp := orbit_perturbation n c q
    (fun k _ => (hb.2 k).trans (by norm_num)) hqc
  have hacc : accepted n q := by
    refine ⟨?_,fun k hk => ?_⟩
    · have hh : ‖q‖ ≤ ‖q-c‖+‖c‖ := by
        simpa only [sub_add_cancel] using norm_add_le (q-c) c
      linarith [hb.1,mesh_le n]
    · let u := QuadraticEscape.orbit q k 0
      let v := QuadraticEscape.orbit c k 0
      have hh : ‖u‖ ≤ ‖u-v‖+‖v‖ := by
        simpa only [sub_add_cancel] using norm_add_le (u-v) v
      have hdiff : ‖u-v‖ ≤ 1/4 := (hp k hk).trans (mesh_error n k hk)
      have hv : ‖v‖ ≤ 4 := hb.2 k
      change ‖u‖ ≤ 9/2
      linarith
  exact (mem_carrier_iff rationalGrid n z).mpr
    ⟨q,Finset.mem_filter.mpr ⟨hq,hacc⟩,hzq⟩

/-- An explicit grid with rational center and radius data. The hypotheses
of the generic graph equivalence have all been discharged on the actual
quadratic parameter locus. -/
theorem actual_mlc_iff_rational_grid :
    LocallyConnectedSpace parameterSet ↔ GridPersistent rationalGrid := by
  rw [← stage_limit]
  exact grid_iff_locallyConnected rationalGrid stage stage_antitone stage_compact
    stage_padding rationalGrid_upper (fun n => by
      rw [stage_limit]
      exact rationalGrid_padding n) mesh_cofinal

/-- Exact disk intersection, including tangency; no floating-point
geometry or sampling of the overlap is involved. -/
theorem disks_overlap_iff (a b : ℂ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (closedBall a r ∩ closedBall b s).Nonempty ↔ dist a b ≤ r+s := by
  constructor
  · exact dist_le_add_of_nonempty_closedBall_inter_closedBall
  · intro hab
    by_cases hzero : r+s = 0
    · have hEq : a = b := dist_eq_zero.mp (le_antisymm (hab.trans_eq hzero) dist_nonneg)
      subst b
      exact ⟨a,mem_closedBall_self hr,mem_closedBall_self hs⟩
    · have hpos : 0 < r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hzero)
      let t : ℝ := r/(r+s)
      have ht : 0 ≤ t := div_nonneg hr hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      let z : ℂ := a+t • (b-a)
      have ha : z-a = t • (b-a) := by dsimp [z]; abel
      have hb : z-b = (1-t) • (a-b) := by
        change a + t • (b-a) - b = (1-t) • (a-b)
        rw [sub_smul, one_smul, show b-a = -(a-b) by abel, smul_neg]
        abel
      have htr : t*(r+s) = r := by dsimp [t]; field_simp
      have hts : (1-t)*(r+s) = s := by nlinarith
      refine ⟨z,?_,?_⟩
      · change dist z a ≤ r
        rw [dist_eq_norm,ha,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,
          ← dist_eq_norm,dist_comm b a]
        exact (mul_le_mul_of_nonneg_left hab ht).trans_eq htr
      · change dist z b ≤ s
        rw [dist_eq_norm,hb,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht1),← dist_eq_norm]
        exact (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht1)).trans_eq hts

theorem disks_squared_test (a b : ℂ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (closedBall a r ∩ closedBall b s).Nonempty ↔
      (a.re-b.re)^2 + (a.im-b.im)^2 ≤ (r+s)^2 := by
  rw [disks_overlap_iff a b r s hr hs, dist_eq_norm]
  have he : ‖a-b‖^2 = (a.re-b.re)^2 + (a.im-b.im)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im]
    ring
  rw [← he]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg hr hs)).symm

/-- A dangerous automatic pass: if the endpoint tolerance scales with the
mesh, every finite disk union passes, no matter how disconnected its limit.
The path uses just the two endpoints and their touching carrier disks. -/
theorem diagonal_grid_test (G : DiskSystem) (n : ℕ) (r δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 2*G.radius n)
    (hr : 2*G.radius n+δ ≤ r) : GridTest G r δ n n := by
  intro a ha b hb hab u hu v hv huTouch hvTouch
  have hρ := (G.positive n).le
  have hUa : dist u a ≤ G.radius n+G.radius n :=
    dist_le_add_of_nonempty_closedBall_inter_closedBall huTouch
  have hVb : dist v b ≤ G.radius n+G.radius n :=
    dist_le_add_of_nonempty_closedBall_inter_closedBall hvTouch
  have haL : a ∈ localCenters G n a r := by
    apply Finset.mem_filter.mpr
    refine ⟨ha,?_⟩
    rw [dist_self]
    linarith
  have hbL : b ∈ localCenters G n a r := by
    apply Finset.mem_filter.mpr
    refine ⟨hb,?_⟩
    rw [dist_comm]
    linarith
  have huL : u ∈ localCenters G n a r := by
    apply Finset.mem_filter.mpr
    exact ⟨hu,by linarith⟩
  have hvL : v ∈ localCenters G n a r := by
    apply Finset.mem_filter.mpr
    refine ⟨hv,?_⟩
    have ht := dist_triangle v b a
    rw [dist_comm b a] at ht
    linarith
  let I := {q : ℂ // q ∈ localCenters G n a r}
  let D : I → Set ℂ := fun q => cell G n q
  let U : I := ⟨u,huL⟩
  let A : I := ⟨a,haL⟩
  let B : I := ⟨b,hbL⟩
  let V : I := ⟨v,hvL⟩
  have habTouch : (cell G n a ∩ cell G n b).Nonempty := by
    apply (disks_overlap_iff a b _ _ hρ hρ).mpr
    linarith
  have hbvTouch : (cell G n b ∩ cell G n v).Nonempty := by
    obtain ⟨z,hzv,hzb⟩ := hvTouch
    exact ⟨z,hzb,hzv⟩
  have h1 : Reach D U A := Relation.ReflTransGen.single huTouch
  have h2 : Reach D A B := Relation.ReflTransGen.single habTouch
  have h3 : Reach D B V := Relation.ReflTransGen.single hbvTouch
  exact ⟨huL,hvL,(h1.trans h2).trans h3⟩

theorem shrinking_tolerance_always_passes (G : DiskSystem)
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, G.radius n < ε)
    (r : ℝ) (hr : 0 < r) :
    ∃ N, ∀ n ≥ N, GridTest G r (G.radius n) n n := by
  obtain ⟨N,hN⟩ := hmesh (r/3) (by linarith)
  refine ⟨N,fun n hn => ?_⟩
  apply diagonal_grid_test G n r (G.radius n) (G.positive n)
  · linarith [G.positive n]
  · linarith [hN n hn]

end
end LoopsRationalParameterGrid
