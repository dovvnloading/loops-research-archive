import Mathlib
import LeastSaturatedCarrier
import QuadraticEscape

/-!
# Two-clock persistent local joins in the actual quadratic parameter plane

The endpoint survival clock is independent of the carrier clock. The limit
result works for any decreasing compact exhaustion with an interior cushion.
The specialization uses the actual bounded critical-orbit locus, not a model.
-/
namespace LoopsPersistentParameterJoins

open Set Filter Topology
open Metric
noncomputable section

variable {X : Type*} [MetricSpace X]

def JoinWithin (K : Set X) (r : ℝ) (x y : X) : Prop :=
  y ∈ connectedComponentIn (K ∩ closedBall x r) x

def UniformJoin (K : Set X) : Prop :=
  ∀ r > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → JoinWithin K r x y

def StageTest (A : ℕ → Set X) (r δ : ℝ) (n m : ℕ) : Prop :=
  ∀ x ∈ A m, ∀ y ∈ A m, dist x y < δ → JoinWithin (A n) r x y

def PersistentJoin (A : ℕ → Set X) : Prop :=
  ∀ r > 0, ∃ δ > 0, ∀ n, ∃ m ≥ n, StageTest A r δ n m

theorem limit_compact (A : ℕ → Set X) (hc : ∀ n, IsCompact (A n)) :
    IsCompact (⋂ n, A n) :=
  (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed)
    (iInter_subset A 0)

/-- A nested compact exhaustion eventually lies in every open neighborhood
of its full intersection. No rate of escape is assumed. -/
theorem stage_inside_open (A : ℕ → Set X) (ha : Antitone A)
    (hc : ∀ n, IsCompact (A n)) (O : Set X) (ho : IsOpen O)
    (hKO : (⋂ n, A n) ⊆ O) : ∃ m, A m ⊆ O := by
  have hbad : IsCompact (A 0 ∩ Oᶜ) := (hc 0).inter_right ho.isClosed_compl
  have hempty : (A 0 ∩ Oᶜ) ∩ (⋂ n, A n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1.2 (hKO hx.2)
  have hd : Directed (· ⊇ ·) A := by
    intro i j
    exact ⟨max i j, ha (le_max_left i j), ha (le_max_right i j)⟩
  obtain ⟨m, hm⟩ := hbad.elim_directed_family_closed A
    (fun j => (hc j).isClosed) hempty hd
  refine ⟨m, ?_⟩
  intro x hx
  by_contra hnot
  have hmem : x ∈ (A 0 ∩ Oᶜ) ∩ A m :=
    ⟨⟨ha (Nat.zero_le m) hx, hnot⟩, hx⟩
  rw [hm] at hmem
  exact hmem

/-- No false connection can persist through all clipped compact carriers.
The carrier components, rather than arbitrary chosen paths, are nested. -/
theorem clipped_component_limit (A : ℕ → Set X) (ha : Antitone A)
    (hc : ∀ n, IsCompact (A n)) (F : Set X) (hF : IsClosed F)
    (x : X) (hx : x ∈ (⋂ n, A n) ∩ F) :
    (⋂ n, connectedComponentIn (A n ∩ F) x) =
      connectedComponentIn ((⋂ n, A n) ∩ F) x := by
  let C (n : ℕ) := connectedComponentIn (A n ∩ F) x
  have hxA (n : ℕ) : x ∈ A n ∩ F := ⟨mem_iInter.mp hx.1 n, hx.2⟩
  have hcc (n : ℕ) : IsCompact (C n) := by
    letI : CompactSpace {z : X // z ∈ A n ∩ F} :=
      isCompact_iff_compactSpace.mp ((hc n).inter_right hF)
    change IsCompact (connectedComponentIn (A n ∩ F) x)
    rw [connectedComponentIn_eq_image (hxA n)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hcp (n : ℕ) : IsPreconnected (C n) := isPreconnected_connectedComponentIn
  have hcs (n : ℕ) : C n ⊆ A 0 := by
    intro z hz
    exact ha (Nat.zero_le n) (connectedComponentIn_subset _ _ hz).1
  have hd : Directed (· ⊇ ·) C := by
    intro i j
    refine ⟨max i j, connectedComponentIn_mono x ?_, connectedComponentIn_mono x ?_⟩
    · intro z hz
      exact ⟨ha (le_max_left i j) hz.1, hz.2⟩
    · intro z hz
      exact ⟨ha (le_max_right i j) hz.1, hz.2⟩
  have hp := LoopsLeastCarrier.directed_carrier_preconnected
    (A 0) (hc 0) C hcc hcp hcs hd
  change (⋂ n, C n) = _
  apply Subset.antisymm
  · apply hp.subset_connectedComponentIn (mem_iInter.mpr fun n =>
      mem_connectedComponentIn (hxA n))
    intro z hz
    refine ⟨mem_iInter.mpr (fun n => ?_), ?_⟩
    · exact (connectedComponentIn_subset _ _ (mem_iInter.mp hz n)).1
    · exact (connectedComponentIn_subset _ _ (mem_iInter.mp hz 0)).2
  · intro z hz
    apply mem_iInter.mpr
    intro n
    exact connectedComponentIn_mono x
      (show (⋂ i, A i) ∩ F ⊆ A n ∩ F from
        fun _ hw => ⟨mem_iInter.mp hw.1 n, hw.2⟩) hz

theorem stageTest_mono (A : ℕ → Set X) (ha : Antitone A)
    {r r' δ δ' : ℝ} {n n' m m' : ℕ}
    (hr : r ≤ r') (hd : δ' ≤ δ) (hn : n' ≤ n) (hm : m ≤ m')
    (h : StageTest A r δ n m) : StageTest A r' δ' n' m' := by
  intro x hx y hy hxy
  exact connectedComponentIn_mono x
    (show A n ∩ closedBall x r ⊆ A n' ∩ closedBall x r' from
      fun _ hz => ⟨ha hn hz.1, closedBall_subset_closedBall hr hz.2⟩)
    (h x (ha hm hx) y (ha hm hy) (hxy.trans_le hd))

theorem uniformJoin_of_persistent (A : ℕ → Set X) (ha : Antitone A)
    (hc : ∀ n, IsCompact (A n)) (h : PersistentJoin A) :
    UniformJoin (⋂ n, A n) := by
  intro r hr
  obtain ⟨δ, hδ, hh⟩ := h r hr
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  unfold JoinWithin
  rw [← clipped_component_limit A ha hc (closedBall x r) isClosed_closedBall x
    ⟨hx, mem_closedBall_self hr.le⟩]
  apply mem_iInter.mpr
  intro n
  obtain ⟨m, _, hm⟩ := hh n
  exact hm x (mem_iInter.mp hx m) y (mem_iInter.mp hy m) hxy

/-- Uniform small joins imply connected relative neighborhoods, not just
small arbitrary subsets of the limit. -/
theorem locallyConnected_of_uniformJoin (K : Set X) (h : UniformJoin K) :
    LocallyConnectedSpace K := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro a U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hj⟩ := h (r/2) (by linarith)
  let C := connectedComponentIn (K ∩ closedBall (a : X) (r/2)) (a : X)
  let V : Set K := Subtype.val ⁻¹' C
  refine ⟨V, Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩, ?_, ?_⟩
  · intro b hb
    change (b : X) ∈ C
    apply hj (a : X) a.property (b : X) b.property
    change dist (b : X) (a : X) < δ at hb
    rwa [dist_comm]
  · apply (IsInducing.subtypeVal : IsInducing (Subtype.val : K → X)).isPreconnected_image.mp
    have himage : (Subtype.val : K → X) '' V = C := by
      ext z
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro hz
        exact ⟨⟨z, (connectedComponentIn_subset _ _ hz).1⟩, hz, rfl⟩
    rw [himage]
    exact isPreconnected_connectedComponentIn
  · intro b hb
    apply hball
    have hz := (connectedComponentIn_subset _ _ (show (b : X) ∈ C from hb)).2
    change dist (b : X) (a : X) ≤ r/2 at hz
    change dist (b : X) (a : X) < r
    linarith

/-- Compact local connectivity supplies a uniform endpoint scale by a
Lebesgue-number argument on the actual subspace. -/
theorem uniformJoin_of_locallyConnected (K : Set X) (hc : IsCompact K)
    (hLC : LocallyConnectedSpace K) : UniformJoin K := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  letI : LocallyConnectedSpace K := hLC
  intro r hr
  have hV (i : K) : ∃ V : Set K, IsOpen V ∧ i ∈ V ∧ IsConnected V ∧
      V ⊆ ball i (r/3) := by
    obtain ⟨V, ⟨ho, hi, hconn⟩, hsub⟩ :=
      (LocallyConnectedSpace.open_connected_basis i).mem_iff.mp
        (Metric.ball_mem_nhds i (by linarith : 0 < r/3))
    exact ⟨V, ho, hi, hconn, hsub⟩
  choose V hVo hVi hVc hVs using hV
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set K)) isCompact_univ hVo
      (by intro i _; exact mem_iUnion.mpr ⟨i, hVi i⟩)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  let a : K := ⟨x, hx⟩
  let b : K := ⟨y, hy⟩
  obtain ⟨i, hi⟩ := hLeb a (mem_univ _)
  have ha : a ∈ V i := hi (mem_ball_self hδ)
  have hb : b ∈ V i := hi (by
    change dist y x < δ
    rwa [dist_comm])
  let W : Set X := Subtype.val '' V i
  have hWp : IsPreconnected W := (hVc i).isPreconnected.image
    Subtype.val continuous_subtype_val.continuousOn
  have hWs : W ⊆ K ∩ closedBall x r := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z.property, ?_⟩
    have hzi : dist (z : X) (i : X) < r/3 := hVs i hz
    have hxi : dist x (i : X) < r/3 := hVs i ha
    change dist (z : X) x ≤ r
    linarith [dist_triangle_right (z : X) x (i : X)]
  exact hWp.subset_connectedComponentIn (mem_image_of_mem _ ha) hWs
    (mem_image_of_mem _ hb)

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interior cushion is what permits surviving endpoints, which need not
belong to the limit, to attach by small convex balls. The endpoint scale is
uniform in the carrier clock; the survival clock is allowed to depend on it. -/
theorem persistent_of_uniformJoin (A : ℕ → Set E) (ha : Antitone A)
    (hc : ∀ n, IsCompact (A n))
    (hpad : ∀ n, (⋂ i, A i) ⊆ interior (A n))
    (h : UniformJoin (⋂ n, A n)) : PersistentJoin A := by
  let K := ⋂ i, A i
  have hK : IsCompact K := limit_compact A hc
  intro r hr
  obtain ⟨d, hd, hj⟩ := h (r/2) (by linarith)
  let δ := min (d/3) (r/6)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδd : δ ≤ d/3 := min_le_left _ _
  have hδr : δ ≤ r/6 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro n
  obtain ⟨e, he, heSub⟩ := hK.exists_thickening_subset_open isOpen_interior (hpad n)
  let t := min (e/2) (min (d/6) (r/12))
  have ht : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hte : t < e := (min_le_left _ _).trans_lt (by linarith)
  have htd : t ≤ d/6 := (min_le_right _ _).trans (min_le_left _ _)
  have htr : t ≤ r/12 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, hm⟩ := stage_inside_open A ha hc (thickening t K)
    isOpen_thickening (self_subset_thickening ht K)
  refine ⟨max n m, le_max_left _ _, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, haK, hxa⟩ := mem_thickening_iff.mp (hm (ha (le_max_right n m) hx))
  obtain ⟨b, hbK, hyb⟩ := mem_thickening_iff.mp (hm (ha (le_max_right n m) hy))
  have hab : dist a b < d := by
    have h1 := dist_triangle a x b
    rw [dist_comm a x] at h1
    linarith [dist_triangle x y b]
  let C := connectedComponentIn (K ∩ closedBall a (r/2)) a
  let U := closedBall a t
  let V := closedBall b t
  have haC : a ∈ C := mem_connectedComponentIn
    ⟨haK, mem_closedBall_self (by linarith)⟩
  have hbC : b ∈ C := hj a haK b hbK hab
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hUp : IsPreconnected U := (convex_closedBall a t).isPreconnected
  have hVp : IsPreconnected V := (convex_closedBall b t).isPreconnected
  have hUa : a ∈ U := mem_closedBall_self ht.le
  have hVb : b ∈ V := mem_closedBall_self ht.le
  have hUx : x ∈ U := hxa.le
  have hVy : y ∈ V := hyb.le
  have hUs : U ⊆ A n ∩ closedBall x r := by
    intro z hz
    have hza : dist z a ≤ t := hz
    refine ⟨interior_subset (heSub (mem_thickening_iff.mpr
      ⟨a, haK, hza.trans_lt hte⟩)), ?_⟩
    change dist z x ≤ r
    linarith [dist_triangle_right z x a]
  have hVs : V ⊆ A n ∩ closedBall x r := by
    intro z hz
    have hzb : dist z b ≤ t := hz
    refine ⟨interior_subset (heSub (mem_thickening_iff.mpr
      ⟨b, hbK, hzb.trans_lt hte⟩)), ?_⟩
    change dist z x ≤ r
    have h1 := dist_triangle z y x
    have h2 := dist_triangle_right z y b
    rw [dist_comm y x] at h1
    linarith
  have hCs : C ⊆ A n ∩ closedBall x r := by
    intro z hz
    have hzz := connectedComponentIn_subset _ _ hz
    refine ⟨mem_iInter.mp hzz.1 n, ?_⟩
    have hza : dist z a ≤ r/2 := hzz.2
    change dist z x ≤ r
    linarith [dist_triangle_right z x a]
  have hUC : IsPreconnected (U ∪ C) := hUp.union a hUa haC hCp
  have hUCV : IsPreconnected ((U ∪ C) ∪ V) :=
    hUC.union b (Or.inr hbC) hVb hVp
  exact hUCV.subset_connectedComponentIn (Or.inl (Or.inl hUx))
    (union_subset (union_subset hUs hCs) hVs) (Or.inr hVy)

theorem persistent_iff_locallyConnected (A : ℕ → Set E) (ha : Antitone A)
    (hc : ∀ n, IsCompact (A n))
    (hpad : ∀ n, (⋂ i, A i) ⊆ interior (A n)) :
    PersistentJoin A ↔ LocallyConnectedSpace (⋂ i, A i) := by
  constructor
  · intro h
    exact locallyConnected_of_uniformJoin _ (uniformJoin_of_persistent A ha hc h)
  · intro h
    exact persistent_of_uniformJoin A ha hc hpad
      (uniformJoin_of_locallyConnected _ (limit_compact A hc) h)
end Normed

/-- The actual bounded critical orbit, with no assumption of local connectivity. -/
def parameterSet : Set ℂ :=
  {c | ∃ B : ℝ, ∀ n : ℕ, ‖QuadraticEscape.orbit c n 0‖ ≤ B}

/-- Padded polynomial sublevels. The constants 4 and 5 are deliberately
strictly larger than the elementary bounds 3 and 4 on the limit. -/
def stage : ℕ → Set ℂ
  | 0 => {c | ‖c‖ ≤ 4}
  | n+1 => stage n ∩ {c | ‖QuadraticEscape.orbit c (n+1) 0‖ ≤ 5}

def openStage : ℕ → Set ℂ
  | 0 => {c | ‖c‖ < 4}
  | n+1 => openStage n ∩ {c | ‖QuadraticEscape.orbit c (n+1) 0‖ < 5}

theorem critical_continuous (n : ℕ) :
    Continuous (fun c : ℂ => QuadraticEscape.orbit c n 0) :=
  (QuadraticEscape.orbit_continuous n).comp (continuous_id.prodMk continuous_const)

theorem parameter_bounds {c : ℂ} (hc : c ∈ parameterSet) :
    ‖c‖ ≤ 3 ∧ ∀ n : ℕ, ‖QuadraticEscape.orbit c n 0‖ ≤ 4 := by
  have hz := (QuadraticEscape.escape_zero_iff_bounded c 0).mpr hc
  have hb := QuadraticEscape.escape_zero_orbit_bound c 0 hz
  have hsecond : ‖c^2+c‖ ≤ 1+‖c‖ := by
    simpa [QuadraticEscape.orbit] using hb 2
  have hnorm : ‖c‖^2 ≤ ‖c^2+c‖+‖c‖ := by
    calc
      ‖c‖^2 = ‖(c^2+c)-c‖ := by rw [add_sub_cancel_right, norm_pow]
      _ ≤ ‖c^2+c‖+‖c‖ := norm_sub_le _ _
  have hc3 : ‖c‖ ≤ 3 := by nlinarith [norm_nonneg c]
  exact ⟨hc3, fun n => (hb n).trans (by linarith)⟩

theorem stage_antitone : Antitone stage := by
  apply antitone_nat_of_succ_le
  intro n
  exact inter_subset_left

theorem stage_compact (n : ℕ) : IsCompact (stage n) := by
  induction n with
  | zero =>
    change IsCompact {c : ℂ | ‖c‖ ≤ 4}
    simpa [Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : ℂ) 4)
  | succ n ih =>
    exact ih.inter_right (isClosed_le (critical_continuous (n+1)).norm continuous_const)

/-- The first two carrier stages coincide. -/
theorem stage_one_eq_zero : stage 1 = stage 0 := by
  apply Subset.antisymm (stage_antitone (by decide : 0 ≤ 1))
  intro c hc
  refine ⟨hc, ?_⟩
  change ‖QuadraticEscape.orbit c 1 0‖ ≤ 5
  have hc' : ‖c‖ ≤ 4 := hc
  simpa [QuadraticEscape.orbit] using hc'.trans (by norm_num : (4 : ℝ) ≤ 5)

/-- An exact finite family of tests, for every endpoint clock. -/
theorem stage_zero_test (r δ : ℝ) (hr : 0 ≤ r) (hd : δ ≤ r) (m : ℕ) :
    StageTest stage r δ 0 m := by
  intro x hx y hy hxy
  have hx0 := stage_antitone (Nat.zero_le m) hx
  have hy0 := stage_antitone (Nat.zero_le m) hy
  have hs : stage 0 = closedBall (0 : ℂ) 4 := by
    ext c
    simp [stage, Metric.mem_closedBall, dist_zero_right]
  have hp : IsPreconnected (stage 0 ∩ closedBall x r) := by
    rw [hs]
    exact ((convex_closedBall (0 : ℂ) 4).inter (convex_closedBall x r)).isPreconnected
  exact hp.subset_connectedComponentIn ⟨hx0, mem_closedBall_self hr⟩ Subset.rfl
    ⟨hy0, by change dist y x ≤ r; rw [dist_comm]; exact hxy.le.trans hd⟩

/-- Real and imaginary coordinate recurrences, with integer coefficients. -/
theorem orbit_coordinates (c : ℂ) (n : ℕ) :
    (QuadraticEscape.orbit c (n+1) 0).re =
      (QuadraticEscape.orbit c n 0).re^2 -
      (QuadraticEscape.orbit c n 0).im^2 + c.re ∧
    (QuadraticEscape.orbit c (n+1) 0).im =
      2 * (QuadraticEscape.orbit c n 0).re *
      (QuadraticEscape.orbit c n 0).im + c.im := by
  constructor <;>
    simp only [QuadraticEscape.orbit, pow_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem openStage_open (n : ℕ) : IsOpen (openStage n) := by
  induction n with
  | zero => exact isOpen_lt continuous_norm continuous_const
  | succ n ih =>
    exact ih.inter (isOpen_lt (critical_continuous (n+1)).norm continuous_const)

theorem openStage_subset (n : ℕ) : openStage n ⊆ stage n := by
  induction n with
  | zero =>
    intro c hc
    change ‖c‖ < 4 at hc
    change ‖c‖ ≤ 4
    exact hc.le
  | succ n ih =>
    intro c hc
    refine ⟨ih hc.1, ?_⟩
    change ‖QuadraticEscape.orbit c (n+1) 0‖ ≤ 5
    exact le_of_lt (show ‖QuadraticEscape.orbit c (n+1) 0‖ < 5 from hc.2)

theorem parameter_in_openStage (n : ℕ) : parameterSet ⊆ openStage n := by
  intro c hc
  have hb := parameter_bounds hc
  induction n with
  | zero => exact hb.1.trans_lt (by norm_num)
  | succ n ih => exact ⟨ih, (hb.2 (n+1)).trans_lt (by norm_num)⟩

theorem stage_limit : (⋂ n, stage n) = parameterSet := by
  apply Subset.antisymm
  · intro c hc
    refine ⟨5, ?_⟩
    intro n
    cases n with
    | zero => simp [QuadraticEscape.orbit]
    | succ n => exact (mem_iInter.mp hc (n+1)).2
  · intro c hc
    exact mem_iInter.mpr fun n => openStage_subset n (parameter_in_openStage n hc)

theorem stage_padding (n : ℕ) : (⋂ i, stage i) ⊆ interior (stage n) := by
  rw [stage_limit]
  exact (parameter_in_openStage n).trans
    ((subset_interior_iff_isOpen.mpr (openStage_open n)).trans
      (interior_mono (openStage_subset n)))

/-- Actual MLC, equivalent to the two-clock all-scale condition. -/
theorem actual_mlc_iff : LocallyConnectedSpace parameterSet ↔ PersistentJoin stage := by
  rw [← stage_limit]
  exact (persistent_iff_locallyConnected stage stage_antitone stage_compact stage_padding).symm

def dyadic (k : ℕ) : ℝ := (1/2)^k

def DyadicPersistent (A : ℕ → Set X) : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, ∀ n : ℕ, ∃ m ≥ n, StageTest A (dyadic k) (dyadic j) n m

theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by
  unfold dyadic
  positivity

theorem dyadic_below (r : ℝ) (hr : 0 < r) : ∃ k : ℕ, dyadic k < r := by
  have ht : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
  have he : ∀ᶠ k in atTop, dyadic k < r := ht.eventually (Iio_mem_nhds hr)
  exact he.exists

theorem persistent_iff_dyadic (A : ℕ → Set X) (ha : Antitone A) :
    PersistentJoin A ↔ DyadicPersistent A := by
  constructor
  · intro h k
    obtain ⟨δ, hδ, hh⟩ := h (dyadic k) (dyadic_pos k)
    obtain ⟨j, hj⟩ := dyadic_below δ hδ
    refine ⟨j, ?_⟩
    intro n
    obtain ⟨m, hm, htest⟩ := hh n
    exact ⟨m, hm, stageTest_mono A ha le_rfl hj.le le_rfl le_rfl htest⟩
  · intro h r hr
    obtain ⟨k, hk⟩ := dyadic_below r hr
    obtain ⟨j, hj⟩ := h k
    refine ⟨dyadic j, dyadic_pos j, ?_⟩
    intro n
    obtain ⟨m, hm, htest⟩ := hj n
    exact ⟨m, hm, stageTest_mono A ha hk.le le_rfl le_rfl le_rfl htest⟩

/-- Four alternating integer quantifiers over finite polynomial sublevel
questions. Decidability of the individual semialgebraic tests is an external
real algebraic geometry fact, not an implemented Lean decision procedure. -/
theorem actual_mlc_iff_dyadic :
    LocallyConnectedSpace parameterSet ↔ DyadicPersistent stage :=
  actual_mlc_iff.trans (persistent_iff_dyadic stage stage_antitone)

/-- A detached satellite at distance t from a core of radius t/2 cannot
join the core, however small t is. The separation is geometric. -/
theorem ghost_disconnected (t : ℝ) (ht : 0 < t) :
    t ∉ connectedComponentIn (Icc (-t/2) (t/2) ∪ {t}) 0 := by
  intro h
  let S : Set ℝ := Icc (-t/2) (t/2) ∪ {t}
  let C := connectedComponentIn S 0
  have h0 : (0 : ℝ) ∈ C := mem_connectedComponentIn
    (Or.inl ⟨by linarith, by linarith⟩)
  have hcover : C ⊆ Iio (3*t/4) ∪ Ioi (3*t/4) := by
    intro z hz
    rcases connectedComponentIn_subset S 0 hz with hz | hz
    · exact Or.inl (by change z < 3*t/4; linarith [hz.2])
    · have he : z = t := hz
      exact Or.inr (by change 3*t/4 < z; linarith)
  obtain ⟨z, _, hzL, hzR⟩ :=
    (show IsPreconnected C from isPreconnected_connectedComponentIn)
      _ _ isOpen_Iio isOpen_Ioi hcover
      ⟨0, h0, by change (0:ℝ) < 3*t/4; linarith⟩
      ⟨t, h, by change 3*t/4 < t; linarith⟩
  change z < 3*t/4 at hzL
  change 3*t/4 < z at hzR
  linarith

def ghostStage (n : ℕ) : Set ℝ :=
  Icc (-(dyadic n)/2) (dyadic n/2) ∪ {dyadic n}

theorem ghostStage_compact (n : ℕ) : IsCompact (ghostStage n) :=
  isCompact_Icc.union isCompact_singleton

theorem ghostStage_antitone : Antitone ghostStage := by
  apply antitone_nat_of_succ_le
  intro n z hz
  have he : dyadic (n+1) = dyadic n/2 := by
    unfold dyadic
    rw [pow_succ]
    ring
  have hp := dyadic_pos n
  rcases hz with hz | hz
  · left
    change -(dyadic (n+1))/2 ≤ z ∧ z ≤ dyadic (n+1)/2 at hz
    change -(dyadic n)/2 ≤ z ∧ z ≤ dyadic n/2
    rw [he] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · have hz' : z = dyadic (n+1) := hz
    left
    change -(dyadic n)/2 ≤ z ∧ z ≤ dyadic n/2
    rw [hz', he]
    exact ⟨by linarith, le_rfl⟩

theorem ghostStage_limit : (⋂ n, ghostStage n) = {0} := by
  ext z
  constructor
  · intro hz
    change z = 0
    by_contra hne
    obtain ⟨n, hn⟩ := dyadic_below |z| (abs_pos.mpr hne)
    have hs := mem_iInter.mp hz n
    have hpos := dyadic_pos n
    rcases hs with hs | hs
    · have h := abs_le.mpr (show -(dyadic n) ≤ z ∧ z ≤ dyadic n from
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact (not_lt_of_ge h) hn
    · have h : z = dyadic n := hs
      rw [h, abs_of_pos hpos] at hn
      exact (lt_irrefl _) hn
  · intro hz
    have h : z = 0 := hz
    subst z
    apply mem_iInter.mpr
    intro n
    exact Or.inl ⟨by linarith [dyadic_pos n], by linarith [dyadic_pos n]⟩

theorem ghostStage_padding (n : ℕ) :
    (⋂ i, ghostStage i) ⊆ interior (ghostStage n) := by
  rw [ghostStage_limit]
  intro x hx
  have he : x = 0 := hx
  subst x
  have hpos := dyadic_pos n
  have hI : (0 : ℝ) ∈ Ioo (-(dyadic n)/2) (dyadic n/2) :=
    ⟨by linarith, by linarith⟩
  have hsub : Ioo (-(dyadic n)/2) (dyadic n/2) ⊆ ghostStage n := by
    intro y hy
    exact Or.inl ⟨hy.1.le, hy.2.le⟩
  exact ((subset_interior_iff_isOpen.mpr isOpen_Ioo).trans (interior_mono hsub)) hI

/-- One extra survival step suffices on the adversarial exhaustion. -/
theorem ghost_two_clock_succeeds : PersistentJoin ghostStage := by
  intro r hr
  refine ⟨r, hr, fun n => ⟨n+1, Nat.le_succ n, ?_⟩⟩
  intro x hx y hy hxy
  have he : dyadic (n+1) = dyadic n/2 := by
    unfold dyadic
    rw [pow_succ]
    ring
  let I : Set ℝ := Icc (-(dyadic n)/2) (dyadic n/2)
  have hpos := dyadic_pos n
  have hsub : ghostStage (n+1) ⊆ I := by
    intro z hz
    rcases hz with hz | hz
    · change -(dyadic (n+1))/2 ≤ z ∧ z ≤ dyadic (n+1)/2 at hz
      change -(dyadic n)/2 ≤ z ∧ z ≤ dyadic n/2
      rw [he] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · have hz' : z = dyadic (n+1) := hz
      change -(dyadic n)/2 ≤ z ∧ z ≤ dyadic n/2
      rw [hz', he]
      exact ⟨by linarith, le_rfl⟩
  have hp : IsPreconnected (I ∩ closedBall x r) :=
    ((convex_Icc (-(dyadic n)/2) (dyadic n/2)).inter
      (convex_closedBall x r)).isPreconnected
  exact hp.subset_connectedComponentIn ⟨hsub hx, mem_closedBall_self hr.le⟩
    (show I ∩ closedBall x r ⊆ ghostStage n ∩ closedBall x r from
      fun _ hz => ⟨Or.inl hz.1, hz.2⟩)
    ⟨hsub hy, by change dist y x ≤ r; rw [dist_comm]; exact hxy.le⟩

/-- The one-clock replacement is false even for a singleton limit of
decreasing compact sets. This holds at every positive joining radius. -/
theorem ghost_one_clock_fails (r δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ¬ StageTest ghostStage r δ n n := by
  obtain ⟨n, hn⟩ := dyadic_below δ hδ
  refine ⟨n, ?_⟩
  intro h
  have h0 : (0 : ℝ) ∈ ghostStage n :=
    Or.inl ⟨by linarith [dyadic_pos n], by linarith [dyadic_pos n]⟩
  have ht : dyadic n ∈ ghostStage n := Or.inr rfl
  have hdist : dist (0 : ℝ) (dyadic n) < δ := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (dyadic_pos n)]
    exact hn
  have hj := h 0 h0 (dyadic n) ht hdist
  exact ghost_disconnected (dyadic n) (dyadic_pos n)
    (connectedComponentIn_mono 0 inter_subset_left hj)

end
end LoopsPersistentParameterJoins
