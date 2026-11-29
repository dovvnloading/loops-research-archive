import PrimeEndImpressionDecomposition
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# All-depth exterior trace from finite native source data

The actual closed selected pullbacks and their shift identities are the
proved DIRECT_DECORATION_PULLBACK_COMPACTIFICATION. The normalized exterior
chart is the imported DOUADY_HUBBARD_QL_EXTERNAL_PRIME_END_EXACTNESS and
proved PRIME_END_RETURN. The root and first-letter ray/equipotential traces
are the finite geometric data of imported KL_DECORATION_ESCAPE_PUZZLE and
proved FIRST_DECORATION_SCALE_ESCAPE_ATLAS. No higher-depth angular trace,
angular transport, sector mesh, cofinality, or impression is an input.
-/

namespace NativePrimeEndFiniteTrace

open Set Metric Filter Topology QuadraticEscape LoopsDecorationCriticalCycle

noncomputable section

abbrev NativeAngle := UnitAddCircle

def returnAngle (q : ℕ) (θ : NativeAngle) : NativeAngle := (2:ℕ)^q • θ

def degree (q : ℕ) : ℝ := (2:ℝ)^q

theorem returnAngle_continuous (q : ℕ) : Continuous (returnAngle q) := by
  have hn (n : ℕ) : Continuous (fun θ : NativeAngle => n • θ) := by
    induction n with
    | zero =>
      simpa only [zero_nsmul] using
        (continuous_const : Continuous (fun _ : NativeAngle => (0 : NativeAngle)))
    | succ n ih =>
      have h : Continuous (fun θ : NativeAngle => n • θ + θ) :=
        ih.add (continuous_id : Continuous (fun θ : NativeAngle => θ))
      simpa only [succ_nsmul] using h
  exact hn (2^q)

theorem degree_pos (q : ℕ) : 0 < degree q := by
  unfold degree
  positivity

theorem degree_ge_two (q : ℕ) (hq : 0 < q) : 2 ≤ degree q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hp : ∀ k : ℕ, (1:ℝ) ≤ (2:ℝ)^k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      linarith
  unfold degree
  rw [pow_succ]
  linarith [hp k]

def height (H : ℝ) (q n : ℕ) : ℝ := H * (1 / degree q)^n

theorem height_pos (H : ℝ) (q n : ℕ) (hH : 0 < H) : 0 < height H q n := by
  unfold height
  exact mul_pos hH (pow_pos (div_pos (by norm_num) (degree_pos q)) n)

theorem height_scale (H : ℝ) (q n : ℕ) :
    degree q * height H q (n+1) = height H q n := by
  have hd : degree q ≠ 0 := (degree_pos q).ne'
  have he : degree q * (1 / degree q) = 1 := by field_simp [hd]
  unfold height
  rw [pow_succ]
  calc
    degree q * (H * ((1 / degree q)^n * (1 / degree q))) =
        (H * (1 / degree q)^n) * (degree q * (1 / degree q)) := by ring
    _ = H * (1 / degree q)^n := by rw [he, mul_one]

theorem height_antitone (H : ℝ) (q : ℕ) (hH : 0 < H) (hq : 0 < q) :
    Antitone (height H q) := by
  apply antitone_nat_of_succ_le
  intro n
  have hd := degree_ge_two q hq
  have hp := height_pos H q (n+1) hH
  have he := height_scale H q n
  have hm := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ degree q by linarith) hp.le
  simpa only [one_mul,he] using hm

theorem height_small (H : ℝ) (q : ℕ) (hH : 0 < H) (hq : 0 < q) :
    ∀ ε > 0, ∃ n, height H q n < ε := by
  have hnon : 0 ≤ 1 / degree q := (div_pos (by norm_num) (degree_pos q)).le
  have hlt : 1 / degree q < 1 := (div_lt_iff₀ (degree_pos q)).2 (by
    have hd := degree_ge_two q hq
    linarith)
  have ht : Tendsto (fun n : ℕ => (1 / degree q)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnon hlt
  have ht' : Tendsto (height H q) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => H * (1 / degree q)^n) atTop (𝓝 0)
    simpa only [mul_zero] using (tendsto_const_nhds (x := H)).mul ht
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht' ε he
  have hn := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (height_pos H q N hH)] at hn
  exact ⟨N,hn⟩

/-- Angular membership is defined by the finite first-letter footprint
and the forward return. Depth is the first index and the tail offset
is the second index. -/
def angles (q : ℕ) (root : Set NativeAngle) (B : Bool → Set NativeAngle)
    (ω : ℕ → Bool) : ℕ → ℕ → Set NativeAngle
  | 0, _ => root
  | n+1, a => B (ω a) ∩ returnAngle q ⁻¹' angles q root B ω n (a+1)

/-- Source inputs only: the two finite angular trace formulas and the
actual physical selected branch identities. In particular no all-depth
angular incidence or interiority premise occurs in this record. -/
structure NativeData where
  c : ℂ
  q : ℕ
  qPos : 0 < q
  H : ℝ
  hH : 0 < H
  ω : ℕ → Bool
  Q : ℕ → ℕ → Set ℂ
  ψ : NativeAngle × ℝ → ℂ
  root : Set NativeAngle
  B : Bool → Set NativeAngle
  chartInj : InjOn ψ {u | 0 < u.2}
  chartCover : ψ '' {u | 0 < u.2} = (filledLocus c)ᶜ
  conj : ∀ θ h, 0 < h →
    orbit c q (ψ (θ,h)) = ψ (returnAngle q θ, degree q * h)
  rootTrace : ∀ a, Q 0 a \ filledLocus c =
    ψ '' PrimeEndSectorFilters.trace root (height H q 0)
  branchTrace : ∀ a, Q 1 a \ filledLocus c =
    ψ '' PrimeEndSectorFilters.trace (B (ω a)) (height H q 1)
  selected : ∀ n a, Q (n+1) a = Q 1 a ∩ orbit c q ⁻¹' Q n (a+1)
  onto : ∀ n a, orbit c q '' Q (n+1) a = Q n (a+1)
  injective : ∀ n a, InjOn (orbit c q) (Q (n+1) a)
  branchSub : ∀ b, B b ⊆ root
  rootCompact : IsCompact root
  branchCompact : ∀ b, IsCompact (B b)
  rootNonempty : root.Nonempty
  QClosed : ∀ n a, IsClosed (Q n a)
  QRegular : ∀ n a, Q n a ⊆ closure (interior (Q n a))
  filledEmptyInterior : interior (filledLocus c) = ∅

namespace NativeData

def A (N : NativeData) (n a : ℕ) : Set NativeAngle :=
  angles N.q N.root N.B N.ω n a

def limit (N : NativeData) (a : ℕ) : Set NativeAngle := ⋂ n, N.A n a

theorem chart_exterior (N : NativeData) (θ : NativeAngle) (h : ℝ) (hh : 0 < h) :
    N.ψ (θ,h) ∉ filledLocus N.c := by
  change N.ψ (θ,h) ∈ (filledLocus N.c)ᶜ
  rw [← N.chartCover]
  exact ⟨(θ,h),hh,rfl⟩

theorem chart_mem_iff (N : NativeData) (Q : Set ℂ) (C : Set NativeAngle) (H : ℝ)
    (ht : Q \ filledLocus N.c = N.ψ '' PrimeEndSectorFilters.trace C H)
    (θ : NativeAngle) (h : ℝ) (hh : 0 < h) :
    N.ψ (θ,h) ∈ Q ↔ θ ∈ C ∧ h ≤ H := by
  constructor
  · intro hm
    have hout : N.ψ (θ,h) ∈ Q \ filledLocus N.c := ⟨hm,N.chart_exterior θ h hh⟩
    rw [ht] at hout
    obtain ⟨p,hp,he⟩ := hout
    have hp' : p = (θ,h) := N.chartInj hp.2.1 hh he
    rw [hp'] at hp
    exact ⟨hp.1,hp.2.2⟩
  · rintro ⟨ha,hb⟩
    have hm : N.ψ (θ,h) ∈ Q \ filledLocus N.c := by
      rw [ht]
      exact ⟨(θ,h),⟨ha,hh,hb⟩,rfl⟩
    exact hm.1

theorem chart_trace_of_mem (N : NativeData) (Q : Set ℂ) (C : Set NativeAngle) (H : ℝ)
    (hm : ∀ θ h, 0 < h → (N.ψ (θ,h) ∈ Q ↔ θ ∈ C ∧ h ≤ H)) :
    Q \ filledLocus N.c = N.ψ '' PrimeEndSectorFilters.trace C H := by
  apply Subset.antisymm
  · intro z hz
    have hout : z ∈ N.ψ '' {u | 0 < u.2} := by
      rw [N.chartCover]
      exact hz.2
    obtain ⟨p,hp,rfl⟩ := hout
    have h := (hm p.1 p.2 hp).1 hz.1
    exact ⟨p,⟨h.1,hp,h.2⟩,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hm p.1 p.2 hp.2.1).2 ⟨hp.1,hp.2.2⟩,
      N.chart_exterior p.1 p.2 hp.2.1⟩

/-- The exact exterior of every actual closed cylinder follows from
the finite ray/equipotential data and the actual selected preimage.
Neither the deeper angular trace nor the sector offsets are assumed. -/
theorem physical_trace (N : NativeData) :
    ∀ n a, N.Q n a \ filledLocus N.c =
      N.ψ '' PrimeEndSectorFilters.trace (N.A n a) (height N.H N.q n) := by
  intro n
  induction n with
  | zero => exact N.rootTrace
  | succ n ih =>
    intro a
    apply N.chart_trace_of_mem
    intro θ h hh
    rw [N.selected n a]
    change (N.ψ (θ,h) ∈ N.Q 1 a ∧ orbit N.c N.q (N.ψ (θ,h)) ∈ N.Q n (a+1)) ↔
      θ ∈ N.A (n+1) a ∧ h ≤ height N.H N.q (n+1)
    rw [N.chart_mem_iff _ _ _ (N.branchTrace a) θ h hh, N.conj θ h hh,
      N.chart_mem_iff _ _ _ (ih (a+1)) _ _ (mul_pos (degree_pos N.q) hh)]
    have hscale : degree N.q * h ≤ height N.H N.q n ↔ h ≤ height N.H N.q (n+1) := by
      rw [← height_scale N.H N.q n]
      constructor
      · intro hm
        by_contra hn
        exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) (degree_pos N.q))
      · intro hm
        exact mul_le_mul_of_nonneg_left hm (degree_pos N.q).le
    rw [hscale]
    change ((θ ∈ N.B (N.ω a) ∧ h ≤ height N.H N.q 1) ∧
      (returnAngle N.q θ ∈ N.A n (a+1) ∧ h ≤ height N.H N.q (n+1))) ↔
      ((θ ∈ N.B (N.ω a) ∧ returnAngle N.q θ ∈ N.A n (a+1)) ∧
        h ≤ height N.H N.q (n+1))
    constructor
    · rintro ⟨⟨hb,_⟩,⟨hs,hh'⟩⟩
      exact ⟨⟨hb,hs⟩,hh'⟩
    · rintro ⟨⟨hb,hs⟩,hh'⟩
      exact ⟨⟨hb,hh'.trans ((height_antitone N.H N.q N.hH N.qPos) (by omega : 1 ≤ n+1))⟩,
        ⟨hs,hh'⟩⟩

theorem angles_compact (N : NativeData) : ∀ n a, IsCompact (N.A n a) := by
  intro n
  induction n with
  | zero => intro a; exact N.rootCompact
  | succ n ih =>
    intro a
    change IsCompact (N.B (N.ω a) ∩ returnAngle N.q ⁻¹' N.A n (a+1))
    exact (N.branchCompact _).inter_right ((ih (a+1)).isClosed.preimage
      (returnAngle_continuous N.q))

theorem angles_step_subset (N : NativeData) : ∀ n a, N.A (n+1) a ⊆ N.A n a := by
  intro n
  induction n with
  | zero =>
    intro a x hx
    exact N.branchSub (N.ω a) hx.1
  | succ n ih =>
    intro a x hx
    exact ⟨hx.1,ih (a+1) hx.2⟩

theorem angles_antitone (N : NativeData) (a : ℕ) : Antitone (fun n => N.A n a) :=
  antitone_nat_of_succ_le (fun n => N.angles_step_subset n a)

/-- This is the actual angular branch bijection of the physical trace
just derived, using the existing polynomial exterior-image theorem. -/
theorem angular_bij (N : NativeData) (n a : ℕ) :
    BijOn (returnAngle N.q) (N.A (n+1) a) (N.A n (a+1)) := by
  apply quadratic_angular_branch_bijOn N.c N.q (returnAngle N.q) N.ψ
    (N.A (n+1) a) (N.A n (a+1)) (height N.H N.q (n+1))
    (height_pos N.H N.q (n+1) N.hH) N.chartInj
    (fun u hu => N.conj u.1 u.2 hu)
    (N.Q (n+1) a) (N.Q n (a+1)) (N.physical_trace (n+1) a) _
    (N.onto n a) (N.injective n a)
  change N.Q n (a+1) \ filledLocus N.c =
    N.ψ '' PrimeEndSectorFilters.trace (N.A n (a+1))
      (degree N.q * height N.H N.q (n+1))
  rw [height_scale]
  exact N.physical_trace n (a+1)

theorem angles_nonempty (N : NativeData) : ∀ n a, (N.A n a).Nonempty := by
  intro n
  induction n with
  | zero => intro a; exact N.rootNonempty
  | succ n ih =>
    intro a
    obtain ⟨x,hx⟩ := ih (a+1)
    obtain ⟨y,hy,_⟩ := (N.angular_bij n a).2.2 hx
    exact ⟨y,hy⟩

theorem limit_nonempty (N : NativeData) (a : ℕ) : (N.limit a).Nonempty := by
  let C := fun n => N.A n a
  have hd : Directed (· ⊇ ·) C := by
    intro i j
    exact ⟨max i j,N.angles_antitone a (le_max_left i j),N.angles_antitone a (le_max_right i j)⟩
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hd (fun n => N.angles_nonempty n a) (fun n => N.angles_compact n a)
    (fun n => (N.angles_compact n a).isClosed)

theorem limit_shift (N : NativeData) (a : ℕ) :
    BijOn (returnAngle N.q) (N.limit a) (N.limit (a+1)) := by
  have he : (⋂ n, N.A (n+1) a) = N.limit a := by
    ext x
    constructor
    · intro hx
      apply mem_iInter.mpr
      intro n
      exact (N.angles_antitone a (Nat.le_succ n)) (mem_iInter.mp hx n)
    · intro hx
      exact mem_iInter.mpr (fun n => mem_iInter.mp hx (n+1))
  have hm (n : ℕ) : returnAngle N.q '' N.A (n+1) a = N.A n (a+1) := by
    apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      exact (N.angular_bij n a).1 hx
    · intro y hy
      obtain ⟨x,hx,he⟩ := (N.angular_bij n a).2.2 hy
      exact ⟨x,hx,he⟩
  have hb := nested_angular_bijOn (returnAngle N.q)
    (fun n => N.A (n+1) a) (fun n => N.A n (a+1))
    (fun i j hij => N.angles_antitone a (Nat.succ_le_succ hij))
    (N.angular_bij 0 a).2.1 hm
  rw [he] at hb
  exact hb

theorem limit_iterate_maps (N : NativeData) (a k : ℕ) :
    MapsTo ((returnAngle N.q)^[k]) (N.limit a) (N.limit (a+k)) := by
  induction k generalizing a with
  | zero =>
    intro x hx
    simpa using hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    have hm := ih (a+1) ((N.limit_shift a).1 hx)
    rw [show a+1+k = a+(k+1) by omega] at hm
    exact hm

theorem limit_in_root (N : NativeData) (a : ℕ) :
    N.limit a ⊆ N.root := fun _ hx => mem_iInter.mp hx 0

theorem limit_in_branch (N : NativeData) (a : ℕ) :
    N.limit a ⊆ N.B (N.ω a) := fun _ hx => (mem_iInter.mp hx 1).1

theorem limit_subsingleton_tail (N : NativeData) (h : (N.limit 0).Subsingleton) :
    ∀ a, (N.limit a).Subsingleton := by
  intro a
  induction a with
  | zero => exact h
  | succ a ih =>
    intro x hx y hy
    obtain ⟨u,hu,hux⟩ := (N.limit_shift a).2.2 hx
    obtain ⟨v,hv,hvy⟩ := (N.limit_shift a).2.2 hy
    exact hux.symm.trans ((congrArg (returnAngle N.q) (ih hu hv)).trans hvy)

/-- Mutual angular trace cofinality gives equality of the actual full
prime-end impression and the nested physical end, without a landing or
singleton physical-fiber hypothesis. Regular closedness and empty
interior of the filled locus supply the physical closure equality. -/
theorem cofinal_impression (N : NativeData) (a : ℕ) (θ : NativeAngle)
    (h : PrimeEndSectorFilters.Cofinal (fun n => N.A n a) (height N.H N.q) θ) :
    PrimeEndImpressionDecomposition.fullImpression N.ψ θ = ⋂ n, N.Q n a := by
  have hcl (n : ℕ) : closure (N.ψ '' PrimeEndSectorFilters.trace (N.A n a)
      (height N.H N.q n)) = N.Q n a := by
    rw [← N.physical_trace]
    exact PrimeEndImpressionDecomposition.quadratic_exterior_closure_of_regular_closed
      N.c (N.Q n a) (N.QClosed n a) (N.QRegular n a) N.filledEmptyInterior
  apply Subset.antisymm
  · intro z hz
    apply mem_iInter.mpr
    intro n
    obtain ⟨ε,he,hs⟩ := h.2 n
    rw [← hcl n]
    exact closure_mono (image_mono hs) (hz ε he)
  · intro z hz ε he
    obtain ⟨n,hn⟩ := h.1 ε he
    have hz' : z ∈ closure (N.ψ '' PrimeEndSectorFilters.trace (N.A n a)
        (height N.H N.q n)) := by
      rw [hcl n]
      exact mem_iInter.mp hz n
    exact closure_mono (image_mono hn) hz'


/-- Exact positive-class clause of the corrected ledger row on the actual
physical traces. No sector or boundary table is needed once the root and
first-level ray-cut identities are obtained from the native KL source.
The finite-reset criterion is a further way to establish the left side. -/
theorem actual_singleton_interior_iff (N : NativeData) (a : ℕ) (θ : NativeAngle) :
    (N.limit a = {θ} ∧ ∀ n, θ ∈ interior (N.A n a)) ↔
    (∀ ε > 0, ∃ n, N.Q n a \ filledLocus N.c ⊆
      N.ψ '' PrimeEndSectorFilters.wedge θ ε) ∧
    (∀ n, ∃ ε > 0, N.ψ '' PrimeEndSectorFilters.wedge θ ε ⊆
      N.Q n a \ filledLocus N.c) ∧
    PrimeEndImpressionDecomposition.fullImpression N.ψ θ = ⋂ n, N.Q n a := by
  constructor
  · rintro ⟨he,hi⟩
    have hm : θ ∈ N.limit a := by rw [he]; exact mem_singleton θ
    have hc : PrimeEndSectorFilters.Cofinal (fun n => N.A n a) (height N.H N.q) θ := by
      apply (PrimeEndSectorFilters.whole_trace_cofinal_iff
        (fun n => N.A n a) (height N.H N.q) θ
        (fun n => N.angles_compact n a) (N.angles_antitone a)
        (fun n => height_pos N.H N.q n N.hH)
        (height_antitone N.H N.q N.hH N.qPos)
        (height_small N.H N.q N.hH N.qPos) hm).2
      exact ⟨he,fun n => Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hi n))⟩
    refine ⟨?_,?_,N.cofinal_impression a θ hc⟩
    · intro ε hε
      obtain ⟨n,hn⟩ := hc.1 ε hε
      exact ⟨n,by rw [N.physical_trace]; exact image_mono hn⟩
    · intro n
      obtain ⟨ε,hε,hn⟩ := hc.2 n
      exact ⟨ε,hε,by rw [N.physical_trace]; exact image_mono hn⟩
  · rintro ⟨hf,hr,_⟩
    have hc : PrimeEndSectorFilters.Cofinal (fun n => N.A n a) (height N.H N.q) θ := by
      constructor
      · intro ε hε
        obtain ⟨n,hn⟩ := hf ε hε
        refine ⟨n,?_⟩
        intro p hp
        have hm : N.ψ p ∈ N.Q n a \ filledLocus N.c := by
          rw [N.physical_trace]
          exact ⟨p,hp,rfl⟩
        obtain ⟨u,hu,he⟩ := hn hm
        have h : u = p := N.chartInj hu.2.1 hp.2.1 he
        simpa only [h] using hu
      · intro n
        obtain ⟨ε,hε,hn⟩ := hr n
        refine ⟨ε,hε,?_⟩
        intro p hp
        have hm := hn (show N.ψ p ∈ N.ψ '' PrimeEndSectorFilters.wedge θ ε from ⟨p,hp,rfl⟩)
        rw [N.physical_trace] at hm
        obtain ⟨u,hu,he⟩ := hm
        have h : u = p := N.chartInj hu.2.1 hp.2.1 he
        simpa only [h] using hu
    have hm : θ ∈ N.limit a := by
      apply mem_iInter.mpr
      intro n
      obtain ⟨ε,hε,hs⟩ := hc.2 n
      have hp : (θ,ε/2) ∈ PrimeEndSectorFilters.wedge θ ε :=
        ⟨by simpa [Metric.mem_ball] using hε,by linarith,by linarith⟩
      exact (hs hp).1
    obtain ⟨he,hi⟩ := (PrimeEndSectorFilters.whole_trace_cofinal_iff
      (fun n => N.A n a) (height N.H N.q) θ
      (fun n => N.angles_compact n a) (N.angles_antitone a)
      (fun n => height_pos N.H N.q n N.hH)
      (height_antitone N.H N.q N.hH N.qPos)
      (height_small N.H N.q N.hH N.qPos) hm).1 hc
    exact ⟨he,fun n => mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr (hi n))⟩

end NativeData
end
end NativePrimeEndFiniteTrace
