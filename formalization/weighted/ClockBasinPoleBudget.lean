import Mathlib
import QuadraticEscape

/-!
# Pole transport from locally bounded comparison defects

This is independent of the polynomial-clock decomposition and the
special exterior recursion.  It concerns actual filled quadratic
Julia sets, arbitrary reduced rational charts, and locally bounded
ordinary-value defects.  The defects need not be zero.
-/

namespace ClockBasinPoleBudget

open Polynomial Set Filter Topology
noncomputable section
set_option maxHeartbeats 4000000
local instance : DecidableEq ℂ := Classical.decEq _

abbrev P := Polynomial ℂ
abbrev green := QuadraticEscape.escape

structure Chart where
  num : P
  den : P
  den_ne_zero : den ≠ 0
  reduced : IsCoprime num den

def value (M : Chart) (z : ℂ) : ℂ := M.num.eval z / M.den.eval z

def poleFreeFilled (c : ℂ) (M : Chart) : Prop :=
  ∀ z : ℂ, green c z = 0 → M.den.eval z ≠ 0

/-- Rational normalization H(z)=z+O(1/z) at infinity, stated algebraically. -/
def Normalized (M : Chart) : Prop :=
  ∃ u : P, M.num = X*M.den+u ∧ (u=0 ∨ u.natDegree < M.den.natDegree)

def error (c d : ℂ) (M N : Chart) (z : ℂ) : ℂ :=
  value N (z^2+c)-(value M z)^2-d

/-- Only local boundedness on regular points near each escaping point.
There is no global bound, no smallness, and no equality hypothesis. -/
def LocallyBoundedError (c d : ℂ) (M N : Chart) : Prop :=
  ∀ a : ℂ, 0 < green c a → ∃ r E : ℝ, 0 < r ∧
    ∀ z : ℂ, dist z a < r → 0 < green c z →
      M.den.eval z ≠ 0 → N.den.eval (z^2+c) ≠ 0 →
      ‖error c d M N z‖ ≤ E

def UniformError (c d : ℂ) (M N : Chart) (E : ℝ) : Prop :=
  ∀ z : ℂ, 0 < green c z → M.den.eval z ≠ 0 →
    N.den.eval (z^2+c) ≠ 0 → ‖error c d M N z‖ ≤ E

theorem uniform_to_local {c d : ℂ} {M N : Chart} {E : ℝ}
    (h : UniformError c d M N E) : LocallyBoundedError c d M N := by
  intro a ha
  exact ⟨1,E,by norm_num,fun z _ hz hm hn => h z hz hm hn⟩

def poles (M : Chart) : Finset ℂ := M.den.roots.toFinset

theorem mem_poles (M : Chart) (z : ℂ) :
    z ∈ poles M ↔ M.den.eval z = 0 := by
  classical
  simp [poles,Polynomial.mem_roots M.den_ne_zero,Polynomial.IsRoot]

theorem pole_count_le_degree (M : Chart) : (poles M).card ≤ M.den.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' M.den)

theorem numerator_nonzero_at_pole (M : Chart) (z : ℂ) (h : M.den.eval z=0) :
    M.num.eval z ≠ 0 := by
  intro hz
  obtain ⟨a,b,hab⟩ := M.reduced
  have he := congrArg (fun p : P => p.eval z) hab
  simp [hz,h] at he

def cross (c d : ℂ) (M N : Chart) (z : ℂ) : ℂ :=
  N.num.eval (z^2+c)*(M.den.eval z)^2 -
    ((M.num.eval z)^2+d*(M.den.eval z)^2)*N.den.eval (z^2+c)

def scale (c : ℂ) (M N : Chart) (z : ℂ) : ℝ :=
  ‖M.den.eval z‖^2 * ‖N.den.eval (z^2+c)‖

theorem cross_continuous (c d : ℂ) (M N : Chart) : Continuous (cross c d M N) := by
  have hf : Continuous (fun z : ℂ => z^2+c) := (continuous_id.pow 2).add continuous_const
  unfold cross
  exact ((N.num.continuous.comp hf).mul (M.den.continuous.pow 2)).sub
    (((M.num.continuous.pow 2).add (continuous_const.mul (M.den.continuous.pow 2))).mul
      (N.den.continuous.comp hf))

theorem scale_continuous (c : ℂ) (M N : Chart) : Continuous (scale c M N) := by
  have hf : Continuous (fun z : ℂ => z^2+c) := (continuous_id.pow 2).add continuous_const
  unfold scale
  exact (M.den.continuous.norm.pow 2).mul (N.den.continuous.comp hf).norm

theorem cross_eq_error (c d : ℂ) (M N : Chart) (z : ℂ)
    (hm : M.den.eval z ≠ 0) (hn : N.den.eval (z^2+c) ≠ 0) :
    cross c d M N z =
      error c d M N z*((M.den.eval z)^2*N.den.eval (z^2+c)) := by
  unfold cross error value
  field_simp [hm,hn]
  <;> ring

theorem cross_bound_regular (c d : ℂ) (M N : Chart) (z : ℂ) (E : ℝ)
    (hm : M.den.eval z ≠ 0) (hn : N.den.eval (z^2+c) ≠ 0)
    (h : ‖error c d M N z‖ ≤ E) :
    ‖cross c d M N z‖ ≤ E*scale c M N z := by
  rw [cross_eq_error c d M N z hm hn,norm_mul,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def approach (a : ℂ) (n : ℕ) : ℂ := a+1/((n:ℂ)+1)

theorem approach_tends (a : ℂ) : Tendsto (approach a) atTop (𝓝 a) := by
  unfold approach
  simpa using
    (tendsto_const_nhds (x:=a)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ))

theorem approach_injective (a : ℂ) : Function.Injective (approach a) := by
  intro n m h
  unfold approach at h
  have he := add_left_cancel h
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hh : (m:ℂ)+1=(n:ℂ)+1 := by
    field_simp [hn,hm] at he
    exact he
  exact_mod_cast add_right_cancel hh.symm

/-- The approach sequence eventually avoids every zero of a nonzero polynomial. -/
theorem eventually_nonroot (p : P) (hp : p ≠ 0) (a : ℂ) :
    ∀ᶠ n : ℕ in atTop, p.eval (approach a n) ≠ 0 := by
  classical
  have hf : Tendsto (approach a) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (approach_injective a).tendsto_cofinite
  have he : ∀ᶠ z : ℂ in cofinite, p.eval z ≠ 0 := by
    rw [Filter.eventually_cofinite]
    apply (p.roots.toFinset.finite_toSet).subset
    intro z hz
    have hz' : p.eval z=0 := not_ne_iff.mp hz
    simpa [Polynomial.mem_roots hp,Polynomial.IsRoot] using hz'
  exact hf.eventually he

theorem comp_quadratic_nonzero (p : P) (hp : p ≠ 0) (c : ℂ) :
    p.comp (X^2+C c) ≠ 0 := by
  intro hz
  rcases Polynomial.comp_eq_zero_iff.mp hz with hp' | h
  · exact hp hp'
  · have he := congrArg natDegree h.2
    simp at he

/-- Local boundedness of the ordinary defect forces the homogeneous
cross residual to vanish at either kind of pole.  The estimate is
passed through a sequence of regular actual exterior points. -/
theorem cross_zero_at_escape_pole (c d : ℂ) (M N : Chart)
    (h : LocallyBoundedError c d M N) (a : ℂ) (ha : 0 < green c a)
    (hp : M.den.eval a=0 ∨ N.den.eval (a^2+c)=0) :
    cross c d M N a=0 := by
  obtain ⟨r,E,hr,hE⟩ := h a ha
  have ht := approach_tends a
  have hgreen : Continuous (fun z : ℂ => green c z) :=
    QuadraticEscape.escape_continuous.comp (continuous_const.prodMk continuous_id)
  have hEsc : ∀ᶠ n : ℕ in atTop, 0 < green c (approach a n) :=
    (hgreen.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds ha)
  have hNear : ∀ᶠ n : ℕ in atTop, dist (approach a n) a < r :=
    ht.eventually (Metric.ball_mem_nhds a hr)
  have hM := eventually_nonroot M.den M.den_ne_zero a
  have hN' := eventually_nonroot (N.den.comp (X^2+C c))
    (comp_quadratic_nonzero N.den N.den_ne_zero c) a
  have hN : ∀ᶠ n : ℕ in atTop, N.den.eval ((approach a n)^2+c) ≠ 0 := by
    filter_upwards [hN'] with n hn
    simpa [eval_comp] using hn
  have he : ∀ᶠ n : ℕ in atTop,
      ‖cross c d M N (approach a n)‖ ≤ E*scale c M N (approach a n) := by
    filter_upwards [hEsc,hNear,hM,hN] with n hes hnr hm hn
    exact cross_bound_regular c d M N _ E hm hn (hE _ hnr hes hm hn)
  have hleft : Tendsto (fun n => ‖cross c d M N (approach a n)‖) atTop
      (𝓝 ‖cross c d M N a‖) :=
    (cross_continuous c d M N).norm.continuousAt.tendsto.comp ht
  have hright : Tendsto (fun n => E*scale c M N (approach a n)) atTop
      (𝓝 (E*scale c M N a)) :=
    ((continuous_const.mul (scale_continuous c M N)).continuousAt.tendsto).comp ht
  have hb := le_of_tendsto_of_tendsto hleft hright he
  have hs : scale c M N a=0 := by
    rcases hp with hp | hp <;> simp [scale,hp]
  rw [hs,mul_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

/-- The core pole transport law. It needs local boundedness only, not
a globally small error or an exact rational transition. -/
theorem pole_pullback (c d : ℂ) (M N : Chart)
    (hm : poleFreeFilled c M) (hn : poleFreeFilled c N)
    (h : LocallyBoundedError c d M N) (z : ℂ) :
    z ∈ poles M ↔ z^2+c ∈ poles N := by
  rw [mem_poles,mem_poles]
  by_cases hz : green c z=0
  · have h1 := hm z hz
    have hf : green c (z^2+c)=0 := by
      unfold green at hz ⊢
      rw [QuadraticEscape.escape_step,hz,mul_zero]
    have h2 := hn _ hf
    simp [h1,h2]
  · have hEsc : 0 < green c z :=
      lt_of_le_of_ne (QuadraticEscape.escape_nonneg c z) (Ne.symm hz)
    constructor
    · intro h1
      have he := cross_zero_at_escape_pole c d M N h z hEsc (Or.inl h1)
      have he' : (M.num.eval z)^2*N.den.eval (z^2+c)=0 := by
        simpa [cross,h1] using he
      exact (mul_eq_zero.mp he').resolve_left (pow_ne_zero 2
        (numerator_nonzero_at_pole M z h1))
    · intro h2
      have he := cross_zero_at_escape_pole c d M N h z hEsc (Or.inr h2)
      have he' : N.num.eval (z^2+c)*(M.den.eval z)^2=0 := by
        simpa [cross,h2] using he
      have hsq := (mul_eq_zero.mp he').resolve_left
        (numerator_nonzero_at_pole N (z^2+c) h2)
      by_contra hne
      exact pow_ne_zero 2 hne hsq

def root (c w : ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (w-c) (by norm_num : 0<(2:ℕ)))

theorem root_sq (c w : ℂ) : (root c w)^2=w-c :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (w-c) (by norm_num : 0<(2:ℕ)))

theorem root_ne_zero (c w : ℂ) (h : w ≠ c) : root c w ≠ 0 := by
  intro hz
  have he := root_sq c w
  rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  exact h (sub_eq_zero.mp he.symm)

def signedRoot (c w : ℂ) (s : Bool) : ℂ :=
  if s then root c w else -root c w

theorem signed_image (c w : ℂ) (s : Bool) : (signedRoot c w s)^2+c=w := by
  cases s <;> simp [signedRoot,root_sq] <;> ring

theorem signed_injective (c w : ℂ) (hw : w ≠ c) :
    Function.Injective (signedRoot c w) := by
  intro s t he
  have hr := root_ne_zero c w hw
  cases s <;> cases t
  · rfl
  · simp [signedRoot] at he
    exfalso
    apply hr
    linear_combination -(1/2:ℂ)*he
  · simp only [signedRoot,Bool.false_eq_true,if_false,if_true] at he
    exfalso
    apply hr
    linear_combination (1/2:ℂ)*he
  · rfl

theorem critical_value_not_pole (c : ℂ) (hc : green c 0=0)
    (N : Chart) (hn : poleFreeFilled c N) (w : ℂ) (hw : w ∈ poles N) :
    w ≠ c := by
  intro h
  subst w
  have hc' : green c c=0 := by
    simpa [hc] using QuadraticEscape.escape_step c 0
  exact hn c hc' ((mem_poles N c).mp hw)

/-- The two signs over each target pole form an exact bijection with
source poles. No ramified branch or collapsed count is allowed. -/
theorem pole_count_double (c d : ℂ) (hc : green c 0=0)
    (M N : Chart) (hm : poleFreeFilled c M) (hn : poleFreeFilled c N)
    (h : LocallyBoundedError c d M N) :
    (poles M).card=2*(poles N).card := by
  classical
  let F : Bool × ↥(poles N) → ↥(poles M) := fun p =>
    ⟨signedRoot c p.2.val p.1, (pole_pullback c d M N hm hn h _).mpr
      (by rw [signed_image]; exact p.2.property)⟩
  have hF : Function.Injective F := by
    rintro ⟨s,w⟩ ⟨t,v⟩ he
    have hval : signedRoot c w.val s=signedRoot c v.val t :=
      congrArg Subtype.val he
    have hwv : w=v := by
      apply Subtype.ext
      calc
        w.val=(signedRoot c w.val s)^2+c := (signed_image c w.val s).symm
        _=(signedRoot c v.val t)^2+c := by rw [hval]
        _=v.val := signed_image c v.val t
    subst v
    have hst := signed_injective c w.val
      (critical_value_not_pole c hc N hn w.val w.property) hval
    subst t
    rfl
  have hsurj : Function.Surjective F := by
    intro z
    let w : ↥(poles N) := ⟨z.val^2+c,
      (pole_pullback c d M N hm hn h z.val).mp z.property⟩
    have hsq : (root c w.val)^2=z.val^2 := by
      rw [root_sq]
      dsimp [w]
      ring
    have he : (z.val-root c w.val)*(z.val+root c w.val)=0 := by
      linear_combination -hsq
    rcases mul_eq_zero.mp he with he | he
    · refine ⟨(true,w),Subtype.ext ?_⟩
      simpa [F,signedRoot] using (sub_eq_zero.mp he).symm
    · refine ⟨(false,w),Subtype.ext ?_⟩
      have hh : z.val= -root c w.val := eq_neg_of_add_eq_zero_left he
      simpa [F,signedRoot] using hh.symm
  have he := Fintype.card_congr (Equiv.ofBijective F ⟨hF,hsurj⟩)
  simpa using he.symm

/-- A whole finite chain has an exact exponential census of distinct
finite poles, despite allowing arbitrary bounded local residuals. -/
theorem pole_count_chain (c d : ℂ) (hc : green c 0=0)
    (L : ℕ) (p : ℕ → Chart)
    (hp : ∀ i≤L, poleFreeFilled c (p i))
    (h : ∀ i<L, LocallyBoundedError c d (p i) (p (i+1))) :
    (poles (p 0)).card=2^L*(poles (p L)).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    have he := ih (fun i hi => hp i (by omega)) (fun i hi => h i (by omega))
    have hh := pole_count_double c d hc (p L) (p (L+1))
      (hp L (by omega)) (hp (L+1) (by omega)) (h L (by omega))
    rw [he,hh,pow_succ]
    ring

theorem subthreshold_pole_free (c d : ℂ) (hc : green c 0=0)
    (L : ℕ) (p : ℕ → Chart)
    (hp : ∀ i≤L, poleFreeFilled c (p i))
    (h : ∀ i<L, LocallyBoundedError c d (p i) (p (i+1)))
    (hcap : (p 0).den.natDegree < 2^L) :
    ∀ j≤L, poles (p j)=∅ := by
  have hcount := pole_count_chain c d hc L p hp h
  have hterminal : (poles (p L)).card=0 := by
    by_contra hn
    have hpos : 1 ≤ (poles (p L)).card := by omega
    have hh := Nat.mul_le_mul_left (2^L) hpos
    rw [mul_one,← hcount] at hh
    exact (not_le_of_gt hcap) (hh.trans (pole_count_le_degree (p 0)))
  rw [hterminal,mul_zero] at hcount
  intro j hj
  have he := pole_count_chain c d hc j p (fun i hi => hp i (by omega))
    (fun i hi => h i (by omega))
  rw [hcount] at he
  have hn := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (by decide))
  exact Finset.card_eq_zero.mp hn

theorem no_poles_constant_den (M : Chart) (h : poles M=∅) :
    M.den.natDegree=0 := by
  by_contra hn
  have hd : M.den.degree ≠ 0 := by
    rw [degree_eq_natDegree M.den_ne_zero]
    exact_mod_cast hn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root M.den hd
  have hp := (mem_poles M z).mpr hz
  rw [h] at hp
  exact Finset.notMem_empty z hp

theorem normalized_no_poles_identity (M : Chart) (hn : Normalized M)
    (hp : poles M=∅) (z : ℂ) : value M z=z := by
  obtain ⟨u,he,hu⟩ := hn
  have hd := no_poles_constant_den M hp
  have hu0 : u=0 := by
    rcases hu with h | h
    · exact h
    · omega
  have hb : M.den.eval z≠0 := by
    intro hz
    have hz' := (mem_poles M z).mpr hz
    rw [hp] at hz'
    exact Finset.notMem_empty z hz'
  unfold value
  rw [he,hu0,add_zero,eval_mul,eval_X]
  exact mul_div_cancel_right₀ _ hb

/-- Main quantitative endpoint: local boundedness near poles, a
subthreshold initial denominator degree, and a single ordinary
error observation at the first edge suffice. -/
theorem normalized_budget_error (c d : ℂ) (hc : green c 0=0)
    (L : ℕ) (hL : 0<L) (p : ℕ → Chart)
    (hp : ∀ i≤L, poleFreeFilled c (p i))
    (h : ∀ i<L, LocallyBoundedError c d (p i) (p (i+1)))
    (hn : ∀ i≤L, Normalized (p i))
    (hcap : (p 0).den.natDegree<2^L)
    (z : ℂ) (E : ℝ) (he : ‖error c d (p 0) (p 1) z‖≤E) :
    ‖c-d‖≤E := by
  have hfree := subthreshold_pole_free c d hc L p hp h hcap
  have h0 := normalized_no_poles_identity (p 0) (hn 0 (by omega)) (hfree 0 (by omega))
  have h1 := normalized_no_poles_identity (p 1) (hn 1 (by omega)) (hfree 1 (by omega))
  simpa only [error,h0,h1,add_sub_cancel_left] using he

/-- A stationary normalized rational comparison cannot hide the
parameter by any number or multiplicity of poles. -/
theorem stationary_error (c d : ℂ) (hc : green c 0=0)
    (M : Chart) (hp : poleFreeFilled c M) (hn : Normalized M)
    (h : LocallyBoundedError c d M M) (z : ℂ) :
    error c d M M z=c-d := by
  have he := pole_count_double c d hc M M hp hp h
  have hzero : (poles M).card=0 := by omega
  have hid := normalized_no_poles_identity M hn (Finset.card_eq_zero.mp hzero)
  simp [error,hid]

end
end ClockBasinPoleBudget
