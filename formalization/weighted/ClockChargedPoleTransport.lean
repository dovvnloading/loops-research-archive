import ClockBasinPoleBudget
import QuadraticMixedSusceptibilityMLC
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Charged pole transport

An unmatched source pole or unmatched target preimage forces an actual
pole of the canonically reduced transition error.  The count is therefore
robust even when local boundedness fails at finitely many points.
-/

namespace ClockBasinPoleBudget

open Polynomial Set Filter Topology
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
local instance : DecidableEq ℂ := Classical.decEq _

def fpoly (c : ℂ) : P := X^2+C c

def defectNum (c d : ℂ) (M N : Chart) : P :=
  (N.num.comp (fpoly c))*M.den^2 -
    (M.num^2+C d*M.den^2)*(N.den.comp (fpoly c))

def defectDen (c : ℂ) (M N : Chart) : P :=
  M.den^2*(N.den.comp (fpoly c))

theorem defectDen_nonzero (c : ℂ) (M N : Chart) : defectDen c M N≠0 :=
  mul_ne_zero (pow_ne_zero 2 M.den_ne_zero)
    (comp_quadratic_nonzero N.den N.den_ne_zero c)

def defectRat (c d : ℂ) (M N : Chart) : RatFunc ℂ :=
  algebraMap P (RatFunc ℂ) (defectNum c d M N) /
    algebraMap P (RatFunc ℂ) (defectDen c M N)

def defectChart (c d : ℂ) (M N : Chart) : Chart :=
  let q := defectRat c d M N
  ⟨q.num,q.denom,RatFunc.denom_ne_zero q,RatFunc.isCoprime_num_denom q⟩

def defects (c d : ℂ) (M N : Chart) : Finset ℂ := poles (defectChart c d M N)

theorem defect_reduced_identity (c d : ℂ) (M N : Chart) (z : ℂ) :
    (defectChart c d M N).num.eval z *
        ((M.den.eval z)^2*N.den.eval (z^2+c)) =
      cross c d M N z * (defectChart c d M N).den.eval z := by
  have h : (defectChart c d M N).num*defectDen c M N =
      defectNum c d M N*(defectChart c d M N).den :=
    (RatFunc.num_mul_eq_mul_denom_iff (defectDen_nonzero c M N)).mpr rfl
  have he := congrArg (fun p : P => p.eval z) h
  simpa [defectNum,defectDen,fpoly,cross,eval_comp] using he

theorem defect_regular_value (c d : ℂ) (M N : Chart) (z : ℂ)
    (hm : M.den.eval z≠0) (hn : N.den.eval (z^2+c)≠0) :
    (defectChart c d M N).den.eval z≠0 ∧
      value (defectChart c d M N) z=error c d M N z := by
  have hh := defect_reduced_identity c d M N z
  have hs : (M.den.eval z)^2*N.den.eval (z^2+c)≠0 :=
    mul_ne_zero (pow_ne_zero 2 hm) hn
  have hd : (defectChart c d M N).den.eval z≠0 := by
    intro hz
    rw [hz,mul_zero] at hh
    exact (numerator_nonzero_at_pole (defectChart c d M N) z hz)
      ((mul_eq_zero.mp hh).resolve_right hs)
  refine ⟨hd,?_⟩
  rw [cross_eq_error c d M N z hm hn] at hh
  unfold value
  apply (div_eq_iff hd).mpr
  apply mul_right_cancel₀ hs
  calc
    _ = (defectChart c d M N).num.eval z *
        ((M.den.eval z)^2*N.den.eval (z^2+c)) := rfl
    _ = _ := by rw [hh]; ring

def preChart (c : ℂ) (N : Chart) : Chart :=
  ⟨1,N.den.comp (fpoly c),comp_quadratic_nonzero N.den N.den_ne_zero c,
    isCoprime_one_left⟩

def prePoles (c : ℂ) (N : Chart) : Finset ℂ := poles (preChart c N)

theorem mem_prePoles (c : ℂ) (N : Chart) (z : ℂ) :
    z ∈ prePoles c N ↔ z^2+c ∈ poles N := by
  rw [prePoles,mem_poles,mem_poles]
  simp [preChart,fpoly,eval_comp]

/-- The mismatch is charged to the actual reduced defect denominator.
Spurious common factors of the raw denominator are not counted. -/
theorem missing_source_charged (c d : ℂ) (M N : Chart) (z : ℂ)
    (hM : z ∉ poles M) (hN : z ∈ prePoles c N) : z ∈ defects c d M N := by
  rw [mem_prePoles,mem_poles] at hN
  have hm : M.den.eval z≠0 := fun he => hM ((mem_poles M z).mpr he)
  have hc : cross c d M N z≠0 := by
    simpa [cross,hN] using
      (mul_ne_zero (numerator_nonzero_at_pole N _ hN) (pow_ne_zero 2 hm))
  have he := defect_reduced_identity c d M N z
  rw [hN,mul_zero,mul_zero] at he
  exact (mem_poles (defectChart c d M N) z).mpr
    ((mul_eq_zero.mp he.symm).resolve_left hc)

theorem excess_source_charged (c d : ℂ) (M N : Chart) (z : ℂ)
    (hM : z ∈ poles M) (hN : z ∉ prePoles c N) : z ∈ defects c d M N := by
  rw [mem_poles] at hM
  have hn : N.den.eval (z^2+c)≠0 :=
    fun he => hN ((mem_prePoles c N z).mpr ((mem_poles N _).mpr he))
  have hc : cross c d M N z≠0 := by
    simpa [cross,hM] using
      (mul_ne_zero (pow_ne_zero 2 (numerator_nonzero_at_pole M z hM)) hn)
  have he := defect_reduced_identity c d M N z
  simp only [hM,zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero] at he
  exact (mem_poles (defectChart c d M N) z).mpr
    ((mul_eq_zero.mp he.symm).resolve_left hc)

/-- Full symmetric difference inclusion, without any small-error or
holomorphy requirement. -/
theorem mismatch_subset_defects (c d : ℂ) (M N : Chart) :
    ((poles M \ prePoles c N) ∪ (prePoles c N \ poles M)) ⊆ defects c d M N := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hz
    exact excess_source_charged c d M N z hm hn
  · obtain ⟨hn,hm⟩ := Finset.mem_sdiff.mp hz
    exact missing_source_charged c d M N z hm hn

/-- Binary preimage census for any reduced chart regular on the actual
filled set of a quadratic with bounded critical orbit. -/
theorem prePoles_count (c : ℂ) (hc : green c 0=0)
    (N : Chart) (hn : poleFreeFilled c N) :
    (prePoles c N).card=2*(poles N).card := by
  classical
  let F : Bool × ↥(poles N) → ↥(prePoles c N) := fun p =>
    ⟨signedRoot c p.2.val p.1, (mem_prePoles c N _).mpr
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
    let w : ↥(poles N) := ⟨z.val^2+c,(mem_prePoles c N z.val).mp z.property⟩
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

/-- Both directions of the charged pole inequality. In particular
2 a_next ≤ a_current + b and a_current ≤ 2 a_next + b. -/
theorem charged_pole_counts (c d : ℂ) (hc : green c 0=0)
    (M N : Chart) (hn : poleFreeFilled c N) :
    2*(poles N).card ≤ (poles M).card+(defects c d M N).card ∧
      (poles M).card ≤ 2*(poles N).card+(defects c d M N).card := by
  have ha : prePoles c N ⊆ poles M ∪ defects c d M N := by
    intro z hz
    by_cases hm : z ∈ poles M
    · exact Finset.mem_union.mpr (Or.inl hm)
    · exact Finset.mem_union.mpr (Or.inr (missing_source_charged c d M N z hm hz))
  have hb : poles M ⊆ prePoles c N ∪ defects c d M N := by
    intro z hz
    by_cases hn : z ∈ prePoles c N
    · exact Finset.mem_union.mpr (Or.inl hn)
    · exact Finset.mem_union.mpr (Or.inr (excess_source_charged c d M N z hz hn))
  have h1 := (Finset.card_le_card ha).trans (Finset.card_union_le _ _)
  have h2 := (Finset.card_le_card hb).trans (Finset.card_union_le _ _)
  rw [prePoles_count c hc N hn] at h1 h2
  exact ⟨h1,h2⟩

theorem stationary_defect_pole_cost (c d : ℂ) (hc : green c 0=0)
    (M : Chart) (hm : poleFreeFilled c M) :
    (poles M).card≤(defects c d M M).card := by
  have h := (charged_pole_counts c d hc M M hm).1
  omega

def chargedSum (c d : ℂ) (p : ℕ → Chart) (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, 2^j*(defects c d (p j) (p (j+1))).card

/-- Exact exponentially weighted defect budget along the chain. -/
theorem charged_chain (c d : ℂ) (hc : green c 0=0) (p : ℕ → Chart)
    (L : ℕ) (hp : ∀ i≤L, poleFreeFilled c (p i)) :
    2^L*(poles (p L)).card≤(poles (p 0)).card+chargedSum c d p L := by
  induction L with
  | zero => simp [chargedSum]
  | succ L ih =>
    have h1 := ih (fun i hi => hp i (by omega))
    have h2 := (charged_pole_counts c d hc (p L) (p (L+1))
      (hp (L+1) (by omega))).1
    calc
      _ = 2^L*(2*(poles (p (L+1))).card) := by rw [pow_succ]; ring
      _ ≤ 2^L*((poles (p L)).card+(defects c d (p L) (p (L+1))).card) :=
        Nat.mul_le_mul_left _ h2
      _ = 2^L*(poles (p L)).card+2^L*(defects c d (p L) (p (L+1))).card := by ring
      _ ≤ ((poles (p 0)).card+chargedSum c d p L)+
          2^L*(defects c d (p L) (p (L+1))).card :=
        Nat.add_le_add_right h1 _
      _ = _ := by simp [chargedSum,Finset.sum_range_succ,add_assoc]

/-- If at most half a target pole population is charged per edge, the
remaining exponential factor is at least 3/2, rather than 2. -/
theorem half_charge_step (c d : ℂ) (hc : green c 0=0) (M N : Chart)
    (hn : poleFreeFilled c N) (h : 2*(defects c d M N).card≤(poles N).card) :
    3*(poles N).card≤2*(poles M).card := by
  have he := (charged_pole_counts c d hc M N hn).1
  omega

theorem half_charge_chain (c d : ℂ) (hc : green c 0=0) (p : ℕ → Chart)
    (L : ℕ) (hp : ∀ i≤L, poleFreeFilled c (p i))
    (h : ∀ j<L, 2*(defects c d (p j) (p (j+1))).card≤(poles (p (j+1))).card) :
    3^L*(poles (p L)).card≤2^L*(poles (p 0)).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    have he := ih (fun i hi => hp i (by omega)) (fun i hi => h i (by omega))
    have hh := half_charge_step c d hc (p L) (p (L+1))
      (hp (L+1) (by omega)) (h L (by omega))
    calc
      _ = 3^L*(3*(poles (p (L+1))).card) := by rw [pow_succ]; ring
      _ ≤ 3^L*(2*(poles (p L)).card) := Nat.mul_le_mul_left _ hh
      _ = 2*(3^L*(poles (p L)).card) := by ring
      _ ≤ 2*(2^L*(poles (p 0)).card) := Nat.mul_le_mul_left _ he
      _ = _ := by rw [pow_succ]; ring

theorem empty_backwards_half_charge (c d : ℂ) (hc : green c 0=0)
    (p : ℕ → Chart) (L : ℕ) (hp : ∀ i≤L, poleFreeFilled c (p i))
    (h : ∀ j<L, 2*(defects c d (p j) (p (j+1))).card≤(poles (p (j+1))).card)
    (hL : poles (p L)=∅) :
    ∀ j≤L, poles (p j)=∅ := by
  induction L with
  | zero =>
    intro j hj
    have he : j = 0 := by omega
    subst j
    exact hL
  | succ L ih =>
    have hz : (poles (p (L+1))).card=0 := Finset.card_eq_zero.mpr hL
    have hd := h L (by omega)
    have he := (charged_pole_counts c d hc (p L) (p (L+1))
      (hp (L+1) (by omega))).2
    have hprev : poles (p L)=∅ := Finset.card_eq_zero.mp (by omega)
    intro j hj
    by_cases ht : j=L+1
    · subst j; exact hL
    · exact ih (fun i hi => hp i (by omega)) (fun i hi => h i (by omega))
        hprev j (by omega)

/-- A tolerant, varying-horizon rigidity criterion. Actual defect poles
are allowed, but not enough to hide the binary inverse population. -/
theorem half_charge_rigidity (c d : ℂ) (hc : green c 0=0) (p : ℕ → Chart)
    (L : ℕ) (hL : 0<L) (hp : ∀ i≤L, poleFreeFilled c (p i))
    (h : ∀ j<L, 2*(defects c d (p j) (p (j+1))).card≤(poles (p (j+1))).card)
    (hn : ∀ i≤L, Normalized (p i))
    (hcap : 2^L*(p 0).den.natDegree<3^L)
    (z : ℂ) (E : ℝ) (he : ‖error c d (p 0) (p 1) z‖≤E) : ‖c-d‖≤E := by
  have hcount := half_charge_chain c d hc p L hp h
  have hterm : poles (p L)=∅ := by
    apply Finset.card_eq_zero.mp
    by_contra hzero
    have hp1 : 1≤(poles (p L)).card := by omega
    have hh := Nat.mul_le_mul_left (3^L) hp1
    rw [mul_one] at hh
    have hbound := (hh.trans hcount).trans
      (Nat.mul_le_mul_left (2^L) (pole_count_le_degree (p 0)))
    exact (not_le_of_gt hcap) hbound
  have hf := empty_backwards_half_charge c d hc p L hp h hterm
  have h0 := normalized_no_poles_identity (p 0) (hn 0 (by omega)) (hf 0 (by omega))
  have h1 := normalized_no_poles_identity (p 1) (hn 1 (by omega)) (hf 1 (by omega))
  simpa [error,h0,h1] using he

/-- The actual parameter-fiber endpoint, using a varying horizon and
degree, with no fixed finite-dimensional compactness assumption. -/
def ChargedCompare (c d : ℂ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ (L : ℕ) (p : ℕ → Chart) (z : ℂ),
    0<L ∧ (∀ i≤L, poleFreeFilled c (p i)) ∧
    (∀ j<L, 2*(defects c d (p j) (p (j+1))).card≤(poles (p (j+1))).card) ∧
    (∀ i≤L, Normalized (p i)) ∧ 2^L*(p 0).den.natDegree<3^L ∧
    ‖error c d (p 0) (p 1) z‖≤ε

theorem charged_compare_rigid (c d : ℂ) (hc : green c 0=0)
    (h : ChargedCompare c d) : c=d := by
  by_contra hcd
  have hpos : 0<‖c-d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd)
  obtain ⟨L,p,z,hL,hp,he,hn,hcap,hε⟩ := h (‖c-d‖/2) (by linarith)
  have hb := half_charge_rigidity c d hc p L hL hp he hn hcap z _ hε
  linarith

abbrev ActualM := QuadraticMixedSusceptibility.mandelbrot

theorem charged_singleton_fiber {Y : Type*} (q : ActualM → Y)
    (c : ActualM) (h : ∀ d : ActualM, q d=q c → ChargedCompare (c:ℂ) (d:ℂ)) :
    q ⁻¹' ({q c}:Set Y)={c} := by
  have hc : green (c:ℂ) 0=0 :=
    (QuadraticEscape.escape_zero_iff_bounded _ _).mpr c.property
  ext d
  constructor
  · intro hd
    have he : q d=q c := hd
    exact Set.mem_singleton_iff.mpr
      (Subtype.ext (charged_compare_rigid (c:ℂ) (d:ℂ) hc (h d he)).symm)
  · intro hd
    have he : d=c := hd
    subst d
    rfl

theorem charged_connected_basis {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    (q : ActualM → Y) (hq : Continuous q) (hs : Function.Surjective q)
    (hf : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    (c : ActualM) (h : ∀ d : ActualM, q d=q c → ChargedCompare (c:ℂ) (d:ℂ)) :
    ∀ U ∈ 𝓝 c, ∃ V : Set ActualM,
      V ⊆ U ∧ IsOpen V ∧ c ∈ V ∧ IsConnected V :=
  LoopsQuadraticMonotoneFiberTopology.connected_open_basis_of_singleton_fiber
    q hq hs hf c (charged_singleton_fiber q c h)

end
end ClockBasinPoleBudget
