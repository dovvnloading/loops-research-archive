import NativePrimeEndFiniteTrace

/-!
# Native ordinary cofinality via finite synchronization

Only first-level sector arcs, their actual affine inverse offsets and parent
incidences, and the finite dividing-ray portrait are additional inputs.
These are the ray-puzzle data of KL_DECORATION_ESCAPE_PUZZLE and
FIRST_DECORATION_SCALE_ESCAPE_ATLAS; the sectorwise inverse formula is
the source geometry of DYADIC_BOTTCHER_EXTERNAL_TRACE_ISOMETRY.
All deeper traces and all angular shift bijections are derived in
NativePrimeEndFiniteTrace using DIRECT_DECORATION_PULLBACK_COMPACTIFICATION.

The finite checks below define a restricted source-certified class.
Neither a late-reset hypothesis nor a surviving interior angle is supplied
by an open ledger row. A reset is a finite, checkable parent-map condition
on the address, and its cofinality consequence is proved.
-/

namespace NativePrimeEndFiniteReset

open Set Metric Filter Topology QuadraticEscape
open NativePrimeEndFiniteTrace
open LoopsDecorationCriticalCycle

noncomputable section

def affineLift (q : ℕ) (k : ℤ) (t : ℝ) : NativeAngle :=
  (((t+(k:ℝ))/degree q : ℝ) : NativeAngle)

theorem return_affineLift (q : ℕ) (k : ℤ) (t : ℝ) :
    returnAngle q (affineLift q k t) = (t : NativeAngle) := by
  unfold returnAngle affineLift
  rw [← AddCircle.coe_nsmul]
  have hc : (((2:ℕ)^q : ℕ) : ℝ) = degree q := by simp [degree]
  have hd : degree q ≠ 0 := (degree_pos q).ne'
  have he : (2:ℕ)^q • ((t+(k:ℝ))/degree q) = t+(k:ℝ) := by
    rw [nsmul_eq_mul,hc]
    field_simp [hd]
  rw [he, AddCircle.coe_add]
  have hz : ((k:ℝ) : NativeAngle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨k,by simp [zsmul_eq_mul]⟩
  rw [hz,add_zero]

theorem circle_dist_le_one (x y : NativeAngle) : dist x y ≤ 1 := by
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period (p := (1:ℝ)) (x := x-y) (by norm_num)
  norm_num at h
  linarith

/-- The actual quotient-circle distance contracts on a selected affine
sector lift. The source real lift of a root arc has width at most a
half turn, so the quotient distance there equals the real separation. -/
theorem affineLift_contract (q : ℕ) (hq : 0 < q) (k : ℤ) (l r x y : ℝ)
    (hw : r-l ≤ 1/2) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    dist (affineLift q k x) (affineLift q k y) ≤
      (1/2:ℝ) * dist (x : NativeAngle) (y : NativeAngle) := by
  have habs : |x-y| ≤ 1/2 := abs_le.mpr
    ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hdist : dist (x : NativeAngle) (y : NativeAngle) = |x-y| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (by norm_num)).2
      (by simpa using habs)
  have hf : 1 / degree q ≤ (1/2:ℝ) :=
    (div_le_iff₀ (degree_pos q)).2 (by
      have hd := degree_ge_two q hq
      linarith)
  calc
    dist (affineLift q k x) (affineLift q k y) =
        ‖((((x+(k:ℝ))/degree q-(y+(k:ℝ))/degree q : ℝ)) : NativeAngle)‖ := by
          unfold affineLift
          rw [dist_eq_norm, ← AddCircle.coe_sub]
    _ ≤ ‖(x+(k:ℝ))/degree q-(y+(k:ℝ))/degree q‖ :=
      QuotientAddGroup.norm_mk_le_norm
    _ = (1 / degree q)*|x-y| := by
      rw [Real.norm_eq_abs, show (x+(k:ℝ))/degree q-(y+(k:ℝ))/degree q =
        (x-y)/degree q by ring, abs_div, abs_of_pos (degree_pos q)]
      ring
    _ ≤ (1/2:ℝ)*|x-y| := mul_le_mul_of_nonneg_right hf (abs_nonneg _)
    _ = _ := by rw [hdist]

/-- The finite source sector table. Each inverse arc is given by its
actual lift integer, and its containing root sector is recorded. No
all-depth sector labels, mesh estimate, or angular bijection are inputs. -/
structure SectorTable (N : NativeData) where
  s : ℕ
  S : Fin s → Set NativeAngle
  l : Fin s → ℝ
  r : Fin s → ℝ
  arc : ∀ j, S j = (fun t : ℝ => (t : NativeAngle)) '' Icc (l j) (r j)
  width : ∀ j, r j-l j ≤ 1/2
  cover : N.root = ⋃ j, S j
  compact : ∀ j, IsCompact (S j)
  nonempty : ∀ j, (S j).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  parent : Bool → Fin s → Fin s
  offset : Bool → Fin s → ℤ
  liftInBranch : ∀ b j t, t ∈ Icc (l j) (r j) →
    affineLift N.q (offset b j) t ∈ N.B b
  liftInParent : ∀ b j t, t ∈ Icc (l j) (r j) →
    affineLift N.q (offset b j) t ∈ S (parent b j)

namespace SectorTable

variable {N : NativeData}

theorem sector_in_root (T : SectorTable N) (j : Fin T.s) : T.S j ⊆ N.root := by
  intro x hx
  rw [T.cover]
  exact mem_iUnion.mpr ⟨j,hx⟩

/-- First-letter angular injectivity derived from the physical return
forces the actual inverse point to equal the tabulated affine lift.
The finite table is not used as a substitute for the physical orbit. -/
theorem lift_point (T : SectorTable N) (a : ℕ) (j : Fin T.s) (x : NativeAngle)
    (hx : x ∈ N.A 1 a) (hD : returnAngle N.q x ∈ T.S j) :
    ∃ t ∈ Icc (T.l j) (T.r j), returnAngle N.q x = (t : NativeAngle) ∧
      x = affineLift N.q (T.offset (N.ω a) j) t := by
  have hroot := T.sector_in_root j hD
  rw [T.arc j] at hD
  obtain ⟨t,ht,he⟩ := hD
  let y := affineLift N.q (T.offset (N.ω a) j) t
  have hmap : returnAngle N.q y = returnAngle N.q x :=
    (return_affineLift N.q (T.offset (N.ω a) j) t).trans he
  have hy : y ∈ N.A 1 a := by
    change y ∈ N.B (N.ω a) ∧ returnAngle N.q y ∈ N.root
    exact ⟨T.liftInBranch (N.ω a) j t ht,hmap.symm ▸ hroot⟩
  have hxy : x = y := (N.angular_bij 0 a).2.1 hx hy hmap.symm
  exact ⟨t,ht,he.symm,hxy⟩

theorem first_parent (T : SectorTable N) (a : ℕ) (j : Fin T.s) (x : NativeAngle)
    (hx : x ∈ N.A 1 a) (hD : returnAngle N.q x ∈ T.S j) :
    x ∈ T.S (T.parent (N.ω a) j) := by
  obtain ⟨t,ht,_,he⟩ := T.lift_point a j x hx hD
  rw [he]
  exact T.liftInParent (N.ω a) j t ht

theorem first_pair_contract (T : SectorTable N) (a : ℕ) (j : Fin T.s) (x y : NativeAngle)
    (hx : x ∈ N.A 1 a) (hy : y ∈ N.A 1 a)
    (hDx : returnAngle N.q x ∈ T.S j) (hDy : returnAngle N.q y ∈ T.S j) :
    dist x y ≤ (1/2:ℝ)*dist (returnAngle N.q x) (returnAngle N.q y) := by
  obtain ⟨u,hu,huD,hxu⟩ := T.lift_point a j x hx hDx
  obtain ⟨v,hv,hvD,hyv⟩ := T.lift_point a j y hy hDy
  have h := affineLift_contract N.q N.qPos (T.offset (N.ω a) j)
    (T.l j) (T.r j) u v (T.width j) hu hv
  calc
    dist x y = dist (affineLift N.q (T.offset (N.ω a) j) u)
      (affineLift N.q (T.offset (N.ω a) j) v) := by rw [← hxu,← hyv]
    _ ≤ (1/2:ℝ)*dist (u : NativeAngle) (v : NativeAngle) := h
    _ = _ := by rw [huD,hvD]

/-- The exact finite parent word, in the chronological address order. -/
def ancestor (T : SectorTable N) : ℕ → ℕ → Fin T.s → Fin T.s
  | 0, _ => id
  | n+1, a => fun j => T.parent (N.ω a) (ancestor T n (a+1) j)

theorem finite_angle_surj (N : NativeData) (n a : ℕ) :
    SurjOn ((returnAngle N.q)^[n]) (N.A n a) N.root := by
  induction n generalizing a with
  | zero =>
    intro y hy
    exact ⟨y,hy,rfl⟩
  | succ n ih =>
    intro y hy
    obtain ⟨z,hz,he⟩ := ih (a+1) hy
    obtain ⟨x,hx,hxz⟩ := (N.angular_bij n a).2.2 hz
    refine ⟨x,hx,?_⟩
    rw [Function.iterate_succ_apply,hxz]
    exact he

theorem finite_angle_maps (N : NativeData) (n a : ℕ) :
    MapsTo ((returnAngle N.q)^[n]) (N.A n a) N.root := by
  induction n generalizing a with
  | zero =>
    intro x hx
    exact hx
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    exact ih (a+1) ((N.angular_bij n a).1 hx)

theorem word_parent (T : SectorTable N) (n a : ℕ) (x : NativeAngle) (j : Fin T.s)
    (hx : x ∈ N.A n a) (hD : (returnAngle N.q)^[n] x ∈ T.S j) :
    x ∈ T.S (T.ancestor n a j) := by
  induction n generalizing a x j with
  | zero => exact hD
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hD
    have hm := ih (a+1) (returnAngle N.q x) j ((N.angular_bij n a).1 hx) hD
    exact T.first_parent a (T.ancestor n (a+1) j) x
      (N.angles_antitone a (by omega : 1 ≤ n+1) hx) hm

/-- Finite, exact synchronization test: the real footprint of a finite
block lies in one root sector precisely when the finite parent word
is constant at that sector. No infinitary angle test is hidden here. -/
theorem finite_reset_iff_constant (T : SectorTable N) (n a : ℕ) (j : Fin T.s) :
    N.A n a ⊆ T.S j ↔ ∀ i, T.ancestor n a i = j := by
  constructor
  · intro h i
    obtain ⟨z,hz⟩ := T.nonempty i
    obtain ⟨x,hx,he⟩ := finite_angle_surj N n a (T.sector_in_root i hz)
    have hp := T.word_parent n a x i hx (he.symm ▸ hz)
    by_contra hne
    exact Set.disjoint_left.mp (T.disjoint (T.ancestor n a i) j hne) hp (h hx)
  · intro h x hx
    have hD := finite_angle_maps N n a hx
    rw [T.cover] at hD
    obtain ⟨i,hi⟩ := mem_iUnion.mp hD
    have hp := T.word_parent n a x i hx hi
    rw [h i] at hp
    exact hp

def LateReset (T : SectorTable N) : Prop :=
  ∀ M : ℕ, ∃ a ≥ M, ∃ k, ∃ j : Fin T.s, ∀ i, T.ancestor k a i = j

/-- A late common sector forces two actual surviving angles into a
common root sector at every preceding shift, with explicit 2^-n
distance contraction. This derives the deeper mesh from the finite
affine inverse table, rather than assuming it as in the rank criterion. -/
theorem backward_pair_bound (T : SectorTable N) (n a : ℕ) (x y : NativeAngle)
    (j : Fin T.s) (hx : x ∈ N.limit a) (hy : y ∈ N.limit a)
    (hDx : (returnAngle N.q)^[n] x ∈ T.S j)
    (hDy : (returnAngle N.q)^[n] y ∈ T.S j) :
    ∃ i : Fin T.s, x ∈ T.S i ∧ y ∈ T.S i ∧ dist x y ≤ weight n := by
  induction n generalizing a x y j with
  | zero =>
    refine ⟨j,hDx,hDy,?_⟩
    simpa only [weight,pow_zero] using circle_dist_le_one x y
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hDx hDy
    obtain ⟨i,hi,hj,hd⟩ := ih (a+1) (returnAngle N.q x) (returnAngle N.q y) j
      ((N.limit_shift a).1 hx) ((N.limit_shift a).1 hy) hDx hDy
    have hx1 : x ∈ N.A 1 a := mem_iInter.mp hx 1
    have hy1 : y ∈ N.A 1 a := mem_iInter.mp hy 1
    have hc := T.first_pair_contract a i x y hx1 hy1 hi hj
    refine ⟨T.parent (N.ω a) i,T.first_parent a i x hx1 hi,
      T.first_parent a i y hy1 hj,?_⟩
    have hm := mul_le_mul_of_nonneg_left hd (by norm_num : 0 ≤ (1/2:ℝ))
    rw [weight_succ]
    linarith only [hc,hm]

theorem singleton_of_lateReset (T : SectorTable N) (h : T.LateReset) :
    (N.limit 0).Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hp := dist_pos.mpr hne
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp weight_tendsto (dist x y) hp
  obtain ⟨a,ha,k,j,hr⟩ := h M
  have hsub := (T.finite_reset_iff_constant k a j).2 hr
  have hx' : (returnAngle N.q)^[a] x ∈ N.limit a := by
    simpa only [Nat.zero_add] using N.limit_iterate_maps 0 a hx
  have hy' : (returnAngle N.q)^[a] y ∈ N.limit a := by
    simpa only [Nat.zero_add] using N.limit_iterate_maps 0 a hy
  obtain ⟨_,_,_,hd⟩ := T.backward_pair_bound a 0 x y j hx hy
    (hsub (mem_iInter.mp hx' k)) (hsub (mem_iInter.mp hy' k))
  have hw := hM a ha
  rw [Real.dist_eq,sub_zero,abs_of_pos (weight_pos a)] at hw
  exact (not_lt_of_ge hd) hw

/-- If the limit is a singleton, every shifted tail has a singleton
limit. Compactness and the disjoint finite root sectors give a finite
reset at each tail, not merely at arbitrarily late tails. -/
theorem lateReset_of_singleton (T : SectorTable N) (h : (N.limit 0).Subsingleton) :
    T.LateReset := by
  classical
  intro a
  obtain ⟨θ,hθ⟩ := N.limit_nonempty a
  have hs := N.limit_subsingleton_tail h a
  have he : N.limit a = {θ} := by
    apply Subset.antisymm
    · intro x hx
      exact mem_singleton_iff.mpr (hs hx hθ)
    · intro x hx
      rw [mem_singleton_iff.mp hx]
      exact hθ
  have hr := N.limit_in_root a hθ
  rw [T.cover] at hr
  obtain ⟨j,hj⟩ := mem_iUnion.mp hr
  let U : Set NativeAngle := (⋃ i : Fin T.s, if i = j then ∅ else T.S i)ᶜ
  have hclosed : IsClosed (⋃ i : Fin T.s, if i = j then ∅ else T.S i) :=
    isClosed_iUnion_of_finite (fun i => by
      by_cases hi : i = j
      · simp [hi]
      · simpa only [if_neg hi] using (T.compact i).isClosed)
  have hU : IsOpen U := hclosed.isOpen_compl
  have hθU : θ ∈ U := by
    intro hbad
    obtain ⟨i,hi⟩ := mem_iUnion.mp hbad
    by_cases hij : i = j
    · simpa [hij] using hi
    · have hmem : θ ∈ T.S i := by simpa only [if_neg hij] using hi
      exact Set.disjoint_left.mp (T.disjoint i j hij) hmem hj
  have hI : (⋂ n, N.A n a) ⊆ U := by
    change N.limit a ⊆ U
    rw [he]
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact hθU
  obtain ⟨k,hk⟩ := PrimeEndSectorFilters.compact_footprint_eventually_inside
    (fun n => N.A n a) (fun n => N.angles_compact n a) (N.angles_antitone a) U hU hI
  have hsub : N.A k a ⊆ T.S j := by
    intro x hx
    have hxroot : x ∈ N.root := N.angles_antitone a (Nat.zero_le k) hx
    rw [T.cover] at hxroot
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxroot
    by_cases hij : i = j
    · simpa only [hij] using hi
    · have hbad : x ∈ ⋃ i : Fin T.s, if i = j then ∅ else T.S i :=
        mem_iUnion.mpr ⟨i,by simpa only [if_neg hij] using hi⟩
      exact False.elim (hk hx hbad)
  exact ⟨a,le_rfl,k,j,(T.finite_reset_iff_constant k a j).1 hsub⟩

/-- Parent products depend only on the finite address block. -/
theorem ancestor_block_congr (T : SectorTable N) (n a b : ℕ)
    (h : ∀ i < n, N.ω (a+i) = N.ω (b+i)) :
    T.ancestor n a = T.ancestor n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have h0 : N.ω a = N.ω b := by simpa only [Nat.add_zero] using h 0 (by omega)
    have ht : ∀ i < n, N.ω (a+1+i) = N.ω (b+1+i) := by
      intro i hi
      rw [show a+1+i = a+(i+1) by omega,show b+1+i = b+(i+1) by omega]
      exact h (i+1) (by omega)
    have he := ih (a+1) (b+1) ht
    funext j
    change T.parent (N.ω a) (T.ancestor n (a+1) j) =
      T.parent (N.ω b) (T.ancestor n (b+1) j)
    rw [h0,he]

/-- In particular a specific finite synchronizing word occurring at
arbitrarily late positions certifies the cofinality class. This
formulation is a finite matrix/automaton test followed only by a
recurrence condition on the explicit address. -/
theorem lateReset_of_recurrent_block (T : SectorTable N) (k b : ℕ) (j : Fin T.s)
    (hreset : ∀ i, T.ancestor k b i = j)
    (hrecur : ∀ M, ∃ a ≥ M, ∀ i < k, N.ω (a+i) = N.ω (b+i)) :
    T.LateReset := by
  intro M
  obtain ⟨a,ha,h⟩ := hrecur M
  refine ⟨a,ha,k,j,?_⟩
  intro i
  rw [T.ancestor_block_congr k a b h]
  exact hreset i

end SectorTable

/-- Finite boundary information at the native source: all root and
first-letter angular boundary points are preperiodic to the dividing
fixed-point portrait F under the q-return. Its two retained left rays
are distinct, and the portrait is disjoint from the closed right piece.
This is the marked ray portrait and the attachment at alpha in
KL_DECORATION_ESCAPE_PUZZLE; no all-depth endpoint classification is
assumed. -/
structure BoundaryTable (N : NativeData) where
  F : Set NativeAngle
  fixed : ∀ x ∈ F, returnAngle N.q x = x
  noRight : Disjoint F (N.B true)
  u : NativeAngle
  v : NativeAngle
  distinct : u ≠ v
  uF : u ∈ F
  vF : v ∈ F
  uLeft : u ∈ N.B false
  vLeft : v ∈ N.B false
  rootBoundary : ∀ x ∈ N.root, x ∉ interior N.root →
    ∃ k : ℕ, (returnAngle N.q)^[k] x ∈ F
  branchBoundary : ∀ b x, x ∈ N.B b → x ∉ interior (N.B b) →
    ∃ k : ℕ, (returnAngle N.q)^[k] x ∈ F

namespace BoundaryTable

variable {N : NativeData}

theorem left_constant_member (N : NativeData) (a : ℕ)
    (hleft : ∀ k, N.ω (a+k) = false) (x : NativeAngle)
    (hx : x ∈ N.B false) (hfix : returnAngle N.q x = x) : x ∈ N.limit a := by
  apply mem_iInter.mpr
  intro n
  induction n generalizing a with
  | zero => exact N.branchSub false hx
  | succ n ih =>
    have hw : N.ω a = false := by simpa only [Nat.add_zero] using hleft 0
    change x ∈ N.B (N.ω a) ∧ returnAngle N.q x ∈ N.A n (a+1)
    refine ⟨by simpa only [hw] using hx,?_⟩
    rw [hfix]
    apply ih (a+1)
    intro k
    rw [show a+1+k = a+(k+1) by omega]
    exact hleft (k+1)

/-- Meeting the fixed dividing portrait in the limiting angular set
forces every later letter to be the left letter. -/
theorem fixed_limit_forces_left (E : BoundaryTable N) (a : ℕ) (x : NativeAngle)
    (hx : x ∈ N.limit a) (hF : x ∈ E.F) : ∀ k, N.ω (a+k) = false := by
  have hl (k : ℕ) : x ∈ N.limit (a+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using hx
    | succ k ih =>
      have hm := (N.limit_shift (a+k)).1 ih
      rw [E.fixed x hF] at hm
      simpa only [Nat.add_succ] using hm
  intro k
  have hb := N.limit_in_branch (a+k) (hl k)
  cases hw : N.ω (a+k)
  · rfl
  · exact False.elim (Set.disjoint_left.mp E.noRight hF (by simpa only [hw] using hb))

/-- An actual singleton limit cannot meet the dividing-ray portrait
at any shifted tail: that would force the two explicit left rays. -/
theorem singleton_avoids_fixed (E : BoundaryTable N) (hs : (N.limit 0).Subsingleton)
    (a : ℕ) (x : NativeAngle) (hx : x ∈ N.limit a) : x ∉ E.F := by
  intro hF
  have hl := E.fixed_limit_forces_left a x hx hF
  have hu := left_constant_member N a hl E.u E.uLeft (E.fixed E.u E.uF)
  have hv := left_constant_member N a hl E.v E.vLeft (E.fixed E.v E.vF)
  exact E.distinct (N.limit_subsingleton_tail hs a hu hv)

theorem singleton_root_interior (E : BoundaryTable N) (hs : (N.limit 0).Subsingleton)
    (a : ℕ) (x : NativeAngle) (hx : x ∈ N.limit a) : x ∈ interior N.root := by
  by_contra hn
  obtain ⟨k,hk⟩ := E.rootBoundary x (N.limit_in_root a hx) hn
  exact E.singleton_avoids_fixed hs (a+k) _ (N.limit_iterate_maps a k hx) hk

theorem singleton_branch_interior (E : BoundaryTable N) (hs : (N.limit 0).Subsingleton)
    (a : ℕ) (x : NativeAngle) (hx : x ∈ N.limit a) :
    x ∈ interior (N.B (N.ω a)) := by
  by_contra hn
  obtain ⟨k,hk⟩ := E.branchBoundary (N.ω a) x (N.limit_in_branch a hx) hn
  exact E.singleton_avoids_fixed hs (a+k) _ (N.limit_iterate_maps a k hx) hk

/-- Native endpoint elimination: singleton angular rank already forces
interiority at every finite stage. This is the missing implication in
the earlier conditional rank-plus-interiority criterion. -/
theorem singleton_all_interior (E : BoundaryTable N) (hs : (N.limit 0).Subsingleton) :
    ∀ n a x, x ∈ N.limit a → x ∈ interior (N.A n a) := by
  intro n
  induction n with
  | zero => exact E.singleton_root_interior hs
  | succ n ih =>
    intro a x hx
    let U := interior (N.B (N.ω a)) ∩ returnAngle N.q ⁻¹' interior (N.A n (a+1))
    have hU : IsOpen U := isOpen_interior.inter
      (isOpen_interior.preimage (returnAngle_continuous N.q))
    have hsub : U ⊆ N.A (n+1) a := by
      intro y hy
      exact ⟨interior_subset hy.1,interior_subset hy.2⟩
    have hm : x ∈ U := ⟨E.singleton_branch_interior hs a x hx,
      ih (a+1) _ ((N.limit_shift a).1 hx)⟩
    exact interior_maximal hsub hU hm

end BoundaryTable

variable {N : NativeData}

/-- On the finite source-certified class the exact ordinary cofinality
criterion is late finite synchronization alone. In particular it is
not necessary to assume an independent all-depth interiority condition. -/
theorem angular_cofinality_iff_lateReset (T : SectorTable N) (E : BoundaryTable N) :
    (∃ θ, PrimeEndSectorFilters.Cofinal (fun n => N.A n 0) (height N.H N.q) θ) ↔
      T.LateReset := by
  constructor
  · rintro ⟨θ,hθ⟩
    have hsub := PrimeEndSectorFilters.forward_forces_unique_angle
      (fun n => N.A n 0) (height N.H N.q) θ (fun n => height_pos N.H N.q n N.hH) hθ.1
    apply T.lateReset_of_singleton
    intro x hx y hy
    exact (mem_singleton_iff.mp (hsub hx)).trans (mem_singleton_iff.mp (hsub hy)).symm
  · intro h
    have hs := T.singleton_of_lateReset h
    obtain ⟨θ,hθ⟩ := N.limit_nonempty 0
    have he : N.limit 0 = {θ} := by
      apply Subset.antisymm
      · intro x hx
        exact mem_singleton_iff.mpr (hs hx hθ)
      · intro x hx
        rw [mem_singleton_iff.mp hx]
        exact hθ
    have hi (n : ℕ) : ∃ δ > 0, ball θ δ ⊆ N.A n 0 := by
      have hm := E.singleton_all_interior hs n 0 θ hθ
      obtain ⟨δ,hd,hb⟩ := Metric.isOpen_iff.mp isOpen_interior θ hm
      exact ⟨δ,hd,hb.trans interior_subset⟩
    refine ⟨θ,(PrimeEndSectorFilters.whole_trace_cofinal_iff
      (fun n => N.A n 0) (height N.H N.q) θ (fun n => N.angles_compact n 0)
      (N.angles_antitone 0) (fun n => height_pos N.H N.q n N.hH)
      (height_antitone N.H N.q N.hH N.qPos)
      (height_small N.H N.q N.hH N.qPos) hθ).2 ⟨he,hi⟩⟩

/-- Exact physical statement, including equality with the full external
prime-end impression. A finite parent-word reset arbitrarily far in
the address is the entire extra address condition. Both directions of
physical trace cofinality, not just angular convergence, are proved. -/
theorem native_restricted_cofinality_and_impression (T : SectorTable N) (E : BoundaryTable N) :
    T.LateReset ↔ ∃ θ : NativeAngle,
      (∀ ε > 0, ∃ n, N.Q n 0 \ filledLocus N.c ⊆ N.ψ '' PrimeEndSectorFilters.wedge θ ε) ∧
      (∀ n, ∃ ε > 0, N.ψ '' PrimeEndSectorFilters.wedge θ ε ⊆ N.Q n 0 \ filledLocus N.c) ∧
      PrimeEndImpressionDecomposition.fullImpression N.ψ θ = ⋂ n, N.Q n 0 := by
  constructor
  · intro hr
    obtain ⟨θ,hθ⟩ := (angular_cofinality_iff_lateReset T E).2 hr
    refine ⟨θ,?_,?_,N.cofinal_impression 0 θ hθ⟩
    · intro ε he
      obtain ⟨n,hn⟩ := hθ.1 ε he
      refine ⟨n,?_⟩
      rw [N.physical_trace n 0]
      exact image_mono hn
    · intro n
      obtain ⟨ε,he,hn⟩ := hθ.2 n
      refine ⟨ε,he,?_⟩
      rw [N.physical_trace n 0]
      exact image_mono hn
  · rintro ⟨θ,hf,_,_⟩
    have hf' : ∀ ε > 0, ∃ n,
        PrimeEndSectorFilters.trace (N.A n 0) (height N.H N.q n) ⊆
          PrimeEndSectorFilters.wedge θ ε := by
      intro ε he
      obtain ⟨n,hn⟩ := hf ε he
      refine ⟨n,?_⟩
      intro p hp
      have hm : N.ψ p ∈ N.Q n 0 \ filledLocus N.c := by
        rw [N.physical_trace n 0]
        exact ⟨p,hp,rfl⟩
      obtain ⟨u,hu,heq⟩ := hn hm
      have hp' : u = p := N.chartInj hu.2.1 hp.2.1 heq
      simpa only [hp'] using hu
    have hs := PrimeEndSectorFilters.forward_forces_unique_angle
      (fun n => N.A n 0) (height N.H N.q) θ (fun n => height_pos N.H N.q n N.hH) hf'
    apply T.lateReset_of_singleton
    intro x hx y hy
    exact (mem_singleton_iff.mp (hs hx)).trans (mem_singleton_iff.mp (hs hy)).symm

end
end NativePrimeEndFiniteReset
