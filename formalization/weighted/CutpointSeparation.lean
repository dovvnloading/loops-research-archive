import ChebyshevFibers
import QuadraticTwinMLC

/-!
# Separation by cut points gives connected neighborhoods

Let `X` be compact and connected and let `c` be a point of `X`.  Suppose every other point
`x` is cut from `c` by one point `p`: the complement of `p` is a disjoint union of two open
sets, one containing `c` and the other containing `x`.  Then `c` has a basis of connected
neighborhoods.  The cutting sets may be larger than a point, as long as every finite stage
of the construction meets them in a connected set.  No Hausdorff hypothesis is needed.

The theorem is applied to `QuadraticTwinMLC.mandelbrot`.  Compactness of that set is proved
in this archive.  Its connectedness is a theorem of Douady and Hubbard which this archive
does not formalize, so it is the explicit hypothesis `hconn`.

At the parameter `-2` the separation property is proved, without `hconn`: arbitrarily close
to `-2` there are real parameters `p` for which the vertical line through `p` meets the set
only at `p`.

**Nothing here proves MLC or parameter rigidity.**  The parameter `-2` is not infinitely
renormalizable, and local connectivity there is classical.  At a general parameter the
separation property stays a hypothesis.  It fails inside any set that no single point cuts,
such as a disk of parameters: see `not_separated_of_mem_uncut`.
-/

open Filter Topology

namespace CutpointSeparation

section General

variable {X : Type*} [TopologicalSpace X]

/-- One point `p` cuts `x` from `c`: the complement of `p` is a disjoint union of two open
sets, one containing `c` and the other containing `x`. -/
def CutFrom (c x : X) : Prop :=
  ∃ p : X, p ≠ c ∧ p ≠ x ∧ ∃ U V : Set X,
    IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ ({p}ᶜ : Set X) = U ∪ V ∧ c ∈ U ∧ x ∈ V

/-- Every point other than `c` is cut from `c` by a single point. -/
def Separated (c : X) : Prop :=
  ∀ x : X, x ≠ c → CutFrom c x

/-- The points that no single point cuts from `c`. -/
def cutFiber (c : X) : Set X :=
  {x | ¬ CutFrom c x}

/-- Separation of `c` from all other points says that the fiber of `c` is trivial. -/
theorem separated_iff_cutFiber_eq (c : X) : Separated c ↔ cutFiber c = {c} := by
  constructor
  · intro h
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · have hx' : ¬ CutFrom c x := hx
      by_contra hxc
      exact hx' (h x fun e => hxc (Set.mem_singleton_iff.2 e))
    · have hself : ¬ CutFrom c c := by
        rintro ⟨p, -, -, U, V, -, -, hUV, -, hcU, hcV⟩
        exact Set.disjoint_left.1 hUV hcU hcV
      rw [Set.mem_singleton_iff.1 hx]
      exact hself
  · intro h x hx
    by_contra hcut
    have hxf : x ∈ cutFiber c := hcut
    rw [h] at hxf
    exact hx (Set.mem_singleton_iff.1 hxf)

/-- Let the open sets `U` and `V` be the two sides of a set `P`.  Removing the side `V` from
a preconnected set `C` leaves a preconnected set, provided `C` meets `P` in a preconnected
set.  This proviso always holds when `P` is a single point. -/
theorem isPreconnected_inter_compl {C P U V : Set X} (hC : IsPreconnected C)
    (hP : IsPreconnected (C ∩ P)) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hcut : Pᶜ = U ∪ V) : IsPreconnected (C ∩ Vᶜ) := by
  have hside : ∀ y : X, y ∉ P → y ∈ U ∨ y ∈ V := by
    intro y hy
    have h : y ∈ Pᶜ := hy
    rw [hcut] at h
    exact h
  have hPV : ∀ y : X, y ∈ P → y ∉ V := by
    intro y hy h
    have h' : y ∈ Pᶜ := by
      rw [hcut]
      exact Or.inr h
    exact h' hy
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → C ∩ Vᶜ ⊆ u ∪ v →
      C ∩ Vᶜ ∩ (u ∩ v) = ∅ → C ∩ P ⊆ u → C ∩ Vᶜ ⊆ u ∨ C ∩ Vᶜ ⊆ v := by
    intro u v hu hv hcover hempty hPu
    have hcoverC : C ⊆ (u ∪ V) ∪ (v ∩ U) := by
      intro y hy
      by_cases hyV : y ∈ V
      · exact Or.inl (Or.inr hyV)
      rcases hcover ⟨hy, hyV⟩ with hyu | hyv
      · exact Or.inl (Or.inl hyu)
      · by_cases hyP : y ∈ P
        · exact Or.inl (Or.inl (hPu ⟨hy, hyP⟩))
        · exact Or.inr ⟨hyv, (hside y hyP).resolve_right hyV⟩
    have hemptyC : C ∩ ((u ∪ V) ∩ (v ∩ U)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro y ⟨hy, hyuV, hyv, hyU⟩
      have hyV : y ∉ V := Set.disjoint_left.1 hUV hyU
      exact Set.eq_empty_iff_forall_notMem.1 hempty y
        ⟨⟨hy, hyV⟩, hyuV.resolve_right hyV, hyv⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hC (u ∪ V) (v ∩ U)
        (hu.union hV) (hv.inter hU) hcoverC hemptyC with h | h
    · exact Or.inl fun y hy => (h hy.1).resolve_right hy.2
    · exact Or.inr fun y hy => (h hy.1).1
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcover hempty => ?_
  have hPsub : C ∩ P ⊆ C ∩ Vᶜ := fun y hy => ⟨hy.1, hPV y hy.2⟩
  have hPempty : C ∩ P ∩ (u ∩ v) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun y hy =>
      Set.eq_empty_iff_forall_notMem.1 hempty y ⟨hPsub hy.1, hy.2⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hP u v hu hv (hPsub.trans hcover) hPempty
    with hPu | hPv
  · exact key u v hu hv hcover hempty hPu
  · refine (key v u hv hu ?_ ?_ hPv).symm
    · rwa [Set.union_comm v u]
    · rwa [Set.inter_comm v u]

/-- A set meets a single point in a preconnected set. -/
theorem isPreconnected_inter_singleton (C : Set X) (p : X) : IsPreconnected (C ∩ {p}) :=
  (Set.subsingleton_singleton.anti Set.inter_subset_right).isPreconnected

/-- Finitely many cuts of a preconnected space leave a preconnected set, provided each cut
meets every finite stage in a preconnected set. -/
theorem isPreconnected_biInter_compl [PreconnectedSpace X] {ι : Type*} (P U V : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hUV : ∀ i, Disjoint (U i) (V i))
    (hcut : ∀ i, (P i)ᶜ = U i ∪ V i)
    (htrace : ∀ (t : Finset ι) (i : ι), IsPreconnected ((⋂ j ∈ t, (V j)ᶜ) ∩ P i))
    (t : Finset ι) : IsPreconnected (⋂ i ∈ t, (V i)ᶜ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h : (⋂ i ∈ (∅ : Finset ι), (V i)ᶜ) = Set.univ := by simp
    rw [h]
    exact isPreconnected_univ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert, Set.inter_comm]
    exact isPreconnected_inter_compl ih (htrace s a) (hU a) (hV a) (hUV a) (hcut a)

/-- The theorem for cutting sets `P i` that need not be single points.  In a compact
connected space, let `P i` have an open side `U i` containing `c` and an open side `V i`, and
let the sides `V i` cover every point other than `c`.  If each `P i` meets every finite stage
of the construction in a preconnected set, then every neighborhood of `c` contains a
connected neighborhood of `c`. -/
theorem exists_connected_nhds_subset_of_cuts [CompactSpace X] [PreconnectedSpace X]
    {ι : Type*} {c : X} (P U V : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hUV : ∀ i, Disjoint (U i) (V i))
    (hcut : ∀ i, (P i)ᶜ = U i ∪ V i)
    (htrace : ∀ (t : Finset ι) (i : ι), IsPreconnected ((⋂ j ∈ t, (V j)ᶜ) ∩ P i))
    (hc : ∀ i, c ∈ U i) (hsep : ∀ x : X, x ≠ c → ∃ i, x ∈ V i) :
    ∀ W ∈ 𝓝 c, ∃ N ∈ 𝓝 c, IsConnected N ∧ N ⊆ W := by
  intro W hW
  have hK : IsCompact (interior W)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hcover : (interior W)ᶜ ⊆ ⋃ i, V i := by
    intro x hx
    have hxc : x ≠ c := by
      intro e
      rw [e] at hx
      exact hx (mem_interior_iff_mem_nhds.2 hW)
    exact Set.mem_iUnion.2 (hsep x hxc)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV hcover
  have hN : (⋂ i ∈ t, (V i)ᶜ) ∈ 𝓝 c :=
    (Filter.biInter_finset_mem t).2 fun i _ =>
      mem_of_superset ((hU i).mem_nhds (hc i)) fun _ hy => Set.disjoint_left.1 (hUV i) hy
  refine ⟨⋂ i ∈ t, (V i)ᶜ, hN, ⟨⟨c, mem_of_mem_nhds hN⟩,
    isPreconnected_biInter_compl P U V hU hV hUV hcut htrace t⟩, fun x hx => ?_⟩
  by_contra hxW
  have hxK : x ∈ (interior W)ᶜ := fun hxI => hxW (interior_subset hxI)
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hxK)
  exact Set.mem_iInter₂.1 hx i hi hxi

/-- **The trivial-fiber theorem.**  In a compact connected space, if every point other than
`c` is cut from `c` by a single point, then every neighborhood of `c` contains a connected
neighborhood of `c`. -/
theorem exists_connected_nhds_subset [CompactSpace X] [PreconnectedSpace X] {c : X}
    (h : Separated c) : ∀ W ∈ 𝓝 c, ∃ N ∈ 𝓝 c, IsConnected N ∧ N ⊆ W := by
  have h' : ∀ x : {x : X // x ≠ c}, ∃ p : X, p ≠ c ∧ p ≠ x.1 ∧ ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ ({p}ᶜ : Set X) = U ∪ V ∧ c ∈ U ∧ x.1 ∈ V :=
    fun x => h x.1 x.2
  choose p hpc hpx U V hU hV hUV hcut hcU hxV using h'
  exact exists_connected_nhds_subset_of_cuts (fun i => {p i}) U V hU hV hUV hcut
    (fun _ i => isPreconnected_inter_singleton _ (p i)) hcU
    fun x hx => ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩

/-- The same conclusion as a neighborhood basis. -/
theorem hasBasis_connected_nhds [CompactSpace X] [PreconnectedSpace X] {c : X}
    (h : Separated c) :
    (𝓝 c).HasBasis (fun N : Set X => N ∈ 𝓝 c ∧ IsConnected N) id :=
  Filter.hasBasis_self.2 (exists_connected_nhds_subset h)

/-- A family of one-point cuts whose sides away from `c` cover the rest of the space
separates `c`. -/
theorem separated_of_cuts {ι : Type*} {c : X} (p : ι → X) (U V : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUV : ∀ i, Disjoint (U i) (V i)) (hcut : ∀ i, ({p i}ᶜ : Set X) = U i ∪ V i)
    (hc : ∀ i, c ∈ U i) (hmeet : (⋂ i, (V i)ᶜ) ⊆ {c}) : Separated c := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x ∈ V i := by
    by_contra hnone
    have hmem : x ∈ ⋂ i, (V i)ᶜ := Set.mem_iInter.2 fun i hi => hnone ⟨i, hi⟩
    exact hx (Set.mem_singleton_iff.1 (hmeet hmem))
  have hne : ∀ y ∈ U i ∪ V i, p i ≠ y := by
    intro y hy hpy
    rw [← hcut i] at hy
    exact hy (Set.mem_singleton_iff.2 hpy.symm)
  exact ⟨p i, hne c (Or.inl (hc i)), hne x (Or.inr hi), U i, V i, hU i, hV i, hUV i,
    hcut i, hc i, hi⟩

/-- The hypothesis fails inside a set that no single point cuts: if `D` stays preconnected
after the removal of any one point, no point of `D` is separated from another. -/
theorem not_separated_of_mem_uncut {D : Set X}
    (hD : ∀ p : X, IsPreconnected (D \ {p})) {c x : X} (hc : c ∈ D) (hx : x ∈ D)
    (hxc : x ≠ c) : ¬ Separated c := by
  intro h
  obtain ⟨p, hpc, hpx, U, V, hU, hV, hUV, hcut, hcU, hxV⟩ := h x hxc
  have hsub : D \ {p} ⊆ U ∪ V := by
    intro y hy
    rw [← hcut]
    exact hy.2
  obtain ⟨y, -, hyU, hyV⟩ := hD p U V hU hV hsub
    ⟨c, ⟨hc, fun e => hpc (Set.mem_singleton_iff.1 e).symm⟩, hcU⟩
    ⟨x, ⟨hx, fun e => hpx (Set.mem_singleton_iff.1 e).symm⟩, hxV⟩
  exact Set.disjoint_left.1 hUV hyU hyV

end General

/-- In a metric space, a point with arbitrarily small connected neighborhoods has a
decreasing sequence of them that is a neighborhood basis and whose diameters tend to zero. -/
theorem exists_shrinking_connected_nhds {X : Type*} [PseudoMetricSpace X] {c : X}
    (h : ∀ W ∈ 𝓝 c, ∃ N ∈ 𝓝 c, IsConnected N ∧ N ⊆ W) :
    ∃ N : ℕ → Set X, (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  have hself : (𝓝 c).HasBasis (fun N : Set X => N ∈ 𝓝 c ∧ IsConnected N) id :=
    Filter.hasBasis_self.2 h
  obtain ⟨N, hN, hbasis⟩ := hself.exists_antitone_subbasis
  have hbasis' : (𝓝 c).HasAntitoneBasis N := hbasis
  refine ⟨N, hN, hbasis', Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨m, -, hm⟩ := hbasis'.toHasBasis.mem_iff.1
    (Metric.ball_mem_nhds c (by positivity : (0 : ℝ) < ε / 4))
  refine ⟨m, fun n hn => ?_⟩
  have hle : N n ⊆ N m := hbasis'.antitone hn
  have hsub : N n ⊆ Metric.ball c (ε / 4) := fun x hx => hm (hle hx)
  have hdiam : Metric.diam (N n) ≤ 2 * (ε / 4) :=
    (Metric.diam_mono hsub Metric.isBounded_ball).trans (Metric.diam_ball (by positivity))
  change dist (Metric.diam (N n)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

/-- One parameter of the archive's Mandelbrot set.  Connectedness of the set and separation
of the parameter by cut points of the set are explicit hypotheses. -/
theorem mandelbrot_shrinking_connected_nhds
    (hconn : IsPreconnected QuadraticTwinMLC.mandelbrot)
    (c : QuadraticTwinMLC.mandelbrot) (h : Separated c) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  haveI : PreconnectedSpace QuadraticTwinMLC.mandelbrot := Subtype.preconnectedSpace hconn
  exact exists_shrinking_connected_nhds (exists_connected_nhds_subset h)

/-! ## The parameter `-2` -/

noncomputable section VerticalCuts

open QuadraticEscape (orbit escape)

/-- The critical orbit of `x ↦ x ^ 2 + p` for a real parameter `p`. -/
def realOrbit (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => realOrbit p n ^ 2 + p

private theorem realOrbit_succ (p : ℝ) (n : ℕ) :
    realOrbit p (n + 1) = realOrbit p n ^ 2 + p := rfl

private theorem realOrbit_one (p : ℝ) : realOrbit p 1 = p := by
  change (0 : ℝ) ^ 2 + p = p
  ring

/-- For `-2 ≤ p ≤ 0` the real critical orbit stays between `p` and `-p`. -/
theorem realOrbit_abs_le {p : ℝ} (hp : -2 ≤ p) (hp' : p ≤ 0) (n : ℕ) :
    |realOrbit p n| ≤ -p := by
  induction n with
  | zero =>
    change |(0 : ℝ)| ≤ -p
    rw [abs_zero]
    linarith
  | succ n ih =>
    rw [realOrbit_succ]
    have h := abs_le.1 ih
    refine abs_le.2 ⟨by nlinarith [sq_nonneg (realOrbit p n)], ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2),
      mul_nonneg (by linarith : 0 ≤ p + 2) (by linarith : 0 ≤ -p)]

/-- The archive's complex critical orbit at a real parameter is the real one. -/
theorem orbit_ofReal (p : ℝ) (n : ℕ) :
    orbit (p : ℂ) n 0 = ((realOrbit p n : ℝ) : ℂ) := by
  induction n with
  | zero => exact Complex.ofReal_zero.symm
  | succ n ih =>
    change orbit (p : ℂ) n 0 ^ 2 + (p : ℂ) = ((realOrbit p n ^ 2 + p : ℝ) : ℂ)
    rw [ih, Complex.ofReal_add, Complex.ofReal_pow]

/-- The real interval `[-2, 0]` lies in the Mandelbrot set. -/
theorem ofReal_mem_mandelbrot {p : ℝ} (hp : -2 ≤ p) (hp' : p ≤ 0) :
    (p : ℂ) ∈ QuadraticTwinMLC.mandelbrot := by
  refine ⟨-p, fun n => ?_⟩
  rw [orbit_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact realOrbit_abs_le hp hp' n

private theorem ofReal_neg_two : ((-2 : ℝ) : ℂ) = -2 := by norm_num

private theorem neg_two_re : (-2 : ℂ).re = -2 := by simp

private theorem neg_two_im : (-2 : ℂ).im = 0 := by simp

/-- The parameter `-2` lies in the Mandelbrot set. -/
theorem neg_two_mem : (-2 : ℂ) ∈ QuadraticTwinMLC.mandelbrot := by
  have h := ofReal_mem_mandelbrot (le_refl (-2 : ℝ)) (by norm_num)
  rwa [ofReal_neg_two] at h

private theorem orbit_one (c : ℂ) : orbit c 1 0 = c := by
  change (0 : ℂ) ^ 2 + c = c
  ring

private theorem orbit_succ_re (c : ℂ) (n : ℕ) :
    (orbit c (n + 1) 0).re = (orbit c n 0).re ^ 2 - (orbit c n 0).im ^ 2 + c.re := by
  change (orbit c n 0 ^ 2 + c).re = _
  rw [sq (orbit c n 0), Complex.add_re, Complex.mul_re]
  ring

private theorem orbit_succ_im (c : ℂ) (n : ℕ) :
    (orbit c (n + 1) 0).im = 2 * (orbit c n 0).re * (orbit c n 0).im + c.im := by
  change (orbit c n 0 ^ 2 + c).im = _
  rw [sq (orbit c n 0), Complex.add_im, Complex.mul_im]
  ring

/-- Every parameter of the Mandelbrot set has norm at most two. -/
theorem norm_le_two {c : ℂ} (hc : c ∈ QuadraticTwinMLC.mandelbrot) : ‖c‖ ≤ 2 := by
  obtain ⟨B, hB⟩ := hc
  by_contra hlt
  have hR : 2 < ‖c‖ := not_le.1 hlt
  have hpos : 0 < ‖c‖ * (‖c‖ - 2) := mul_pos (by linarith) (by linarith)
  have hgrow : ∀ n : ℕ,
      ‖c‖ + (n : ℝ) * (‖c‖ * (‖c‖ - 2)) ≤ ‖orbit c (n + 1) 0‖ := by
    intro n
    induction n with
    | zero =>
      have h : orbit c (0 + 1) 0 = c := orbit_one c
      rw [h]
      simp
    | succ n ih =>
      have hstep : ‖orbit c (n + 1) 0‖ ^ 2 ≤ ‖orbit c (n + 1 + 1) 0‖ + ‖c‖ := by
        have h : orbit c (n + 1) 0 ^ 2 = orbit c (n + 1 + 1) 0 - c := by
          change orbit c (n + 1) 0 ^ 2 = orbit c (n + 1) 0 ^ 2 + c - c
          ring
        rw [← norm_pow, h]
        exact norm_sub_le _ _
      have hnn : 0 ≤ (n : ℝ) * (‖c‖ * (‖c‖ - 2)) := mul_nonneg n.cast_nonneg hpos.le
      have hR' : ‖c‖ ≤ ‖orbit c (n + 1) 0‖ := by linarith
      have hmono := mul_nonneg (sub_nonneg.2 hR')
        (by linarith : 0 ≤ ‖orbit c (n + 1) 0‖ + ‖c‖ - 1)
      push_cast
      nlinarith [ih, hstep, hmono]
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (‖c‖ * (‖c‖ - 2)))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := hgrow n
  have h3 := hB (n + 1)
  linarith

private theorem re_sq_add_im_sq_le_four {c : ℂ} (hc : c ∈ QuadraticTwinMLC.mandelbrot) :
    c.re ^ 2 + c.im ^ 2 ≤ 4 := by
  have h := pow_le_pow_left₀ (norm_nonneg c) (norm_le_two hc) 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith [h]

/-- The parameter `-2` is the only leftmost point of the Mandelbrot set. -/
theorem neg_two_lt_re {c : ℂ} (hc : c ∈ QuadraticTwinMLC.mandelbrot) (hne : c ≠ -2) :
    -2 < c.re := by
  have h := re_sq_add_im_sq_le_four hc
  by_contra hle
  have hle' : c.re ≤ -2 := not_lt.1 hle
  have him : c.im = 0 := by
    have h0 : c.im ^ 2 ≤ 0 := by nlinarith [sq_nonneg (c.re + 2)]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h0 (sq_nonneg c.im))
  have hre : c.re = -2 := le_antisymm hle' (by nlinarith [sq_nonneg c.im])
  exact hne (Complex.ext (by rw [hre, neg_two_re]) (by rw [him, neg_two_im]))

/-! ### Off the real line the map at `-2` escapes, uniformly for nearby parameters -/

private theorem orbit_neg_two (z : ℂ) (n : ℕ) :
    orbit (-2) n z = (LoopsParabolic.cquad (-2))^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    change orbit (-2) n z ^ 2 + (-2 : ℂ) = orbit (-2) n z ^ 2 + ((-2 : ℝ) : ℂ)
    rw [ofReal_neg_two]

/-- A point off the real line escapes under `z ↦ z ^ 2 - 2`. -/
theorem escape_neg_two_pos {z : ℂ} (hz : z.im ≠ 0) : 0 < escape (-2) z := by
  refine lt_of_le_of_ne (QuadraticEscape.escape_nonneg _ _) fun h => hz ?_
  obtain ⟨B, hB⟩ := (QuadraticEscape.escape_zero_iff_bounded (-2) z).1 h.symm
  have hbdd : LoopsChebyshev.BoundedOrbit z := by
    refine ⟨B, fun n => ?_⟩
    rw [← orbit_neg_two]
    exact hB n
  exact (LoopsParabolic.mem_realSegment_iff.1
    ((LoopsChebyshev.bounded_iff_realSegment z).1 hbdd)).1

/-- For parameters near `-2`, all points of the closed disk of radius three at height at
least `1 / 20` escape. -/
theorem eventually_escape_off_real_line :
    ∀ᶠ c : ℂ in 𝓝 (-2 : ℂ),
      ∀ z ∈ Metric.closedBall (0 : ℂ) 3 ∩ {z : ℂ | 1 / 20 ≤ |z.im|}, 0 < escape c z := by
  have hclosed : IsClosed {z : ℂ | 1 / 20 ≤ |z.im|} :=
    isClosed_le continuous_const Complex.continuous_im.abs
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 3 ∩ {z : ℂ | 1 / 20 ≤ |z.im|}) :=
    (isCompact_closedBall (0 : ℂ) 3).inter_right hclosed
  have hopen : IsOpen {w : ℂ × ℂ | 0 < escape w.1 w.2} :=
    isOpen_lt continuous_const QuadraticEscape.escape_continuous
  refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
  have hz' : z.im ≠ 0 := by
    intro h
    have h2 : (1 / 20 : ℝ) ≤ |z.im| := hz.2
    rw [h, abs_zero] at h2
    norm_num at h2
  have hmem : ((-2 : ℂ), z) ∈ {w : ℂ × ℂ | 0 < escape w.1 w.2} := escape_neg_two_pos hz'
  exact hopen.mem_nhds hmem

/-! ### Real parameters whose critical orbit stays away from zero -/

/-- For `p ≤ 1 / 4` the number `-fixedRoot p` is a fixed point of `x ↦ x ^ 2 + p`. -/
def fixedRoot (p : ℝ) : ℝ := (Real.sqrt (1 - 4 * p) - 1) / 2

private theorem continuous_fixedRoot : Continuous fixedRoot := by
  unfold fixedRoot
  fun_prop

private theorem fixedRoot_spec {p : ℝ} (hp : p ≤ 1 / 4) :
    fixedRoot p ^ 2 + p = -fixedRoot p := by
  have h : Real.sqrt (1 - 4 * p) ^ 2 = 1 - 4 * p := Real.sq_sqrt (by linarith)
  unfold fixedRoot
  linear_combination h / 4

private theorem le_fixedRoot {p : ℝ} (hp : p ≤ -19 / 10) : 19 / 20 ≤ fixedRoot p := by
  have h : 29 / 10 ≤ Real.sqrt (1 - 4 * p) := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
    linarith
  unfold fixedRoot
  linarith

private theorem fixedRoot_neg_two : fixedRoot (-2) = 1 := by
  have h9 : (1 - 4 * (-2) : ℝ) = 3 ^ 2 := by norm_num
  have h : Real.sqrt (1 - 4 * (-2)) = 3 := by
    rw [h9]
    exact Real.sqrt_sq (by norm_num)
  unfold fixedRoot
  rw [h]
  norm_num

private theorem continuous_realOrbit (n : ℕ) : Continuous fun p : ℝ => realOrbit p n := by
  induction n with
  | zero =>
    change Continuous fun _ : ℝ => (0 : ℝ)
    exact continuous_const
  | succ n ih =>
    change Continuous fun p : ℝ => realOrbit p n ^ 2 + p
    exact (ih.pow 2).add continuous_id

private theorem realOrbit_neg_two (k : ℕ) : realOrbit (-2) (k + 2) = 2 := by
  induction k with
  | zero =>
    change ((0 : ℝ) ^ 2 + -2) ^ 2 + -2 = 2
    norm_num
  | succ k ih =>
    change realOrbit (-2) (k + 2) ^ 2 + -2 = 2
    rw [ih]
    norm_num

private theorem realOrbit_after {p : ℝ} (hp : p ≤ 1 / 4) {N : ℕ}
    (h : realOrbit p N = fixedRoot p) (j : ℕ) :
    realOrbit p (N + (j + 1)) = -fixedRoot p := by
  induction j with
  | zero =>
    change realOrbit p N ^ 2 + p = -fixedRoot p
    rw [h, fixedRoot_spec hp]
  | succ j ih =>
    change realOrbit p (N + (j + 1)) ^ 2 + p = -fixedRoot p
    rw [ih, neg_sq, fixedRoot_spec hp]

/-- Arbitrarily close to `-2` there is a real parameter `p > -2` whose critical orbit, after
its first point, has absolute value at least `19 / 20`. -/
theorem exists_real_parameter {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, -2 < p ∧ p < -2 + ε ∧ p ≤ -19 / 10 ∧
      ∀ n, 19 / 20 ≤ |realOrbit p (n + 1)| := by
  classical
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q : ℝ, -2 < q ∧ q < -2 + ε ∧ q ≤ -19 / 10 := by
    have h0 : 0 < min (ε / 2) (1 / 10 : ℝ) := lt_min (by linarith) (by norm_num)
    have h1 := min_le_left (ε / 2) (1 / 10 : ℝ)
    have h2 := min_le_right (ε / 2) (1 / 10 : ℝ)
    exact ⟨-2 + min (ε / 2) (1 / 10), by linarith, by linarith, by linarith⟩
  have finish : ∀ p : ℝ, -2 < p → p ≤ q → (∀ k, fixedRoot p ≤ |realOrbit p (k + 2)|) →
      ∃ p : ℝ, -2 < p ∧ p < -2 + ε ∧ p ≤ -19 / 10 ∧
        ∀ n, 19 / 20 ≤ |realOrbit p (n + 1)| := by
    intro p hp hpq hk
    have hp' : p ≤ -19 / 10 := hpq.trans hq3
    refine ⟨p, hp, hpq.trans_lt hq2, hp', fun n => ?_⟩
    cases n with
    | zero =>
      change 19 / 20 ≤ |realOrbit p 1|
      rw [realOrbit_one, abs_of_neg (by linarith : p < 0)]
      linarith
    | succ k => exact (le_fixedRoot hp').trans (hk k)
  by_cases H : ∃ n : ℕ, ∃ p ∈ Set.Icc (-2 : ℝ) q, realOrbit p (n + 2) < fixedRoot p
  · obtain ⟨p₁, hp₁, hlt⟩ := Nat.find_spec H
    have hmin : ∀ k < Nat.find H, ∀ p ∈ Set.Icc (-2 : ℝ) q,
        fixedRoot p ≤ realOrbit p (k + 2) :=
      fun k hk p hp => not_lt.1 fun h => Nat.find_min H hk ⟨p, hp, h⟩
    have hcont : ContinuousOn
        (fun p : ℝ => realOrbit p (Nat.find H + 2) - fixedRoot p) (Set.Icc (-2) p₁) :=
      ((continuous_realOrbit _).sub continuous_fixedRoot).continuousOn
    have hzero : (0 : ℝ) ∈ Set.Icc (realOrbit p₁ (Nat.find H + 2) - fixedRoot p₁)
        (realOrbit (-2) (Nat.find H + 2) - fixedRoot (-2)) := by
      rw [realOrbit_neg_two, fixedRoot_neg_two]
      exact ⟨by linarith, by norm_num⟩
    obtain ⟨p, hp, hroot⟩ := intermediate_value_Icc' hp₁.1 hcont hzero
    have hroot' : realOrbit p (Nat.find H + 2) = fixedRoot p := sub_eq_zero.1 hroot
    have hpq : p ≤ q := hp.2.trans hp₁.2
    have hne : p ≠ -2 := by
      intro e
      rw [e, realOrbit_neg_two, fixedRoot_neg_two] at hroot'
      norm_num at hroot'
    refine finish p (lt_of_le_of_ne hp.1 (Ne.symm hne)) hpq fun k => ?_
    rcases lt_trichotomy k (Nat.find H) with hk | hk | hk
    · exact (hmin k hk p ⟨hp.1, hpq⟩).trans (le_abs_self _)
    · rw [hk, hroot']
      exact le_abs_self _
    · obtain ⟨j, hj⟩ : ∃ j, k = Nat.find H + (j + 1) :=
        ⟨k - Nat.find H - 1, by omega⟩
      have e : k + 2 = Nat.find H + 2 + (j + 1) := by omega
      rw [e, realOrbit_after (by linarith) hroot' j, abs_neg]
      exact le_abs_self _
  · refine finish q hq1 le_rfl fun k => ?_
    have hk : fixedRoot q ≤ realOrbit q (k + 2) :=
      not_lt.1 fun h => H ⟨k, q, ⟨hq1.le, le_rfl⟩, h⟩
    exact hk.trans (le_abs_self _)

/-! ### Orbits on the vertical line through such a parameter leave the real line -/

/-- One step of the comparison of a complex orbit point `a + b * I` with a real one `X`.  The
imaginary part grows by a definite factor and the real deviation stays quadratically small. -/
private theorem vertical_step {X a b y p : ℝ} (hX : 19 / 20 ≤ |X|) (hX2 : |X| ≤ 2)
    (hb : |b| ≤ 1 / 20) (ha : |a - X| ≤ 5 * b ^ 2) (hy : |y| ≤ 5 / 14 * |b|) :
    3 / 2 * |b| ≤ |2 * a * b + y| ∧ |2 * a * b + y| ≤ 5 * |b| ∧
      |a ^ 2 - b ^ 2 + p - (X ^ 2 + p)| ≤ 5 * (2 * a * b + y) ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, a = X + u := ⟨a - X, by ring⟩
  rw [add_sub_cancel_left, ← sq_abs b] at ha
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hu1 : |u| ≤ 1 / 80 := by
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 hb)]
  have hrest : |2 * u * b + y| ≤ 2 / 5 * |b| := by
    have h1 : |2 * u * b| = 2 * (|u| * |b|) := by
      rw [abs_mul, abs_mul, abs_two, mul_assoc]
    have h2 : |u| * |b| ≤ 1 / 80 * |b| := mul_le_mul_of_nonneg_right hu1 hb0
    have h3 := abs_add_le (2 * u * b) y
    rw [h1] at h3
    linarith
  have hlead : |2 * X * b| = 2 * |X| * |b| := by
    rw [abs_mul, abs_mul, abs_two]
  have hsplit : 2 * (X + u) * b + y = 2 * X * b + (2 * u * b + y) := by ring
  have hlow : (2 * |X| - 2 / 5) * |b| ≤ |2 * (X + u) * b + y| := by
    have h := abs_sub_abs_le_abs_sub (2 * X * b) (-(2 * u * b + y))
    rw [abs_neg, sub_neg_eq_add, ← hsplit, hlead] at h
    linarith
  have hupp : |2 * (X + u) * b + y| ≤ (2 * |X| + 2 / 5) * |b| := by
    have h := abs_add_le (2 * X * b) (2 * u * b + y)
    rw [← hsplit, hlead] at h
    linarith
  have hr : 0 ≤ 2 * |X| - 2 / 5 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (by linarith : (3 / 2 : ℝ) ≤ 2 * |X| - 2 / 5) hb0).trans hlow
  · exact hupp.trans (mul_le_mul_of_nonneg_right
      (by linarith : 2 * |X| + 2 / 5 ≤ (5 : ℝ)) hb0)
  · have hW : ((2 * |X| - 2 / 5) * |b|) ^ 2 ≤ (2 * (X + u) * b + y) ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg hr hb0) hlow 2
      rwa [sq_abs] at h
    have hXu := abs_le.1 (abs_mul X u).le
    have h1 : |X| * |u| ≤ |X| * (5 * |b| ^ 2) := mul_le_mul_of_nonneg_left ha (abs_nonneg X)
    have h2 : |u| ^ 2 ≤ 1 / 16 * |b| ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hu1 hu0]
    have hscalar : 10 * |X| + 17 / 16 ≤ 5 * (2 * |X| - 2 / 5) ^ 2 := by
      nlinarith [sq_nonneg (|X| - 19 / 20)]
    have h3 : (10 * |X| + 17 / 16) * |b| ^ 2 ≤ 5 * (2 * |X| - 2 / 5) ^ 2 * |b| ^ 2 :=
      mul_le_mul_of_nonneg_right hscalar (sq_nonneg _)
    have h4 : |(X + u) ^ 2 - b ^ 2 + p - (X ^ 2 + p)| ≤
        2 * (|X| * |u|) + |u| ^ 2 + |b| ^ 2 := by
      refine abs_le.2 ⟨?_, ?_⟩
      · nlinarith [hXu.1, sq_abs u, sq_abs b, sq_nonneg (|u|), sq_nonneg (|b|)]
      · nlinarith [hXu.2, sq_abs u, sq_abs b, sq_nonneg (|u|), sq_nonneg (|b|)]
    calc
      |(X + u) ^ 2 - b ^ 2 + p - (X ^ 2 + p)|
          ≤ 2 * (|X| * |u|) + |u| ^ 2 + |b| ^ 2 := h4
      _ ≤ (10 * |X| + 17 / 16) * |b| ^ 2 := by linarith
      _ ≤ 5 * (2 * |X| - 2 / 5) ^ 2 * |b| ^ 2 := h3
      _ = 5 * ((2 * |X| - 2 / 5) * |b|) ^ 2 := by ring
      _ ≤ 5 * (2 * (X + u) * b + y) ^ 2 := by linarith

/-- The `n`th orbit point of `c` is close to that of the real parameter `p`, with real
deviation at most five times the square of its imaginary part. -/
private def NearReal (p : ℝ) (c : ℂ) (n : ℕ) : Prop :=
  |(orbit c n 0).im| ≤ 1 / 20 ∧
    |(orbit c n 0).re - realOrbit p n| ≤ 5 * (orbit c n 0).im ^ 2 ∧
    |c.im| ≤ 5 / 14 * |(orbit c n 0).im|

private theorem nearReal_two {p : ℝ} (hp : -2 ≤ p) (hp' : p ≤ -19 / 10) {c : ℂ}
    (hre : c.re = p) (hsmall : |c.im| ≤ 1 / 60) :
    NearReal p c 2 ∧ |c.im| ≤ |(orbit c 2 0).im| := by
  have him2 : (orbit c 2 0).im = (2 * p + 1) * c.im := by
    have h := orbit_succ_im c 1
    rw [orbit_one, hre] at h
    exact h.trans (by ring)
  have hre2 : (orbit c 2 0).re = p ^ 2 - c.im ^ 2 + p := by
    have h := orbit_succ_re c 1
    rw [orbit_one, hre] at h
    exact h
  have hx2 : realOrbit p 2 = p ^ 2 + p := by
    change ((0 : ℝ) ^ 2 + p) ^ 2 + p = p ^ 2 + p
    ring
  have hy0 : 0 ≤ |c.im| := abs_nonneg _
  have habs : |(orbit c 2 0).im| = -(2 * p + 1) * |c.im| := by
    rw [him2, abs_mul, abs_of_neg (by linarith : 2 * p + 1 < 0)]
  have hdev : |(orbit c 2 0).re - realOrbit p 2| = c.im ^ 2 := by
    have h : (orbit c 2 0).re - realOrbit p 2 = -c.im ^ 2 := by
      rw [hre2, hx2]
      ring
    rw [h, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hone : 1 ≤ (2 * p + 1) ^ 2 := by nlinarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [habs]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * p + 4) hy0]
  · rw [hdev, him2]
    nlinarith [mul_le_mul_of_nonneg_right hone (sq_nonneg c.im), sq_nonneg c.im]
  · rw [habs]
    nlinarith [mul_nonneg (by linarith : 0 ≤ -(2 * p + 1) - 14 / 5) hy0]
  · rw [habs]
    nlinarith [mul_nonneg (by linarith : 0 ≤ -(2 * p + 1) - 14 / 5) hy0]

private theorem nearReal_step {p : ℝ} {c : ℂ} (hre : c.re = p) {n : ℕ}
    (hX : 19 / 20 ≤ |realOrbit p n|) (hX2 : |realOrbit p n| ≤ 2)
    (hX2' : |realOrbit p (n + 1)| ≤ 2) (h : NearReal p c n) :
    ‖orbit c (n + 1) 0‖ ≤ 3 ∧ 3 / 2 * |(orbit c n 0).im| ≤ |(orbit c (n + 1) 0).im| ∧
      (|(orbit c (n + 1) 0).im| ≤ 1 / 20 → NearReal p c (n + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := vertical_step (X := realOrbit p n) (p := p) hX hX2 h1 h2 h3
  have him' := orbit_succ_im c n
  have hre' := orbit_succ_re c n
  rw [hre] at hre'
  rw [← him'] at g1 g2 g3
  rw [← hre', ← realOrbit_succ] at g3
  have hb : |(orbit c (n + 1) 0).im| ≤ 1 / 4 := by linarith
  have hb2 : (orbit c (n + 1) 0).im ^ 2 ≤ 1 / 16 := by
    have h5 := abs_le.1 hb
    nlinarith [mul_nonneg (sub_nonneg.2 h5.1) (sub_nonneg.2 h5.2)]
  have hre3 : |(orbit c (n + 1) 0).re| ≤ 2 + 5 / 16 := by
    have h5 := abs_le.1
      (g3.trans (by linarith : 5 * (orbit c (n + 1) 0).im ^ 2 ≤ 5 / 16))
    have h6 := abs_le.1 hX2'
    exact abs_le.2 ⟨by linarith [h5.1, h6.1], by linarith [h5.2, h6.2]⟩
  refine ⟨?_, g1, fun hsmall => ⟨hsmall, g3, ?_⟩⟩
  · exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  · linarith [abs_nonneg (orbit c n 0).im]

/-- On the vertical line through such a parameter `p`, but off the real line, some orbit
point lies in the disk of radius three at height at least `1 / 20`. -/
theorem exists_orbit_off_real_line {p : ℝ} (hp : -2 ≤ p) (hp' : p ≤ -19 / 10)
    (hX : ∀ n, 19 / 20 ≤ |realOrbit p (n + 1)|) {c : ℂ} (hre : c.re = p) (him : c.im ≠ 0)
    (hsmall : |c.im| ≤ 1 / 60) :
    ∃ n, ‖orbit c n 0‖ ≤ 3 ∧ 1 / 20 ≤ |(orbit c n 0).im| := by
  by_contra hno
  have hlt : ∀ n, ‖orbit c n 0‖ ≤ 3 → |(orbit c n 0).im| < 1 / 20 :=
    fun n hn => not_le.1 fun h => hno ⟨n, hn, h⟩
  have hX2 : ∀ n, |realOrbit p n| ≤ 2 := fun n =>
    (realOrbit_abs_le hp (by linarith) n).trans (by linarith)
  have hinv : ∀ m : ℕ, NearReal p c (m + 2) ∧
      (3 / 2 : ℝ) ^ m * |c.im| ≤ |(orbit c (m + 2) 0).im| := by
    intro m
    induction m with
    | zero =>
      obtain ⟨h1, h2⟩ := nearReal_two hp hp' hre hsmall
      refine ⟨h1, ?_⟩
      rw [pow_zero, one_mul]
      exact h2
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨g1, g2, g3⟩ :=
        nearReal_step (n := m + 2) hre (hX (m + 1)) (hX2 (m + 2)) (hX2 (m + 2 + 1)) h1
      have h3 : (3 / 2 : ℝ) ^ (m + 1) * |c.im| ≤ |(orbit c (m + 2 + 1) 0).im| := by
        calc
          (3 / 2 : ℝ) ^ (m + 1) * |c.im| = 3 / 2 * ((3 / 2 : ℝ) ^ m * |c.im|) := by ring
          _ ≤ 3 / 2 * |(orbit c (m + 2) 0).im| := by linarith
          _ ≤ |(orbit c (m + 2 + 1) 0).im| := g2
      exact ⟨g3 (hlt _ g1).le, h3⟩
  have hy : 0 < |c.im| := abs_pos.2 him
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / 20 / |c.im|) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := (div_lt_iff₀ hy).1 hm
  obtain ⟨⟨h2, -, -⟩, h3⟩ := hinv m
  linarith

/-- Arbitrarily close to `-2` there is a real parameter `p > -2` of the Mandelbrot set for
which the vertical line through `p` meets the set only at `p`. -/
theorem exists_vertical_cut {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, -2 < p ∧ p < -2 + ε ∧ (p : ℂ) ∈ QuadraticTwinMLC.mandelbrot ∧
      ∀ c ∈ QuadraticTwinMLC.mandelbrot, c.re = p → c = (p : ℂ) := by
  obtain ⟨r, hr, hesc⟩ := Metric.eventually_nhds_iff.1 eventually_escape_off_real_line
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hδ : 0 < min ε (min (r ^ 2 / 8) (1 / 20000)) :=
    lt_min hε (lt_min (by linarith) (by norm_num))
  obtain ⟨p, hp1, hp2, hp3, hX⟩ := exists_real_parameter hδ
  have hd1 := min_le_left ε (min (r ^ 2 / 8) (1 / 20000))
  have hd2 := (min_le_right ε (min (r ^ 2 / 8) (1 / 20000))).trans (min_le_left _ _)
  have hd3 := (min_le_right ε (min (r ^ 2 / 8) (1 / 20000))).trans (min_le_right _ _)
  refine ⟨p, hp1, by linarith, ofReal_mem_mandelbrot hp1.le (by linarith),
    fun c hc hre => ?_⟩
  have hsq := re_sq_add_im_sq_le_four hc
  rw [hre] at hsq
  by_contra hne
  have him : c.im ≠ 0 := fun h => hne
    (Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [h, Complex.ofReal_im]))
  have hy2 : c.im ^ 2 ≤ 4 * (p + 2) := by nlinarith [sq_nonneg (p + 2)]
  have hsmall : |c.im| ≤ 1 / 60 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h60 : (1 / 60 : ℝ) ^ 2 = 1 / 3600 := by norm_num
    rw [h60]
    linarith
  have hnorm : ‖c + 2‖ ^ 2 ≤ 4 * (p + 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, hre,
      Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [hsq]
  have hdist : dist c (-2) < r := by
    rw [dist_eq_norm, sub_neg_eq_add]
    by_contra hge
    have h := pow_le_pow_left₀ hr.le (not_lt.1 hge) 2
    linarith
  obtain ⟨n, hn1, hn2⟩ := exists_orbit_off_real_line hp1.le hp3 hX hre him hsmall
  have hpos := hesc hdist (orbit c n 0) ⟨mem_closedBall_zero_iff.2 hn1, hn2⟩
  rw [QuadraticEscape.escape_iterate, (QuadraticEscape.escape_zero_iff_bounded c 0).2 hc,
    mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- Every other parameter of the Mandelbrot set is cut from `-2` by a single real parameter
of the set.  Connectedness of the set is not used. -/
theorem separated_neg_two :
    Separated (⟨-2, neg_two_mem⟩ : QuadraticTwinMLC.mandelbrot) := by
  intro x hx
  have hx' : (x : ℂ) ≠ -2 := fun h => hx (Subtype.ext h)
  have hre : -2 < (x : ℂ).re := neg_two_lt_re x.2 hx'
  obtain ⟨p, hp1, hp2, hpM, hcut⟩ := exists_vertical_cut (sub_pos.2 hre)
  have hp3 : p < (x : ℂ).re := by linarith
  refine ⟨⟨(p : ℂ), hpM⟩, ?_, ?_, {y | (y : ℂ).re < p}, {y | p < (y : ℂ).re},
    ?_, ?_, ?_, ?_, ?_, hp3⟩
  · intro h
    have h1 : (p : ℂ) = -2 := congrArg Subtype.val h
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re, neg_two_re] at h2
    linarith
  · intro h
    have h1 : (p : ℂ) = (x : ℂ) := congrArg Subtype.val h
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    linarith
  · exact isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    have h1 : (y : ℂ).re < p := hy
    have h2 : p < (y : ℂ).re := hy'
    linarith
  · ext y
    constructor
    · intro hy
      rcases lt_trichotomy (y : ℂ).re p with h | h | h
      · exact Or.inl h
      · exact absurd (Set.mem_singleton_iff.2 (Subtype.ext (hcut y y.2 h))) hy
      · exact Or.inr h
    · intro hy hyp
      have h : (y : ℂ).re = p := by
        rw [Set.mem_singleton_iff.1 hyp]
        exact Complex.ofReal_re p
      rcases hy with hy | hy
      · have h1 : (y : ℂ).re < p := hy
        linarith
      · have h1 : p < (y : ℂ).re := hy
        linarith
  · change (-2 : ℂ).re < p
    rw [neg_two_re]
    exact hp1

/-- The application at the parameter `-2`.  The only hypothesis left is connectedness of the
Mandelbrot set. -/
theorem neg_two_shrinking_connected_nhds
    (hconn : IsPreconnected QuadraticTwinMLC.mandelbrot) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 (⟨-2, neg_two_mem⟩ : QuadraticTwinMLC.mandelbrot) ∧
        IsConnected (N n)) ∧
      (𝓝 (⟨-2, neg_two_mem⟩ : QuadraticTwinMLC.mandelbrot)).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) :=
  mandelbrot_shrinking_connected_nhds hconn _ separated_neg_two

end VerticalCuts

end CutpointSeparation
