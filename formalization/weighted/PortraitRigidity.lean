import FirstMandelbrotCut
import MandelbrotConnected
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# What is left of local connectivity: periodic rays must tell parameters apart

1. `exists_connected_nhds_of_finiteCut`: in a compact connected Hausdorff space, if finite sets
   cut every other point from `c`, then `c` has arbitrarily small connected neighborhoods.
2. `tangent_finite`: for each period `n` there are only finitely many parameters with a fixed
   point of the `n`-th iterate of multiplier one.
3. So two parameters of the Mandelbrot set that periodic rays tell apart (`ToldApart`) are cut
   from each other by a finite set (`finiteCut_of_toldApart`), and a parameter that they tell
   apart from every other one has small connected neighborhoods
   (`shrinking_connected_nhds_of_toldApart`).
4. `connected_subset_portraitClass` says where this method stops: it cannot see inside a
   connected set of parameters that has no fixed point of multiplier one for any period.

That the class of a given parameter is a single point is a hypothesis of the last theorem in
step 3.  It is not proved here for any parameter.
-/

open Set Filter Topology QuadraticEscape
open scoped ComplexConjugate
namespace PortraitRigidity
open RayLanding JuliaExterior

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- A finite set `A` that does not contain `c` cuts `x` from `c`: the complement of `A` is a
disjoint union of two open sets, one containing `c` and the other containing `x`. -/
def FiniteCut (c x : X) : Prop :=
  ∃ A : Set X, A.Finite ∧ c ∉ A ∧ ∃ U V : Set X,
    IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ Aᶜ = U ∪ V ∧ c ∈ U ∧ x ∈ V

/-- In a connected compact Hausdorff space, let `W` be open and different from its closure.  Then
every component of the closure meets the boundary. -/
theorem component_meets_boundary [T2Space X] [CompactSpace X] [PreconnectedSpace X] {W : Set X}
    (hW : IsOpen W) (hfin : (closure W \ W).Finite) (hne : (closure W \ W).Nonempty)
    (z : closure W) : ∃ b : closure W, (b : X) ∉ W ∧ b ∈ connectedComponent z := by
  haveI : CompactSpace (closure W) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  by_contra hcon
  push Not at hcon
  have h1 : ∀ b : closure W, ∃ Q : Set (closure W), IsClopen Q ∧ z ∈ Q ∧ ((b : X) ∉ W → b ∉ Q) := by
    intro b
    by_cases hb : (b : X) ∈ W
    · exact ⟨univ, isClopen_univ, mem_univ _, fun h => absurd hb h⟩
    · have h2 := hcon b hb
      rw [connectedComponent_eq_iInter_isClopen] at h2
      simp only [mem_iInter, not_forall] at h2
      obtain ⟨⟨Q, hQ, hz⟩, hb'⟩ := h2
      exact ⟨Q, hQ, hz, fun _ => hb'⟩
  choose Q hQ hzQ hbQ using h1
  have hB : {b : closure W | (b : X) ∉ W}.Finite :=
    Finite.of_finite_image (hfin.subset (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩))
      Subtype.val_injective.injOn
  set P : Set (closure W) := ⋂ b ∈ {b : closure W | (b : X) ∉ W}, Q b with hP
  have hPc : IsClopen P := hB.isClopen_biInter fun b _ => hQ b
  have hzP : z ∈ P := mem_iInter₂.2 fun b _ => hzQ b
  have hPW : ∀ b ∈ P, (b : X) ∈ W := by
    intro b hb
    by_contra h
    exact hbQ b h (mem_iInter₂.1 hb b h)
  have hcl : IsClosed (Subtype.val '' P) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ hPc.1
  have hop : IsOpen (Subtype.val '' P) := by
    obtain ⟨O, hO, hOP⟩ := isOpen_induced_iff.1 hPc.2
    have : Subtype.val '' P = W ∩ O := by
      ext x
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨hPW b hb, by rw [← hOP] at hb; exact hb⟩
      · rintro ⟨hx, hxO⟩
        exact ⟨⟨x, subset_closure hx⟩, by rw [← hOP]; exact hxO, rfl⟩
    rw [this]; exact hW.inter hO
  have huniv : Subtype.val '' P = univ :=
    IsClopen.eq_univ ⟨hcl, hop⟩ ⟨z, z, hzP, rfl⟩
  obtain ⟨b, hb, hbW⟩ := hne
  obtain ⟨b', hb', rfl⟩ : b ∈ Subtype.val '' P := by rw [huniv]; trivial
  exact hbW (hPW b' hb')

/-- **Finite cuts give small connected neighborhoods.** -/
theorem exists_connected_nhds_of_finiteCut [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    {c : X} (h : ∀ x : X, x ≠ c → FiniteCut c x) :
    ∀ O ∈ 𝓝 c, ∃ N ∈ 𝓝 c, IsConnected N ∧ N ⊆ O := by
  intro O hO
  obtain ⟨O', hO'O, hO', hcO'⟩ := mem_nhds_iff.1 hO
  have h' : ∀ x : (O'ᶜ : Set X), FiniteCut c x := fun x =>
    h x fun hx => x.2 (by rw [hx]; exact hcO')
  choose A hA hcA U V hU hV hUV hAUV hcU hxV using h'
  obtain ⟨t, ht⟩ := hO'.isClosed_compl.isCompact.elim_finite_subcover V hV
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  set W : Set X := ⋂ i ∈ t, U i with hW
  have hWo : IsOpen W := isOpen_biInter_finset fun i _ => hU i
  have hcW : c ∈ W := mem_iInter₂.2 fun i _ => hcU i
  have hclV : ∀ x ∈ closure W, ∀ i ∈ t, x ∉ V i := by
    intro x hx i hi hxi
    obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 hx (V i) (hV i) hxi
    exact disjoint_left.1 (hUV i) (mem_iInter₂.1 hyW i hi) hy
  have hclO : closure W ⊆ O := by
    intro x hx
    by_contra hxO
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht fun h => hxO (hO'O h))
    exact hclV x hx i hi hxi
  have hfin : (closure W \ W).Finite := by
    refine (t.finite_toSet.biUnion fun i _ => hA i).subset ?_
    rintro x ⟨hx, hxW⟩
    by_contra hcon
    refine hxW (mem_iInter₂.2 fun i hi => ?_)
    have h1 : x ∈ (A i)ᶜ := fun h => hcon (mem_iUnion₂.2 ⟨i, hi, h⟩)
    rw [hAUV i] at h1
    exact h1.resolve_right (hclV x hx i hi)
  rcases (closure W \ W).eq_empty_or_nonempty with he | hne
  · have hcl : IsClosed W := isClosed_of_closure_subset (sdiff_eq_empty.1 he)
    have huniv : W = univ := IsClopen.eq_univ ⟨hcl, hWo⟩ ⟨c, hcW⟩
    refine ⟨W, hWo.mem_nhds hcW, ⟨⟨c, hcW⟩, ?_⟩, subset_closure.trans hclO⟩
    rw [huniv]; exact isPreconnected_univ
  · set c' : closure W := ⟨c, subset_closure hcW⟩ with hc'
    have hmeet := component_meets_boundary hWo hfin hne
    have hB : {b : closure W | (b : X) ∉ W}.Finite :=
      Finite.of_finite_image (hfin.subset (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩))
        Subtype.val_injective.injOn
    -- the other components form a closed set
    set R : Set (closure W) := ⋃ b ∈ {b : closure W | (b : X) ∉ W} \ connectedComponent c',
      connectedComponent b with hR
    have hRc : IsClosed R := (hB.subset sdiff_subset).isClosed_biUnion
      fun b _ => isClosed_connectedComponent
    have hcR : c' ∉ R := by
      intro h1
      obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 h1
      exact hb.2 (connectedComponent_eq hb' ▸ mem_connectedComponent)
    have hsub : Rᶜ ⊆ connectedComponent c' := by
      intro z hz
      obtain ⟨b, hb, hbz⟩ := hmeet z
      by_cases h1 : b ∈ connectedComponent c'
      · have h2 := connectedComponent_eq hbz
        have h3 := connectedComponent_eq h1
        rw [h3, ← h2]; exact mem_connectedComponent
      · exact absurd (mem_iUnion₂.2 ⟨b, ⟨hb, h1⟩, by
          rw [← connectedComponent_eq hbz]; exact mem_connectedComponent⟩) hz
    refine ⟨Subtype.val '' connectedComponent c', ?_, ?_, ?_⟩
    · have h1 : connectedComponent c' ∈ 𝓝 c' :=
        Filter.mem_of_superset (hRc.isOpen_compl.mem_nhds hcR) hsub
      have h2 : closure W ∈ 𝓝 c := Filter.mem_of_superset (hWo.mem_nhds hcW) subset_closure
      have h3 : map Subtype.val (𝓝 c') = 𝓝 c := by
        rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.2 h2]
      rw [← h3]; exact image_mem_map h1
    · exact ⟨⟨c, c', mem_connectedComponent, rfl⟩,
        isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
    · rintro _ ⟨z, -, rfl⟩
      exact hclO z.2

end Topology

section Finite

open Polynomial

/-- The iterate as a polynomial in the point, with coefficients polynomials in the parameter. -/
noncomputable def iter : ℕ → ℂ[X][X]
  | 0 => X
  | n + 1 => iter n ^ 2 + C X

theorem eval_iter (c z : ℂ) (n : ℕ) :
    ((iter n).map (evalRingHom c)).eval z = orbit c n z := by
  induction n with
  | zero => simp [iter, orbit]
  | succ n ih =>
    change _ = orbit c n z ^ 2 + c
    rw [← ih]; simp [iter]

theorem iter_monic (n : ℕ) : (iter n).Monic ∧ (iter n).natDegree = 2 ^ n := by
  induction n with
  | zero => exact ⟨monic_X, by simp [iter]⟩
  | succ n ih =>
    have h1 : (iter n ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [ih.1.natDegree_pow, ih.2]; ring
    have h2 : (C (X : ℂ[X]) : ℂ[X][X]).degree < (iter n ^ 2).degree := by
      refine degree_C_le.trans_lt ?_
      rw [← natDegree_pos_iff_degree_pos, h1]; positivity
    refine ⟨(ih.1.pow 2).add_of_left h2, ?_⟩
    rw [iter, natDegree_add_eq_left_of_degree_lt h2, h1]

/-- The polynomial whose roots are the fixed points of the iterate. -/
noncomputable def fixedPoly (n : ℕ) : ℂ[X][X] := iter n - X

theorem fixedPoly_monic {n : ℕ} (hn : 0 < n) :
    (fixedPoly n).Monic ∧ (fixedPoly n).natDegree = 2 ^ n := by
  have h2 : (X : ℂ[X][X]).degree < (iter n).degree := by
    rw [degree_X, degree_eq_natDegree (iter_monic n).1.ne_zero, (iter_monic n).2]
    exact_mod_cast Nat.one_lt_two_pow hn.ne'
  exact ⟨(iter_monic n).1.sub_of_left h2, by
    rw [fixedPoly, natDegree_sub_eq_left_of_natDegree_lt ?_, (iter_monic n).2]
    · rw [natDegree_X, (iter_monic n).2]; exact Nat.one_lt_two_pow hn.ne'⟩

theorem eval_fixedPoly (c z : ℂ) (n : ℕ) :
    ((fixedPoly n).map (evalRingHom c)).eval z = orbit c n z - z := by
  rw [fixedPoly, Polynomial.map_sub, eval_sub, eval_iter]; simp

theorem eval_derivative_fixedPoly (c z : ℂ) (n : ℕ) :
    (derivative ((fixedPoly n).map (evalRingHom c))).eval z = deriv (orbit c n) z - 1 := by
  rw [← Polynomial.deriv]
  have h1 : (fun x => ((fixedPoly n).map (evalRingHom c)).eval x) = fun x => orbit c n x - x :=
    funext fun x => eval_fixedPoly c x n
  rw [h1]
  exact ((differentiable_orbit c n z).hasDerivAt.sub (hasDerivAt_id z)).deriv

/-- The discriminant of the fixed point equation, as a polynomial in the parameter. -/
noncomputable def disc (n : ℕ) : ℂ[X] := (fixedPoly n).resultant (derivative (fixedPoly n))

theorem disc_eval_ne_zero_iff (c : ℂ) {n : ℕ} (hn : 0 < n) :
    (disc n).eval c ≠ 0 ↔ IsCoprime ((fixedPoly n).map (evalRingHom c))
      (derivative ((fixedPoly n).map (evalRingHom c))) := by
  have hm := fixedPoly_monic hn
  have h1 : ((fixedPoly n).map (evalRingHom c)).natDegree = (fixedPoly n).natDegree :=
    hm.1.natDegree_map _
  have h2 : (derivative ((fixedPoly n).map (evalRingHom c))).natDegree =
      (derivative (fixedPoly n)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, h1]
  rw [← isUnit_resultant_iff_isCoprime (hm.1.map _), isUnit_iff_ne_zero, h1, h2, derivative_map,
    resultant_map_map]
  rfl

theorem mem_tangent_iff (c : ℂ) (n : ℕ) : c ∈ tangent n ↔ ∃ z : ℂ,
    ((fixedPoly n).map (evalRingHom c)).eval z = 0 ∧
      (derivative ((fixedPoly n).map (evalRingHom c))).eval z = 0 := by
  simp only [eval_fixedPoly, eval_derivative_fixedPoly, sub_eq_zero]; rfl

theorem disc_ne_zero {n : ℕ} (hn : 0 < n) : disc n ≠ 0 := by
  intro h0
  have h1 : ¬IsCoprime ((fixedPoly n).map (evalRingHom 0))
      (derivative ((fixedPoly n).map (evalRingHom (0 : ℂ)))) := by
    rw [← disc_eval_ne_zero_iff 0 hn, h0]; simp
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at h1
  push Not at h1
  obtain ⟨z, h2, h3⟩ := h1
  rw [coe_aeval_eq_eval, eval_fixedPoly] at h2
  rw [coe_aeval_eq_eval, eval_derivative_fixedPoly] at h3
  have h4 : ∀ (k : ℕ) (z : ℂ), orbit 0 k z = z ^ 2 ^ k := by
    intro k z
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      change orbit 0 k z ^ 2 + 0 = _
      rw [ih, add_zero, ← pow_mul, ← pow_succ]
  have h5 : deriv (orbit 0 n) z = 2 ^ n * z ^ (2 ^ n - 1) := by
    rw [funext (h4 n)]; simp
  rw [h4, sub_eq_zero] at h2
  rw [h5, sub_eq_zero] at h3
  have h6 : 1 < 2 ^ n := Nat.one_lt_two_pow hn.ne'
  have h7 : (2 : ℂ) ^ n * z = z := by
    calc (2 : ℂ) ^ n * z = 2 ^ n * (z ^ (2 ^ n - 1) * z) := by
          rw [← pow_succ, Nat.sub_add_cancel h6.le, h2]
      _ = z := by rw [← mul_assoc, h3, one_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [zero_pow (by omega), mul_zero] at h3
    exact zero_ne_one h3
  · have h8 : (2 : ℂ) ^ n = 1 := mul_right_cancel₀ hz (by rw [h7, one_mul])
    have h9 : 2 ^ n = 1 := by exact_mod_cast h8
    omega

/-- **For each period there are only finitely many parameters with a fixed point of multiplier
one.** -/
theorem tangent_finite {n : ℕ} (hn : 0 < n) : (tangent n).Finite := by
  refine ((disc n).roots.toFinset.finite_toSet).subset fun c hc => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (disc_ne_zero hn), IsRoot]
  by_contra h
  obtain ⟨a, b, hab⟩ := (disc_eval_ne_zero_iff c hn).1 h
  obtain ⟨z, h1, h2⟩ := (mem_tangent_iff c n).1 hc
  have := congrArg (eval z) hab
  rw [eval_add, eval_mul, eval_mul, h1, h2, eval_one, mul_zero, mul_zero, add_zero] at this
  exact zero_ne_one this

end Finite

/-- Two periodic rays tell the parameters `c` and `x` apart: they land together for one of them
and not for the other, and neither has a fixed point of multiplier one for that period. -/
def ToldApart (c x : ℂ) : Prop :=
  ∃ n > 0, ∃ e e' : ℂ, ‖e‖ = 1 ∧ ‖e'‖ = 1 ∧ e ^ 2 ^ n = e ∧ e' ^ 2 ^ n = e' ∧
    c ∉ tangent n ∧ x ∉ tangent n ∧ ¬(Together c e e' ↔ Together x e e')

theorem mem_bounded (z : QuadraticTwinMLC.mandelbrot) : (z : ℂ) ∈ bounded :=
  (Set.ext_iff.1 QuadraticTwinMLC.mandelbrot_eq_zero_escape z).1 z.2

theorem finiteCut_of_toldApart {c x : QuadraticTwinMLC.mandelbrot} (h : ToldApart c x) :
    FiniteCut c x := by
  obtain ⟨n, hn, e, e', he, he', hp, hp', hc, hx, hne⟩ := h
  set A : Set QuadraticTwinMLC.mandelbrot := {z | (z : ℂ) ∈ tangent n} with hA
  have hAf : A.Finite := (tangent_finite hn).preimage Subtype.val_injective.injOn
  have hEq : QuadraticTwinMLC.mandelbrot = bounded := QuadraticTwinMLC.mandelbrot_eq_zero_escape
  have hloc : ∀ z ∉ A, ∀ᶠ w : QuadraticTwinMLC.mandelbrot in 𝓝 z,
      w ∉ A ∧ (Together w e e' ↔ Together z e e') := by
    intro z hz
    have h2 := together_locally_constant (mem_bounded z) he he' hn hp hp'
      (fun y hy hd => hz ⟨y, hy.fixed (mem_bounded z) he hp, hd⟩)
      fun y hy hd => hz ⟨y, hy.fixed (mem_bounded z) he' hp', hd⟩
    rw [← hEq, nhdsWithin_eq_map_subtype_coe z.2, eventually_map] at h2
    exact Filter.Eventually.and (hAf.isClosed.isOpen_compl.mem_nhds hz) h2
  have hopen : ∀ p : Prop, IsOpen {z | z ∉ A ∧ (Together (z : ℂ) e e' ↔ p)} := by
    intro p
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [hloc z hz.1] with w hw using ⟨hw.1, hw.2.trans hz.2⟩
  refine ⟨A, hAf, hc, {z | z ∉ A ∧ (Together (z : ℂ) e e' ↔ Together (c : ℂ) e e')},
    {z | z ∉ A ∧ (Together (z : ℂ) e e' ↔ ¬Together (c : ℂ) e e')}, hopen _, hopen _, ?_, ?_,
    ⟨hc, Iff.rfl⟩, hx, ?_⟩
  · refine disjoint_left.2 fun z h h' => ?_
    have h1 := h.2; have h2 := h'.2; tauto
  · ext z
    simp only [mem_compl_iff, mem_union, mem_setOf_eq]
    tauto
  · tauto

/-- **What is left of local connectivity at `c`.**  If periodic rays tell `c` apart from every
other parameter of the Mandelbrot set, then `c` has a decreasing basis of connected
neighborhoods whose diameters tend to zero. -/
theorem shrinking_connected_nhds_of_toldApart (c : QuadraticTwinMLC.mandelbrot)
    (h : ∀ x : QuadraticTwinMLC.mandelbrot, x ≠ c → ToldApart c x) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  haveI : PreconnectedSpace QuadraticTwinMLC.mandelbrot :=
    Subtype.preconnectedSpace MandelbrotConnected.mandelbrot_isConnected.isPreconnected
  exact CutpointSeparation.exists_shrinking_connected_nhds
    (exists_connected_nhds_of_finiteCut fun x hx => finiteCut_of_toldApart (h x hx))

/-- The parameters that periodic rays do not tell apart from `c`. -/
def portraitClass (c : ℂ) : Set ℂ := {x | x ∈ bounded ∧ ¬ToldApart c x}

/-- **The obstruction.**  A connected subset of the Mandelbrot set through `c` that contains no
parameter with a fixed point of multiplier one, for any period, lies in the class of `c`.  So
cuts by periodic rays say nothing about its size. -/
theorem connected_subset_portraitClass {S : Set ℂ} (hS : IsPreconnected S) (hSM : S ⊆ bounded)
    (hST : ∀ n > 0, Disjoint S (tangent n)) {c : ℂ} (hc : c ∈ S) : S ⊆ portraitClass c := by
  rintro x hx
  refine ⟨hSM hx, ?_⟩
  rintro ⟨n, hn, e, e', he, he', hp, hp', -, -, hne⟩
  exact hne (tangent_separates he he' hn hp hp' hS hSM (hST n hn) hc hx)

/-- The hypothesis of the main theorem says exactly that the class of `c` is a single point. -/
theorem toldApart_all_iff {c : ℂ} (hc : c ∈ bounded) :
    (∀ x ∈ bounded, x ≠ c → ToldApart c x) ↔ portraitClass c = {c} := by
  constructor
  · intro h
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      by_contra hne
      exact hx' (h x hx hne)
    · rintro rfl
      exact ⟨hc, fun ⟨_, _, _, _, _, _, _, _, _, _, hne⟩ => hne Iff.rfl⟩
  · intro h x hx hne
    by_contra hcon
    have : x ∈ portraitClass c := ⟨hx, hcon⟩
    rw [h] at this
    exact hne this

/-- The main theorem in terms of the class. -/
theorem shrinking_connected_nhds_of_portraitClass (c : QuadraticTwinMLC.mandelbrot)
    (h : portraitClass c = {(c : ℂ)}) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) :=
  shrinking_connected_nhds_of_toldApart c fun x hx =>
    (toldApart_all_iff (mem_bounded c)).2 h x (mem_bounded x) fun h' => hx (Subtype.ext h')

end PortraitRigidity
