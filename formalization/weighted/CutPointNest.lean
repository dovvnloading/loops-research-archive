import QuadraticTwinMLC

/-!
# From a nest with cut points to connected neighborhoods

Let `X` be a compact connected Hausdorff space and let `c` be a point of `X`.  Suppose that
sets `C n` shrink to `c`, and that every point `x` outside some `C n` is separated from `c`
by a third point `p`: the points `x` and `c` lie in different components of `X \ {p}`.  This
module proves that the closed connected neighborhoods of `c` then form a neighborhood basis.

It also proves a local form.  If only the points outside an open set `U` are separated from
`c`, by open sets whose frontier is at most one point, then `U` contains a closed connected
neighborhood of `c`.  The last section states both forms for this archive's Mandelbrot set.

**Nothing here proves MLC or `H4_RIGIDITY`.**  For the Mandelbrot set, connectedness, the cut
points and the trivial intersection of the nest are explicit hypotheses.

The topology is classical.  The complement of a component is connected by a theorem of
Kuratowski, components of compact Hausdorff spaces are intersections of clopen sets
(Mathlib), and the step from separating points to connected neighborhoods is known for
dendrites and, for the Mandelbrot set, from Schleicher's work on fibers.  The proofs below
are written for this archive.
-/

open Filter Topology Set

namespace CutPointNest

variable {X : Type*} [TopologicalSpace X]

/-! ### Complements of components -/

/-- Let `M` be a nonempty connected subset of a connected space.  If the complement of `M` is
covered by two open sets `u` and `v` that do not meet outside `M`, then `M ∪ v` is connected
(Kuratowski). -/
theorem isPreconnected_union_of_separated_compl [PreconnectedSpace X] {M u v : Set X}
    (hM : IsPreconnected M) (hne : M.Nonempty) (hu : IsOpen u) (hv : IsOpen v)
    (hcover : ∀ x, x ∉ M → x ∈ u ∨ x ∈ v) (hdisj : ∀ x, x ∉ M → x ∈ u → x ∉ v) :
    IsPreconnected (M ∪ v) := by
  obtain ⟨m, hm⟩ := hne
  have hMv : ∀ z, z ∈ M → z ∈ M ∪ v := fun z hz => mem_union_left v hz
  have hvM : ∀ z, z ∈ v → z ∈ M ∪ v := fun z hz => mem_union_right M hz
  have huniv : IsPreconnected (univ : Set X) := isPreconnected_univ
  have key : ∀ a b : Set X, IsOpen a → IsOpen b → M ∪ v ⊆ a ∪ b →
      (∀ z, z ∈ M ∪ v → z ∈ a → z ∉ b) → m ∈ a → ∀ y, y ∈ M ∪ v → y ∉ b := by
    intro a b ha hb hab hno hma y hy hyb
    have hMa : ∀ z, z ∈ M → z ∈ a := by
      intro z hz
      rcases hab (hMv z hz) with hza | hzb
      · exact hza
      · obtain ⟨w, hwM, hwa, hwb⟩ :=
          hM a b ha hb (fun t ht => hab (hMv t ht)) ⟨m, hm, hma⟩ ⟨z, hz, hzb⟩
        exact absurd hwb (hno w (hMv w hwM) hwa)
    have hyv : y ∈ v := by
      rcases hy with hyM | hyv
      · exact absurd hyb (hno y (hMv y hyM) (hMa y hyM))
      · exact hyv
    have hcov : (univ : Set X) ⊆ (u ∪ a) ∪ (v ∩ b) := by
      intro x _
      by_cases hxM : x ∈ M
      · exact Or.inl (Or.inr (hMa x hxM))
      · rcases hcover x hxM with hxu | hxv
        · exact Or.inl (Or.inl hxu)
        · rcases hab (hvM x hxv) with hxa | hxb
          · exact Or.inl (Or.inr hxa)
          · exact Or.inr ⟨hxv, hxb⟩
    obtain ⟨w, -, hw, hwv, hwb⟩ := huniv (u ∪ a) (v ∩ b) (hu.union ha) (hv.inter hb) hcov
      ⟨m, mem_univ m, Or.inr hma⟩ ⟨y, mem_univ y, hyv, hyb⟩
    rcases hw with hwu | hwa
    · by_cases hwM : w ∈ M
      · exact hno w (hMv w hwM) (hMa w hwM) hwb
      · exact hdisj w hwM hwu hwv
    · exact hno w (hvM w hwv) hwa hwb
  intro a b ha hb hab hxa hyb
  obtain ⟨x, hx, hxa⟩ := hxa
  obtain ⟨y, hy, hyb⟩ := hyb
  by_contra hempty
  have hno : ∀ z, z ∈ M ∪ v → z ∈ a → z ∉ b :=
    fun z hz hza hzb => hempty ⟨z, hz, hza, hzb⟩
  rcases hab (hMv m hm) with hma | hmb
  · exact key a b ha hb hab hno hma y hy hyb
  · exact key b a hb ha (fun z hz => Or.symm (hab hz))
      (fun z hz hzb hza => hno z hz hza hzb) hmb x hx hxa

/-- In a connected space, remove a point `p` and take one component of what is left.  The
complement of that component is connected (Kuratowski). -/
theorem isPreconnected_compl_connectedComponentIn [PreconnectedSpace X] {p q : X}
    (hqp : q ≠ p) : IsPreconnected (connectedComponentIn ({p}ᶜ : Set X) q)ᶜ := by
  have hqF : q ∈ ({p}ᶜ : Set X) := fun h => hqp (mem_singleton_iff.mp h)
  have hqM : q ∈ connectedComponentIn ({p}ᶜ : Set X) q := mem_connectedComponentIn hqF
  have hpM : p ∉ connectedComponentIn ({p}ᶜ : Set X) q := fun h =>
    connectedComponentIn_subset ({p}ᶜ : Set X) q h (mem_singleton p)
  have key : ∀ u v : Set X, IsOpen u → IsOpen v →
      (connectedComponentIn ({p}ᶜ : Set X) q)ᶜ ⊆ u ∪ v →
      (∀ x, x ∉ connectedComponentIn ({p}ᶜ : Set X) q → x ∈ u → x ∉ v) → p ∈ u →
      ∀ y, y ∉ connectedComponentIn ({p}ᶜ : Set X) q → y ∉ v := by
    intro u v hu hv hcov hdis hpu y hy hyv
    have hpv : p ∉ v := hdis p hpM hpu
    have hpre : IsPreconnected (connectedComponentIn ({p}ᶜ : Set X) q ∪ v) :=
      isPreconnected_union_of_separated_compl isPreconnected_connectedComponentIn ⟨q, hqM⟩
        hu hv (fun x (hx : x ∈ (connectedComponentIn ({p}ᶜ : Set X) q)ᶜ) => hcov hx) hdis
    have hsub : connectedComponentIn ({p}ᶜ : Set X) q ∪ v ⊆ ({p}ᶜ : Set X) := by
      rintro x (hx | hx)
      · exact connectedComponentIn_subset ({p}ᶜ : Set X) q hx
      · intro hxp
        rw [mem_singleton_iff.mp hxp] at hx
        exact hpv hx
    exact hy (hpre.subset_connectedComponentIn (mem_union_left v hqM) hsub
      (mem_union_right _ hyv))
  intro u v hu hv hcov hxu hyv
  obtain ⟨x, hxM, hxu⟩ := hxu
  obtain ⟨y, hyM, hyv⟩ := hyv
  by_contra hempty
  have hdis : ∀ z, z ∉ connectedComponentIn ({p}ᶜ : Set X) q → z ∈ u → z ∉ v :=
    fun z hz hzu hzv => hempty ⟨z, hz, hzu, hzv⟩
  have hpM' : p ∈ (connectedComponentIn ({p}ᶜ : Set X) q)ᶜ := hpM
  rcases hcov hpM' with hpu | hpv
  · exact key u v hu hv hcov hdis hpu y hyM hyv
  · exact key v u hv hu (fun z hz => Or.symm (hcov hz))
      (fun z hz hzv hzu => hdis z hz hzu hzv) hpv x hxM hxu

/-- A component of `F` is relatively closed in `F`. -/
theorem mem_connectedComponentIn_of_mem_closure {F : Set X} {x z : X}
    (hz : z ∈ closure (connectedComponentIn F x)) (hzF : z ∈ F) :
    z ∈ connectedComponentIn F x := by
  have hne : (connectedComponentIn F x).Nonempty := closure_nonempty_iff.mp ⟨z, hz⟩
  have hxF : x ∈ F := connectedComponentIn_nonempty_iff.mp hne
  have hcomp : IsPreconnected (connectedComponentIn F x) := isPreconnected_connectedComponentIn
  have hpre : IsPreconnected (insert z (connectedComponentIn F x)) :=
    hcomp.subset_closure (subset_insert z _) (insert_subset hz subset_closure)
  exact hpre.subset_connectedComponentIn (mem_insert_of_mem z (mem_connectedComponentIn hxF))
    (insert_subset hzF (connectedComponentIn_subset F x)) (mem_insert z _)

/-- Adding the removed point to a component of its complement gives a closed set. -/
theorem isClosed_insert_connectedComponentIn [T1Space X] (p c : X) :
    IsClosed (insert p (connectedComponentIn ({p}ᶜ : Set X) c)) := by
  refine isClosed_of_closure_subset ?_
  intro z hz
  by_cases hzp : z = p
  · exact Or.inl hzp
  · rw [insert_eq, closure_union, closure_singleton] at hz
    have hzF : z ∈ ({p}ᶜ : Set X) := fun h => hzp (mem_singleton_iff.mp h)
    rcases hz with hz | hz
    · exact absurd hz hzF
    · exact Or.inr (mem_connectedComponentIn_of_mem_closure hz hzF)

/-- Suppose a point `q`, different from `c` and `p`, separates `p` from `c`.  Then the
component of `c` in the complement of `p` is a neighborhood of `c`. -/
theorem connectedComponentIn_mem_nhds_of_separated [PreconnectedSpace X] {c p q : X}
    (hqc : q ≠ c) (hqp : q ≠ p) (hsep : p ∉ connectedComponentIn ({q}ᶜ : Set X) c) :
    connectedComponentIn ({p}ᶜ : Set X) c ∈ 𝓝 c := by
  have hpq : p ∈ ({q}ᶜ : Set X) := fun h => hqp (mem_singleton_iff.mp h).symm
  have hcq : c ∈ ({q}ᶜ : Set X) := fun h => hqc (mem_singleton_iff.mp h).symm
  have hqp' : q ∈ ({p}ᶜ : Set X) := fun h => hqp (mem_singleton_iff.mp h)
  have hpP : p ∈ connectedComponentIn ({q}ᶜ : Set X) p := mem_connectedComponentIn hpq
  have hcP : c ∉ connectedComponentIn ({q}ᶜ : Set X) p := by
    intro h
    apply hsep
    rw [← connectedComponentIn_eq h]
    exact hpP
  have hccl : c ∉ closure (connectedComponentIn ({q}ᶜ : Set X) p) := fun h =>
    hcP (mem_connectedComponentIn_of_mem_closure h hcq)
  have hpS : p ∈ (connectedComponentIn ({p}ᶜ : Set X) q)ᶜ := fun h =>
    connectedComponentIn_subset ({p}ᶜ : Set X) q h (mem_singleton p)
  have hsub : (connectedComponentIn ({p}ᶜ : Set X) q)ᶜ ⊆
      connectedComponentIn ({q}ᶜ : Set X) p := by
    refine (isPreconnected_compl_connectedComponentIn hqp).subset_connectedComponentIn hpS ?_
    intro x hx hxq
    rw [mem_singleton_iff.mp hxq] at hx
    exact hx (mem_connectedComponentIn hqp')
  have hopen : IsOpen (closure (connectedComponentIn ({q}ᶜ : Set X) p))ᶜ :=
    isClosed_closure.isOpen_compl
  have hmem : connectedComponentIn ({p}ᶜ : Set X) q ∈ 𝓝 c := by
    refine mem_of_superset (hopen.mem_nhds hccl) ?_
    intro x hx
    by_contra hxM
    have hxM' : x ∈ (connectedComponentIn ({p}ᶜ : Set X) q)ᶜ := hxM
    exact hx (subset_closure (hsub hxM'))
  have hcM : c ∈ connectedComponentIn ({p}ᶜ : Set X) q := mem_of_mem_nhds hmem
  rw [connectedComponentIn_eq hcM] at hmem
  exact hmem

/-! ### Connected traces -/

/-- Let the component of `z` in a compact set `K` lie in an open set `W`.  Then some
relatively clopen subset of `K` contains `z` and lies in `W`. -/
theorem exists_relClopen_of_component_subset [T2Space X] {K W : Set X} (hK : IsCompact K)
    (hW : IsOpen W) {z : X} (hz : z ∈ K) (hsub : connectedComponentIn K z ⊆ W) :
    ∃ O G : Set X, IsClosed O ∧ IsOpen G ∧ z ∈ O ∧ O ⊆ W ∧ O = K ∩ G := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hWK : IsOpen ((Subtype.val : K → X) ⁻¹' W) := hW.preimage continuous_subtype_val
  have hcomp : connectedComponent (⟨z, hz⟩ : K) ⊆ (Subtype.val : K → X) ⁻¹' W := by
    intro y hy
    have hy' : (y : X) ∈ connectedComponentIn K z := by
      rw [connectedComponentIn_eq_image hz]
      exact mem_image_of_mem _ hy
    exact hsub hy'
  haveI : Nonempty {s : Set K // IsClopen s ∧ (⟨z, hz⟩ : K) ∈ s} :=
    ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  have hclosed : ∀ s : {s : Set K // IsClopen s ∧ (⟨z, hz⟩ : K) ∈ s}, IsClosed (s : Set K) :=
    fun s => s.2.1.1
  have hdir : Directed (· ⊇ ·)
      (fun s : {s : Set K // IsClopen s ∧ (⟨z, hz⟩ : K) ∈ s} => (s : Set K)) := by
    intro s t
    exact ⟨⟨(s : Set K) ∩ (t : Set K), s.2.1.inter t.2.1, s.2.2, t.2.2⟩,
      inter_subset_left, inter_subset_right⟩
  have hnhds : ∀ y ∈ ⋂ s : {s : Set K // IsClopen s ∧ (⟨z, hz⟩ : K) ∈ s}, (s : Set K),
      (Subtype.val : K → X) ⁻¹' W ∈ 𝓝 y := by
    intro y hy
    have hy' : y ∈ connectedComponent (⟨z, hz⟩ : K) := by
      rw [connectedComponent_eq_iInter_isClopen (⟨z, hz⟩ : K)]
      exact hy
    exact hWK.mem_nhds (hcomp hy')
  obtain ⟨⟨s, hs, hzs⟩, hsW⟩ := exists_subset_nhds_of_compactSpace hdir hclosed hnhds
  have hsW' : s ⊆ (Subtype.val : K → X) ⁻¹' W := hsW
  obtain ⟨G, hG, hGs⟩ := isOpen_induced_iff.mp hs.isOpen
  refine ⟨Subtype.val '' s, G, (hs.isClosed.isCompact.image continuous_subtype_val).isClosed,
    hG, ⟨⟨z, hz⟩, hzs, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hsW' hy
  · rw [← hGs]
    exact Subtype.image_preimage_coe K G

/-- Let `M` contain every connected set that avoids `p` and meets `M`, and let `insert p M` be
closed.  Then a closed connected set `L` that meets `M` meets `insert p M` in a connected
set.  The proof is a boundary-bumping argument. -/
theorem isPreconnected_inter_insert [CompactSpace X] [T2Space X] {M L : Set X} {p : X}
    (hMcl : IsClosed (insert p M))
    (hM : ∀ Z : Set X, IsPreconnected Z → p ∉ Z → (Z ∩ M).Nonempty → Z ⊆ M)
    (hLcl : IsClosed L) (hL : IsPreconnected L) (hLM : (L ∩ M).Nonempty) :
    IsPreconnected (L ∩ insert p M) := by
  by_cases hpL : p ∈ L
  · have key : ∀ a b : Set X, IsClosed a → IsClosed b → L ∩ insert p M ⊆ a ∪ b →
        Disjoint a b → p ∈ a → L ∩ insert p M ⊆ a := by
      intro a b ha hb hab hdis hpa z hz
      rcases hab hz with hza | hzb
      · exact hza
      exfalso
      have hzp : z ≠ p := by
        intro hzp
        rw [hzp] at hzb
        exact Set.disjoint_left.mp hdis hpa hzb
      have hzM : z ∈ M := (mem_insert_iff.mp hz.2).resolve_left hzp
      obtain ⟨W, hW, hbW, hWa⟩ := normal_exists_closure_subset hb ha.isOpen_compl
        (fun t htb hta => Set.disjoint_left.mp hdis hta htb)
      have hKc : IsCompact (L ∩ closure W) := (hLcl.inter isClosed_closure).isCompact
      have hzK : z ∈ L ∩ closure W := ⟨hz.1, subset_closure (hbW hzb)⟩
      have hcompM : connectedComponentIn (L ∩ closure W) z ⊆ M := by
        refine hM _ isPreconnected_connectedComponentIn ?_
          ⟨z, mem_connectedComponentIn hzK, hzM⟩
        intro h
        exact hWa (connectedComponentIn_subset (L ∩ closure W) z h).2 hpa
      have hcompW : connectedComponentIn (L ∩ closure W) z ⊆ W := by
        intro y hy
        have hyK : y ∈ L ∩ closure W := connectedComponentIn_subset (L ∩ closure W) z hy
        rcases hab ⟨hyK.1, mem_insert_of_mem p (hcompM hy)⟩ with hya | hyb
        · exact absurd hya (hWa hyK.2)
        · exact hbW hyb
      obtain ⟨O, G, hO, hG, hzO, hOW, hOG⟩ :=
        exists_relClopen_of_component_subset hKc hW hzK hcompW
      have hOmem : ∀ t, t ∈ O → t ∈ (L ∩ closure W) ∩ G := by
        intro t ht
        rw [← hOG]
        exact ht
      have hcov : L ⊆ (W ∩ G) ∪ Oᶜ := by
        intro x hxL
        by_cases hxO : x ∈ O
        · exact Or.inl ⟨hOW hxO, (hOmem x hxO).2⟩
        · exact Or.inr hxO
      have hpO : p ∉ O := fun h => hWa (subset_closure (hOW h)) hpa
      obtain ⟨w, hwL, hwWG, hwO⟩ := hL (W ∩ G) Oᶜ (hW.inter hG) hO.isOpen_compl hcov
        ⟨z, hz.1, hOW hzO, (hOmem z hzO).2⟩ ⟨p, hpL, hpO⟩
      have hwO' : w ∈ O := by
        rw [hOG]
        exact ⟨⟨hwL, subset_closure hwWG.1⟩, hwWG.2⟩
      exact hwO hwO'
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed (hLcl.inter hMcl)]
    intro a b ha hb hab hdis
    rcases hab ⟨hpL, mem_insert p M⟩ with hpa | hpb
    · exact Or.inl (key a b ha hb hab hdis hpa)
    · exact Or.inr (key b a hb ha (fun z hz => Or.symm (hab hz)) hdis.symm hpb)
  · have hsub : L ⊆ M := hM L hL hpL hLM
    rw [inter_eq_left.mpr (hsub.trans (subset_insert p M))]
    exact hL

/-- A closed neighborhood of `c` that meets every closed connected set through `c` in a
connected set.  The whole space is such a set, so the neighborhood itself is connected when
the space is. -/
structure TraceNhd (c : X) (N : Set X) : Prop where
  /-- `N` is a neighborhood of `c`. -/
  mem_nhds : N ∈ 𝓝 c
  /-- `N` is closed. -/
  isClosed : IsClosed N
  /-- `N` meets every closed connected set through `c` in a connected set. -/
  trace : ∀ L : Set X, IsClosed L → IsPreconnected L → c ∈ L → IsPreconnected (L ∩ N)

/-- The whole space is a trace neighborhood. -/
theorem traceNhd_univ (c : X) : TraceNhd c (univ : Set X) := by
  refine ⟨univ_mem, isClosed_univ, ?_⟩
  intro L _ hL _
  rw [inter_univ]
  exact hL

/-- Trace neighborhoods are stable under intersection. -/
theorem traceNhd_inter {c : X} {N N' : Set X} (h : TraceNhd c N) (h' : TraceNhd c N') :
    TraceNhd c (N ∩ N') := by
  refine ⟨Filter.inter_mem h.mem_nhds h'.mem_nhds, h.isClosed.inter h'.isClosed, ?_⟩
  intro L hLcl hL hcL
  rw [← Set.inter_assoc]
  exact h'.trace (L ∩ N) (hLcl.inter h.isClosed) (h.trace L hLcl hL hcL)
    ⟨hcL, mem_of_mem_nhds h.mem_nhds⟩

/-- If every point of a compact set is missed by some trace neighborhood of `c`, then one
trace neighborhood of `c` misses the whole compact set. -/
theorem exists_traceNhd_disjoint_compact {c : X} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ N : Set X, TraceNhd c N ∧ x ∉ N) :
    ∃ N : Set X, TraceNhd c N ∧ ∀ x ∈ K, x ∉ N := by
  refine hK.induction_on (p := fun A => ∃ N : Set X, TraceNhd c N ∧ ∀ x ∈ A, x ∉ N)
    ?_ ?_ ?_ ?_
  · exact ⟨univ, traceNhd_univ c, fun x hx => absurd hx (notMem_empty x)⟩
  · rintro s t hst ⟨N, hN, hd⟩
    exact ⟨N, hN, fun x hx => hd x (hst hx)⟩
  · rintro s t ⟨N, hN, hd⟩ ⟨N', hN', hd'⟩
    refine ⟨N ∩ N', traceNhd_inter hN hN', ?_⟩
    rintro x (hx | hx) hxN
    · exact hd x hx hxN.1
    · exact hd' x hx hxN.2
  · intro x hx
    obtain ⟨N, hN, hxN⟩ := h x hx
    exact ⟨Nᶜ, mem_nhdsWithin_of_mem_nhds (hN.isClosed.isOpen_compl.mem_nhds hxN), N, hN,
      fun y hy => hy⟩

/-- In a compact connected space, let `U` be open and let every point outside `U` be missed by
a trace neighborhood of `c`.  Then `U` contains a closed connected neighborhood of `c`. -/
theorem exists_closed_connected_nhds_of_traceNhd [CompactSpace X] [PreconnectedSpace X]
    {c : X} {U : Set X} (hU : IsOpen U)
    (h : ∀ x, x ∉ U → ∃ N : Set X, TraceNhd c N ∧ x ∉ N) :
    ∃ N ∈ 𝓝 c, IsClosed N ∧ IsConnected N ∧ N ⊆ U := by
  obtain ⟨N, hN, hdisj⟩ :=
    exists_traceNhd_disjoint_compact hU.isClosed_compl.isCompact (fun x hx => h x hx)
  refine ⟨N, hN.mem_nhds, hN.isClosed, ⟨⟨c, mem_of_mem_nhds hN.mem_nhds⟩, ?_⟩, ?_⟩
  · have hpre := hN.trace univ isClosed_univ isPreconnected_univ (mem_univ c)
    rw [univ_inter] at hpre
    exact hpre
  · intro x hxN
    by_contra hxU
    exact hdisj x hxU hxN

/-! ### Separation by components -/

/-- The point `p` differs from `c` and `x`, and the points `c` and `x` lie in different
components of the complement of `p`.  As a hypothesis this is weaker than a separation of the
complement into two open pieces: see `cutPointSeparates_of_open_pieces`. -/
def CutPointSeparates (p c x : X) : Prop :=
  p ≠ c ∧ p ≠ x ∧ x ∉ connectedComponentIn ({p}ᶜ : Set X) c

/-- The usual meaning of a separating point.  If the complement of `p` is covered by two
disjoint open sets, one containing `x` and the other containing `c`, then `p` separates `x`
from `c` in the sense of `CutPointSeparates`. -/
theorem cutPointSeparates_of_open_pieces {p c x : X} {A B : Set X} (hpc : p ≠ c) (hpx : p ≠ x)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : ({p}ᶜ : Set X) ⊆ A ∪ B)
    (hdisj : ∀ z, z ∈ A → z ∉ B) (hx : x ∈ A) (hc : c ∈ B) : CutPointSeparates p c x := by
  refine ⟨hpc, hpx, ?_⟩
  intro hxc
  have hcF : c ∈ ({p}ᶜ : Set X) := fun h => hpc (mem_singleton_iff.mp h).symm
  have hcomp : IsPreconnected (connectedComponentIn ({p}ᶜ : Set X) c) :=
    isPreconnected_connectedComponentIn
  obtain ⟨w, -, hwA, hwB⟩ := hcomp A B hA hB
    ((connectedComponentIn_subset ({p}ᶜ : Set X) c).trans hcover) ⟨x, hxc, hx⟩
    ⟨c, mem_connectedComponentIn hcF, hc⟩
  exact hdisj w hwA hwB

/-- If `q` separates `p` from `c`, then `p` together with the component of `c` in the
complement of `p` is a trace neighborhood of `c`. -/
theorem traceNhd_insert_connectedComponentIn [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] {c p q : X} (h : CutPointSeparates q c p) :
    TraceNhd c (insert p (connectedComponentIn ({p}ᶜ : Set X) c)) := by
  obtain ⟨hqc, hqp, hsep⟩ := h
  have hnhds : connectedComponentIn ({p}ᶜ : Set X) c ∈ 𝓝 c :=
    connectedComponentIn_mem_nhds_of_separated hqc hqp hsep
  refine ⟨mem_of_superset hnhds (subset_insert p _),
    isClosed_insert_connectedComponentIn p c, ?_⟩
  intro L hLcl hL hcL
  refine isPreconnected_inter_insert (isClosed_insert_connectedComponentIn p c) ?_ hLcl hL
    ⟨c, hcL, mem_of_mem_nhds hnhds⟩
  rintro Z hZ hpZ ⟨y, hyZ, hyM⟩
  rw [connectedComponentIn_eq hyM]
  refine hZ.subset_connectedComponentIn hyZ ?_
  intro w hw hwp
  rw [mem_singleton_iff.mp hwp] at hw
  exact hpZ hw

/-- Let `X` be a compact connected Hausdorff space and let every point other than `c` be
separated from `c` by a third point.  Then every neighborhood of `c` contains a closed
connected neighborhood of `c`. -/
theorem exists_closed_connected_nhds_subset [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    {c : X} (h : ∀ x, x ≠ c → ∃ p, CutPointSeparates p c x) {U : Set X} (hU : U ∈ 𝓝 c) :
    ∃ N ∈ 𝓝 c, IsClosed N ∧ IsConnected N ∧ N ⊆ U := by
  obtain ⟨O, hOU, hO, hcO⟩ := mem_nhds_iff.mp hU
  have hloc : ∀ x, x ∉ O → ∃ N : Set X, TraceNhd c N ∧ x ∉ N := by
    intro x hx
    have hxc : x ≠ c := by
      intro hxc
      rw [hxc] at hx
      exact hx hcO
    obtain ⟨p, hpc, hpx, hxp⟩ := h x hxc
    obtain ⟨q, hq⟩ := h p hpc
    refine ⟨_, traceNhd_insert_connectedComponentIn hq, ?_⟩
    rintro (hxp' | hx')
    · exact hpx hxp'.symm
    · exact hxp hx'
  obtain ⟨N, hN, hcl, hconn, hsub⟩ := exists_closed_connected_nhds_of_traceNhd hO hloc
  exact ⟨N, hN, hcl, hconn, hsub.trans hOU⟩

/-- **The step from nests to connected neighborhoods.**  Let `X` be a compact connected
Hausdorff space, and let `C n` be nested compact sets that contain `c` and have intersection
`{c}`.  Suppose that every point `x` outside some `C n` is separated from `c` by a point `p`
different from `c` and `x`.  Then the closed connected neighborhoods of `c` form a
neighborhood basis at `c`.  The first three hypotheses on the nest are not used. -/
theorem hasBasis_closed_connected_nhds_of_nest [CompactSpace X] [T2Space X] [ConnectedSpace X]
    {c : X} (C : ℕ → Set X) (_hcompact : ∀ n, IsCompact (C n)) (_hnested : Antitone C)
    (_hmem : ∀ n, c ∈ C n) (hinter : (⋂ n, C n) = {c})
    (hsep : ∀ n, ∀ x, x ∉ C n → ∃ p, CutPointSeparates p c x) :
    (𝓝 c).HasBasis (fun N : Set X => N ∈ 𝓝 c ∧ IsClosed N ∧ IsConnected N) id := by
  have h : ∀ x, x ≠ c → ∃ p, CutPointSeparates p c x := by
    intro x hx
    have hx' : x ∉ ⋂ n, C n := by
      rw [hinter]
      exact fun hxc => hx (mem_singleton_iff.mp hxc)
    have hex : ∃ n, x ∉ C n := by
      by_contra hall
      refine hx' (mem_iInter.mpr fun n => ?_)
      by_contra hn
      exact hall ⟨n, hn⟩
    obtain ⟨n, hn⟩ := hex
    exact hsep n x hn
  refine Filter.hasBasis_self.mpr fun U hU => ?_
  obtain ⟨N, hN, hcl, hconn, hsub⟩ := exists_closed_connected_nhds_subset h hU
  exact ⟨N, hN, ⟨hcl, hconn⟩, hsub⟩

/-- A check against a classical theorem: a compact connected Hausdorff space in which any two
points are separated by a third point is locally connected. -/
theorem locallyConnectedSpace_of_cutPoints [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    (h : ∀ c x : X, x ≠ c → ∃ p, CutPointSeparates p c x) : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun c U hU => ?_
  obtain ⟨N, hN, -, hconn, hsub⟩ := exists_closed_connected_nhds_subset (h c) hU
  exact ⟨N, hN, hconn.isPreconnected, hsub⟩

/-! ### Separation by open sets with a one-point frontier -/

private theorem eq_of_mem_closure_of_frontier {D : Set X} {p z : X} (hD : IsOpen D)
    (hfr : frontier D ⊆ {p}) (hz : z ∈ closure D) (hzD : z ∉ D) : z = p := by
  have hzf : z ∈ frontier D := by
    rw [hD.frontier_eq]
    exact ⟨hz, hzD⟩
  exact mem_singleton_iff.mp (hfr hzf)

/-- Removing an open set whose frontier is at most one point does not disconnect a connected
set. -/
theorem isPreconnected_inter_compl_of_frontier {L D : Set X} {p : X} (hL : IsPreconnected L)
    (hD : IsOpen D) (hfr : frontier D ⊆ {p}) : IsPreconnected (L ∩ Dᶜ) := by
  have key : ∀ a b : Set X, IsOpen a → IsOpen b → L ∩ Dᶜ ⊆ a ∪ b →
      (∀ z, z ∈ L ∩ Dᶜ → z ∈ a → z ∉ b) → (p ∈ L ∩ Dᶜ → p ∈ a) →
      (L ∩ Dᶜ ∩ a).Nonempty → ∀ y, y ∈ L ∩ Dᶜ → y ∉ b := by
    intro a b ha hb hab hno hpa hxa y hy hyb
    obtain ⟨x, hx, hxa⟩ := hxa
    have hycl : y ∉ closure D := by
      intro hycl
      have hyp : y = p := eq_of_mem_closure_of_frontier hD hfr hycl hy.2
      rw [hyp] at hy hyb
      exact hno p hy (hpa hy) hyb
    have hcov : L ⊆ (a ∪ D) ∪ (b ∩ (closure D)ᶜ) := by
      intro z hz
      by_cases hzD : z ∈ D
      · exact Or.inl (Or.inr hzD)
      · have hzL : z ∈ L ∩ Dᶜ := ⟨hz, hzD⟩
        rcases hab hzL with hza | hzb
        · exact Or.inl (Or.inl hza)
        · by_cases hzcl : z ∈ closure D
          · have hzp : z = p := eq_of_mem_closure_of_frontier hD hfr hzcl hzD
            rw [hzp] at hzL ⊢
            exact Or.inl (Or.inl (hpa hzL))
          · exact Or.inr ⟨hzb, hzcl⟩
    obtain ⟨w, hwL, hw, hwb, hwcl⟩ := hL (a ∪ D) (b ∩ (closure D)ᶜ) (ha.union hD)
      (hb.inter isClosed_closure.isOpen_compl) hcov ⟨x, hx.1, Or.inl hxa⟩
      ⟨y, hy.1, hyb, hycl⟩
    have hwD : w ∉ D := fun h => hwcl (subset_closure h)
    rcases hw with hwa | hwD'
    · exact hno w ⟨hwL, hwD⟩ hwa hwb
    · exact hwD hwD'
  intro a b ha hb hab hxa hyb
  by_contra hempty
  have hno : ∀ z, z ∈ L ∩ Dᶜ → z ∈ a → z ∉ b :=
    fun z hz hza hzb => hempty ⟨z, hz, hza, hzb⟩
  have hfirst : (p ∈ L ∩ Dᶜ → p ∈ a) → False := by
    intro hpa
    obtain ⟨y, hy, hyb⟩ := hyb
    exact key a b ha hb hab hno hpa hxa y hy hyb
  by_cases hpL : p ∈ L ∩ Dᶜ
  · rcases hab hpL with hpa | hpb
    · exact hfirst fun _ => hpa
    · obtain ⟨x, hx, hxa⟩ := hxa
      exact key b a hb ha (fun z hz => Or.symm (hab hz))
        (fun z hz hzb hza => hno z hz hza hzb) (fun _ => hpb) hyb x hx hxa
  · exact hfirst fun h => absurd h hpL

/-- The complement of an open set that misses `c` and has at most one frontier point, not
equal to `c`, is a trace neighborhood of `c`. -/
theorem traceNhd_compl_of_frontier {c p : X} {D : Set X} (hpc : p ≠ c) (hD : IsOpen D)
    (hfr : frontier D ⊆ {p}) (hc : c ∉ D) : TraceNhd c Dᶜ := by
  have hccl : c ∉ closure D := fun h =>
    hpc (eq_of_mem_closure_of_frontier hD hfr h hc).symm
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  refine ⟨mem_of_superset (hopen.mem_nhds hccl) ?_, hD.isClosed_compl, ?_⟩
  · intro z hz hzD
    exact hz (subset_closure hzD)
  · intro L _ hL _
    exact isPreconnected_inter_compl_of_frontier hL hD hfr

/-- **Local form.**  Let `X` be a compact connected space and let `U` be open.  Suppose that
every point `x` outside `U` lies in an open set `D` that misses `c` and whose frontier is at
most one point `p`, different from `c`.  Then `U` contains a closed connected neighborhood of
`c`. -/
theorem exists_closed_connected_nhds_subset_of_frontier [CompactSpace X] [PreconnectedSpace X]
    {c : X} {U : Set X} (hU : IsOpen U)
    (h : ∀ x, x ∉ U → ∃ (p : X) (D : Set X),
      p ≠ c ∧ IsOpen D ∧ frontier D ⊆ {p} ∧ x ∈ D ∧ c ∉ D) :
    ∃ N ∈ 𝓝 c, IsClosed N ∧ IsConnected N ∧ N ⊆ U := by
  refine exists_closed_connected_nhds_of_traceNhd hU fun x hx => ?_
  obtain ⟨p, D, hpc, hD, hfr, hxD, hcD⟩ := h x hx
  exact ⟨Dᶜ, traceNhd_compl_of_frontier hpc hD hfr hcD, fun hxN => hxN hxD⟩

/-- Separation by an open set with a one-point frontier implies separation by components. -/
theorem cutPointSeparates_of_frontier [PreconnectedSpace X] {p c x : X} {D : Set X}
    (hpc : p ≠ c) (hD : IsOpen D) (hfr : frontier D ⊆ {p}) (hx : x ∈ D) (hc : c ∉ D) :
    CutPointSeparates p c x := by
  have hccl : c ∉ closure D := fun h =>
    hpc (eq_of_mem_closure_of_frontier hD hfr h hc).symm
  have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  have huniv : IsPreconnected (univ : Set X) := isPreconnected_univ
  have hpD : p ∉ D := by
    intro hpD
    have hcov : (univ : Set X) ⊆ D ∪ (closure D)ᶜ := by
      intro z _
      by_cases hzD : z ∈ D
      · exact Or.inl hzD
      · refine Or.inr ?_
        intro hzcl
        have hzp : z = p := eq_of_mem_closure_of_frontier hD hfr hzcl hzD
        rw [hzp] at hzD
        exact hzD hpD
    obtain ⟨w, -, hwD, hwc⟩ := huniv D (closure D)ᶜ hD hopen hcov ⟨x, mem_univ x, hx⟩
      ⟨c, mem_univ c, hccl⟩
    exact hwc (subset_closure hwD)
  have hpx : p ≠ x := by
    intro hpx
    rw [hpx] at hpD
    exact hpD hx
  have hcover : ({p}ᶜ : Set X) ⊆ D ∪ (closure D)ᶜ := by
    intro z hz
    by_cases hzD : z ∈ D
    · exact Or.inl hzD
    · refine Or.inr ?_
      intro hzcl
      exact hz (mem_singleton_iff.mpr (eq_of_mem_closure_of_frontier hD hfr hzcl hzD))
  exact cutPointSeparates_of_open_pieces hpc hpx hD hopen hcover
    (fun z hz hzc => hzc (subset_closure hz)) hx hccl

/-! ### Diameters -/

/-- The sets of a decreasing neighborhood basis in a metric space have diameters tending to
zero. -/
theorem tendsto_diam_of_hasAntitoneBasis {Y : Type*} [PseudoMetricSpace Y] {c : Y}
    {V : ℕ → Set Y} (h : (𝓝 c).HasAntitoneBasis V) :
    Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, -, hN⟩ := h.toHasBasis.mem_iff.1
    (Metric.ball_mem_nhds c (by positivity : (0 : ℝ) < ε / 4))
  refine ⟨N, fun n hn => ?_⟩
  have hle : V n ⊆ V N := h.antitone hn
  have hsub : V n ⊆ Metric.ball c (ε / 4) := fun x hx => hN (hle hx)
  have hdiam : Metric.diam (V n) ≤ 2 * (ε / 4) :=
    (Metric.diam_mono hsub Metric.isBounded_ball).trans (Metric.diam_ball (by positivity))
  change dist (Metric.diam (V n)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

/-- In a metric space, a basis of closed connected neighborhoods contains a decreasing
sequence that is still a basis, and its diameters tend to zero. -/
theorem exists_shrinking_basis_of_hasBasis {Y : Type*} [PseudoMetricSpace Y] {c : Y}
    (h : (𝓝 c).HasBasis (fun N : Set Y => N ∈ 𝓝 c ∧ IsClosed N ∧ IsConnected N) id) :
    ∃ V : ℕ → Set Y, (∀ n, V n ∈ 𝓝 c ∧ IsClosed (V n) ∧ IsConnected (V n)) ∧
      (𝓝 c).HasAntitoneBasis V ∧ Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  obtain ⟨V, hV, hbasis⟩ := h.exists_antitone_subbasis
  have hbasis' : (𝓝 c).HasAntitoneBasis V := hbasis
  exact ⟨V, hV, hbasis', tendsto_diam_of_hasAntitoneBasis hbasis'⟩

/-! ### The Mandelbrot set

Every theorem below takes the connectedness of the Mandelbrot set as a hypothesis.  It is a
theorem of Douady and Hubbard that this archive has not formalized. -/

/-- A cut of the Mandelbrot set at one point, drawn in the plane.  An open set `W` contains
`x` and misses `c`, and its frontier meets the Mandelbrot set in at most one point `p`,
different from `c`.  The intended example of `W` is one side of the curve formed by `p` and
two parameter rays that land at `p`. -/
def PlaneCut (c x : ℂ) : Prop :=
  ∃ (p : ℂ) (W : Set ℂ), p ≠ c ∧ IsOpen W ∧
    frontier W ∩ QuadraticTwinMLC.mandelbrot ⊆ {p} ∧ x ∈ W ∧ c ∉ W

/-- A plane cut restricts to an open subset of the Mandelbrot set with at most one frontier
point. -/
theorem exists_frontier_cut_of_planeCut {c x : QuadraticTwinMLC.mandelbrot}
    (h : PlaneCut (c : ℂ) (x : ℂ)) :
    ∃ (p : QuadraticTwinMLC.mandelbrot) (D : Set QuadraticTwinMLC.mandelbrot),
      p ≠ c ∧ IsOpen D ∧ frontier D ⊆ {p} ∧ x ∈ D ∧ c ∉ D := by
  obtain ⟨p, W, hpc, hW, hfr, hxW, hcW⟩ := h
  have hD : IsOpen ((Subtype.val : QuadraticTwinMLC.mandelbrot → ℂ) ⁻¹' W) :=
    hW.preimage continuous_subtype_val
  have hfD : ∀ y ∈ frontier ((Subtype.val : QuadraticTwinMLC.mandelbrot → ℂ) ⁻¹' W),
      (y : ℂ) = p := by
    intro y hy
    have hyW : y ∈ (Subtype.val : QuadraticTwinMLC.mandelbrot → ℂ) ⁻¹' frontier W :=
      continuous_subtype_val.frontier_preimage_subset W hy
    have hyI : (y : ℂ) ∈ frontier W ∩ QuadraticTwinMLC.mandelbrot := ⟨hyW, y.2⟩
    exact mem_singleton_iff.mp (hfr hyI)
  by_cases hpM : p ∈ QuadraticTwinMLC.mandelbrot
  · refine ⟨⟨p, hpM⟩, (Subtype.val : QuadraticTwinMLC.mandelbrot → ℂ) ⁻¹' W, ?_, hD, ?_,
      hxW, hcW⟩
    · intro hp
      exact hpc (congrArg Subtype.val hp)
    · intro y hy
      exact mem_singleton_iff.mpr (Subtype.ext (hfD y hy))
  · refine ⟨x, (Subtype.val : QuadraticTwinMLC.mandelbrot → ℂ) ⁻¹' W, ?_, hD, ?_, hxW, hcW⟩
    · intro hxc
      rw [hxc] at hxW
      exact hcW hxW
    · intro y hy
      have hyM : (y : ℂ) ∈ QuadraticTwinMLC.mandelbrot := y.2
      rw [hfD y hy] at hyM
      exact absurd hyM hpM

/-- Let `U` be an open set of the plane, and let every parameter outside `U` be cut off from
`c`.  Then `U` contains a closed connected relative neighborhood of `c` in the Mandelbrot
set.  This needs no trivial intersection: `U` can be any open set around one small copy, once
the parameters outside that copy are cut off from `c`. -/
theorem mandelbrot_connected_nhds_subset_of_planeCuts
    (hconn : IsConnected QuadraticTwinMLC.mandelbrot) (c : QuadraticTwinMLC.mandelbrot)
    {U : Set ℂ} (hU : IsOpen U)
    (hcut : ∀ x ∈ QuadraticTwinMLC.mandelbrot, x ∉ U → PlaneCut (c : ℂ) x) :
    ∃ N : Set QuadraticTwinMLC.mandelbrot,
      N ∈ 𝓝 c ∧ IsClosed N ∧ IsConnected N ∧ ∀ x ∈ N, (x : ℂ) ∈ U := by
  haveI : ConnectedSpace QuadraticTwinMLC.mandelbrot :=
    isConnected_iff_connectedSpace.mp hconn
  have hUM : IsOpen ((Subtype.val : QuadraticTwinMLC.mandelbrot → ℂ) ⁻¹' U) :=
    hU.preimage continuous_subtype_val
  have hloc : ∀ x, x ∉ (Subtype.val : QuadraticTwinMLC.mandelbrot → ℂ) ⁻¹' U →
      ∃ (p : QuadraticTwinMLC.mandelbrot) (D : Set QuadraticTwinMLC.mandelbrot),
        p ≠ c ∧ IsOpen D ∧ frontier D ⊆ {p} ∧ x ∈ D ∧ c ∉ D := by
    intro x hx
    exact exists_frontier_cut_of_planeCut (hcut (x : ℂ) x.2 hx)
  obtain ⟨N, hN, hcl, hNconn, hsub⟩ :=
    exists_closed_connected_nhds_subset_of_frontier hUM hloc
  exact ⟨N, hN, hcl, hNconn, fun x hx => hsub hx⟩

/-- **Trivial fiber.**  If every other parameter can be cut off from `c`, then `c` has a
decreasing sequence of closed connected relative neighborhoods that is a neighborhood basis
and whose diameters tend to zero. -/
theorem mandelbrot_shrinking_basis_of_trivial_fiber
    (hconn : IsConnected QuadraticTwinMLC.mandelbrot) (c : QuadraticTwinMLC.mandelbrot)
    (hcut : ∀ x ∈ QuadraticTwinMLC.mandelbrot, x ≠ (c : ℂ) → PlaneCut (c : ℂ) x) :
    ∃ V : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, V n ∈ 𝓝 c ∧ IsClosed (V n) ∧ IsConnected (V n)) ∧
      (𝓝 c).HasAntitoneBasis V ∧ Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  haveI : ConnectedSpace QuadraticTwinMLC.mandelbrot :=
    isConnected_iff_connectedSpace.mp hconn
  have hbasis : (𝓝 c).HasBasis (fun N : Set QuadraticTwinMLC.mandelbrot =>
      N ∈ 𝓝 c ∧ IsClosed N ∧ IsConnected N) id := by
    refine Filter.hasBasis_self.mpr fun U hU => ?_
    obtain ⟨O, hOU, hO, hcO⟩ := mem_nhds_iff.mp hU
    have hloc : ∀ x, x ∉ O →
        ∃ (p : QuadraticTwinMLC.mandelbrot) (D : Set QuadraticTwinMLC.mandelbrot),
          p ≠ c ∧ IsOpen D ∧ frontier D ⊆ {p} ∧ x ∈ D ∧ c ∉ D := by
      intro x hx
      have hxc : (x : ℂ) ≠ (c : ℂ) := by
        intro hxc
        rw [Subtype.ext hxc] at hx
        exact hx hcO
      exact exists_frontier_cut_of_planeCut (hcut (x : ℂ) x.2 hxc)
    obtain ⟨N, hN, hcl, hNconn, hsub⟩ :=
      exists_closed_connected_nhds_subset_of_frontier hO hloc
    exact ⟨N, hN, ⟨hcl, hNconn⟩, hsub.trans hOU⟩
  exact exists_shrinking_basis_of_hasBasis hbasis

/-- **What small copies would have to supply.**  Let `C n` be sets in the plane, meant to be
the small Mandelbrot copies that contain `c`.  Suppose that every parameter outside some
`C n` can be cut off from `c` at one point, and that `c` is the only parameter in all the
`C n`.  Then `c` has the shrinking connected neighborhood basis that `H4_RIGIDITY` asks for.
None of the three hypotheses is proved here, and the last one is not known for every
infinitely renormalizable parameter. -/
theorem mandelbrot_shrinking_basis_of_nest
    (hconn : IsConnected QuadraticTwinMLC.mandelbrot) (c : QuadraticTwinMLC.mandelbrot)
    (C : ℕ → Set ℂ)
    (hcut : ∀ n, ∀ x ∈ QuadraticTwinMLC.mandelbrot, x ∉ C n → PlaneCut (c : ℂ) x)
    (hinter : ∀ x ∈ QuadraticTwinMLC.mandelbrot, (∀ n, x ∈ C n) → x = (c : ℂ)) :
    ∃ V : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, V n ∈ 𝓝 c ∧ IsClosed (V n) ∧ IsConnected (V n)) ∧
      (𝓝 c).HasAntitoneBasis V ∧ Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  refine mandelbrot_shrinking_basis_of_trivial_fiber hconn c fun x hx hxc => ?_
  have hex : ∃ n, x ∉ C n := by
    by_contra hall
    refine hxc (hinter x hx fun n => ?_)
    by_contra hn
    exact hall ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hex
  exact hcut n x hx hn

/-- The nest in terms of diameters.  Let `C n` be subsets of the Mandelbrot set that contain
`c` and whose diameters tend to zero.  Suppose that every parameter outside some `C n` can be
cut off from `c`.  Then `c` has the shrinking connected neighborhood basis. -/
theorem mandelbrot_shrinking_basis_of_small_diameters
    (hconn : IsConnected QuadraticTwinMLC.mandelbrot) (c : QuadraticTwinMLC.mandelbrot)
    (C : ℕ → Set ℂ) (hsub : ∀ n, C n ⊆ QuadraticTwinMLC.mandelbrot)
    (hmem : ∀ n, (c : ℂ) ∈ C n)
    (hcut : ∀ n, ∀ x ∈ QuadraticTwinMLC.mandelbrot, x ∉ C n → PlaneCut (c : ℂ) x)
    (hdiam : Tendsto (fun n => Metric.diam (C n)) atTop (𝓝 0)) :
    ∃ V : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, V n ∈ 𝓝 c ∧ IsClosed (V n) ∧ IsConnected (V n)) ∧
      (𝓝 c).HasAntitoneBasis V ∧ Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  refine mandelbrot_shrinking_basis_of_nest hconn c C hcut fun x _ hx => ?_
  have hle : ∀ n, dist x (c : ℂ) ≤ Metric.diam (C n) := fun n =>
    Metric.dist_le_diam_of_mem
      (QuadraticTwinMLC.mandelbrot_isCompact.isBounded.subset (hsub n)) (hx n) (hmem n)
  exact dist_le_zero.mp (ge_of_tendsto' hdiam hle)

/-- The same conclusion from the weaker separation by components, for sets `C n` inside the
Mandelbrot set. -/
theorem mandelbrot_shrinking_basis_of_component_nest
    (hconn : IsConnected QuadraticTwinMLC.mandelbrot) (c : QuadraticTwinMLC.mandelbrot)
    (C : ℕ → Set QuadraticTwinMLC.mandelbrot) (hcompact : ∀ n, IsCompact (C n))
    (hnested : Antitone C) (hmem : ∀ n, c ∈ C n) (hinter : (⋂ n, C n) = {c})
    (hsep : ∀ n, ∀ x, x ∉ C n → ∃ p, CutPointSeparates p c x) :
    ∃ V : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, V n ∈ 𝓝 c ∧ IsClosed (V n) ∧ IsConnected (V n)) ∧
      (𝓝 c).HasAntitoneBasis V ∧ Tendsto (fun n => Metric.diam (V n)) atTop (𝓝 0) := by
  haveI : ConnectedSpace QuadraticTwinMLC.mandelbrot :=
    isConnected_iff_connectedSpace.mp hconn
  have hbasis := hasBasis_closed_connected_nhds_of_nest C hcompact hnested hmem hinter hsep
  exact exists_shrinking_basis_of_hasBasis hbasis

end CutPointNest
