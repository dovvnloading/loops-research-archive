import QuadraticEscapeFullness
import QuadraticComponentFiberDegree

/-!
# Finite obstacle synchronization for the actual primitive localization

The target obstacle packet is a compact subset of the actual bounded-orbit
quadratic filled set. The source packet is its full physical return preimage.
Any finite-component forward-invariant packet that retains at least two
components and the critical orbit has an excess pulled component disjoint
from the entire old packet. This is independent of the choice of added
compact obstacles and of the positive return time.
-/

namespace TelescopeObstacleSynchronization

open Set Function
open LoopsStationaryFiberDynamics LoopsStationaryLightModel
open LoopsQuadraticEscapeFullness LoopsQuadraticCylinderCensus
open LoopsQuadraticCriticalFiberCensus LoopsQuadraticComponentFiberDegree

noncomputable section

/-- A positive actual polynomial iterate, with no symbolic component map. -/
def returnMap (c : ℂ) (n : ℕ) : ℂ → ℂ :=
  (fun z : ℂ => z^2+c)^[n+1]

theorem return_even (c : ℂ) (n : ℕ) (z : ℂ) :
    returnMap c n (-z) = returnMap c n z := by
  simp only [returnMap, Function.iterate_succ_apply, neg_sq]

private theorem return_continuous (c : ℂ) (n : ℕ) :
    Continuous (returnMap c n) :=
  ((continuous_id.pow 2).add continuous_const).iterate _

private theorem return_surjective (c : ℂ) (n : ℕ) :
    Surjective (returnMap c n) :=
  (quadratic_surjective c).iterate _

private theorem comp_mk_eq_of_mem {S : Set ℂ} {x y : S}
    (h : (x : ℂ) ∈ connectedComponentIn S (y : ℂ)) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [connectedComponentIn_eq_image y.property] at h
  obtain ⟨z,hz,hzx⟩ := h
  have he : z = x := Subtype.ext hzx
  subst z
  exact ConnectedComponents.coe_eq_coe'.2 hz

private theorem mem_comp_of_mk_eq {S : Set ℂ} {x y : S}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    (x : ℂ) ∈ connectedComponentIn S (y : ℂ) := by
  rw [connectedComponentIn_eq_image y.property]
  exact ⟨x,ConnectedComponents.coe_eq_coe'.1 h,rfl⟩

/-- A reflected pair over a noncritical target component necessarily
occupies two distinct actual pullback components. No local connectivity
or univalence of the positive return on the packet is required. -/
theorem opposite_components_distinct (c : ℂ) (n : ℕ) (B : Set ℂ)
    (hB : IsCompact B) (hBK : B ⊆ quadraticFilled c)
    (he : interior (quadraticFilled c) = ∅)
    (x : ℂ) (hx : returnMap c n x ∈ B)
    (hsep : returnMap c n 0 ∉ connectedComponentIn B (returnMap c n x)) :
    -x ∉ connectedComponentIn (returnMap c n ⁻¹' B) x := by
  intro hn
  let F := returnMap c n
  let S := F ⁻¹' B
  let C := connectedComponentIn S x
  have hxS : x ∈ S := hx
  have hxC : x ∈ C := mem_connectedComponentIn hxS
  have hS : IsCompact S := (quadratic_iterate_proper c (n+1)).isCompact_preimage hB
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hC : IsCompact C := by
    change IsCompact (connectedComponentIn S x)
    rw [connectedComponentIn_eq_image hxS]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hCK : C ⊆ quadraticFilled c := by
    intro z hz
    apply (quadratic_filled_iterate_mem_iff c z (n+1)).mp
    exact hBK (connectedComponentIn_subset S x hz)
  have hCconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hxS
  have hfull := (quadratic_filled_compact_subcarrier_full c C hC hCK he).2
  have hsym : ∀ z ∈ C, -z ∈ C :=
    even_component_reflection_of_pair F B (return_even c n) x x hxC hn
  have h0C : (0 : ℂ) ∈ C :=
    symmetric_full_continuum_contains_zero C hC hCconn hfull hsym
  have hsub : F '' C ⊆ B := by
    rintro _ ⟨z,hz,rfl⟩
    exact connectedComponentIn_subset S x hz
  have hpre : IsPreconnected (F '' C) :=
    hCconn.isPreconnected.image F (return_continuous c n).continuousOn
  have himg : F '' C ⊆ connectedComponentIn B (F x) :=
    hpre.subset_connectedComponentIn ⟨x,hxC,rfl⟩ hsub
  exact hsep (himg ⟨0,h0C,rfl⟩)

/-- Full-return obstacle synchronization always leaves an actual excess
connected component, entirely disjoint from the enlarged old packet.
The argument does not assume the packet is a union of a prescribed finite
number of original pullback levels. Arbitrary finite-component additions
are allowed, provided distinct marks have not been merged. -/
theorem finite_packet_has_excess (c : ℂ) (n : ℕ) (B : Set ℂ)
    [Finite (ConnectedComponents B)] [Nontrivial (ConnectedComponents B)]
    (hB : IsCompact B) (hBK : B ⊆ quadraticFilled c)
    (he : interior (quadraticFilled c) = ∅)
    (h0 : (0 : ℂ) ∈ B) (hforward : MapsTo (returnMap c n) B B) :
    ∃ x : ℂ, returnMap c n x ∈ B ∧
      Disjoint (connectedComponentIn (returnMap c n ⁻¹' B) x) B := by
  classical
  let F := returnMap c n
  let S := F ⁻¹' B
  let i : B → S := fun z => ⟨(z : ℂ),hforward z.property⟩
  let g : S → B := fun z => ⟨F (z : ℂ),z.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hg : Continuous g := ((return_continuous c n).comp continuous_subtype_val).subtype_mk _
  let I : ConnectedComponents B → ConnectedComponents S := hi.connectedComponentsMap
  let G : ConnectedComponents S → ConnectedComponents B := hg.connectedComponentsMap
  have hG : Surjective G := by
    intro a
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨x,hx⟩ := return_surjective c n (y : ℂ)
    have hxS : x ∈ S := by
      change returnMap c n x ∈ B
      rw [hx]
      exact y.property
    refine ⟨ConnectedComponents.mk (⟨x,hxS⟩ : S),?_⟩
    change ConnectedComponents.mk (g ⟨x,hxS⟩) = ConnectedComponents.mk y
    congr 1
    exact Subtype.ext hx
  by_contra hno
  have hI : Surjective I := by
    intro a
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    have hit : ∃ b : B, (b : ℂ) ∈ connectedComponentIn S (x : ℂ) := by
      by_contra hmiss
      apply hno
      refine ⟨(x : ℂ),x.property,Set.disjoint_left.mpr ?_⟩
      intro z hzC hzB
      exact hmiss ⟨⟨z,hzB⟩,hzC⟩
    obtain ⟨b,hb⟩ := hit
    refine ⟨ConnectedComponents.mk b,?_⟩
    change ConnectedComponents.mk (i b) = ConnectedComponents.mk x
    exact comp_mk_eq_of_mem hb
  have hGI : Injective (G ∘ I) :=
    Finite.injective_iff_surjective.mpr (hG.comp hI)
  have hGi : Injective G := by
    intro a b hab
    obtain ⟨a',ha'⟩ := hI a
    obtain ⟨b',hb'⟩ := hI b
    have hab' : a' = b' := hGI (by simpa only [Function.comp_apply,ha',hb'] using hab)
    exact ha'.symm.trans (congrArg I hab' |>.trans hb')
  let z0 : B := ⟨F 0,hforward h0⟩
  obtain ⟨u,hu⟩ := exists_ne (ConnectedComponents.mk z0)
  obtain ⟨y,hy⟩ := ConnectedComponents.surjective_coe u
  have hysep : ConnectedComponents.mk y ≠ ConnectedComponents.mk z0 :=
    fun hh => hu (hy.symm.trans hh)
  obtain ⟨x,hx⟩ := return_surjective c n (y : ℂ)
  have hxS : x ∈ S := by
    change returnMap c n x ∈ B
    rw [hx]
    exact y.property
  have hnxS : -x ∈ S := by
    change returnMap c n (-x) ∈ B
    rw [return_even c n]
    exact hxS
  have hsep : F 0 ∉ connectedComponentIn B (F x) := by
    intro hz
    change returnMap c n 0 ∈ connectedComponentIn B (returnMap c n x) at hz
    rw [hx] at hz
    have heq : ConnectedComponents.mk z0 = ConnectedComponents.mk y :=
      comp_mk_eq_of_mem hz
    exact hysep heq.symm
  have hpair : G (ConnectedComponents.mk (⟨-x,hnxS⟩ : S)) =
      G (ConnectedComponents.mk (⟨x,hxS⟩ : S)) := by
    change ConnectedComponents.mk (g ⟨-x,hnxS⟩) =
      ConnectedComponents.mk (g ⟨x,hxS⟩)
    congr 1
    exact Subtype.ext (return_even c n x)
  have hsame := hGi hpair
  have hn : -x ∈ connectedComponentIn S x :=
    mem_comp_of_mk_eq hsame
  exact opposite_components_distinct c n B hB hBK he x hxS hsep hn

/-- Even an arbitrarily chosen finite enlarged packet cannot have a
synchronized full source and target removal set for this closed return. -/
theorem no_finite_synchronized_packet (c : ℂ) (n : ℕ) (B : Set ℂ)
    [Finite (ConnectedComponents B)] [Nontrivial (ConnectedComponents B)]
    (hB : IsCompact B) (hBK : B ⊆ quadraticFilled c)
    (he : interior (quadraticFilled c) = ∅)
    (h0 : (0 : ℂ) ∈ B) (hforward : MapsTo (returnMap c n) B B) :
    ¬ returnMap c n ⁻¹' B ⊆ B := by
  intro hback
  obtain ⟨x,hx,hd⟩ := finite_packet_has_excess c n B hB hBK he h0 hforward
  exact Set.disjoint_left.mp hd (mem_connectedComponentIn hx) (hback hx)

/-- At a single stage, if every full pulled component meets the old
source packet, the actual component count cannot increase in the
forward direction. When the target has at least two components it must
strictly decrease. Source and target packets may be different. -/
theorem covered_packet_card_drop (c : ℂ) (n : ℕ) (A B : Set ℂ)
    [Finite (ConnectedComponents A)] [Finite (ConnectedComponents B)]
    (hB : IsCompact B) (hBK : B ⊆ quadraticFilled c)
    (he : interior (quadraticFilled c) = ∅)
    (hforward : MapsTo (returnMap c n) A B)
    (hcover : ∀ x : ℂ, returnMap c n x ∈ B →
      ∃ a ∈ A, a ∈ connectedComponentIn (returnMap c n ⁻¹' B) x) :
    Nat.card (ConnectedComponents B) ≤ Nat.card (ConnectedComponents A) ∧
    (1 < Nat.card (ConnectedComponents B) →
      Nat.card (ConnectedComponents B) < Nat.card (ConnectedComponents A)) := by
  classical
  let F := returnMap c n
  let S := F ⁻¹' B
  let i : A → S := fun z => ⟨(z : ℂ),hforward z.property⟩
  let g : S → B := fun z => ⟨F (z : ℂ),z.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hg : Continuous g := ((return_continuous c n).comp continuous_subtype_val).subtype_mk _
  let I : ConnectedComponents A → ConnectedComponents S := hi.connectedComponentsMap
  let G : ConnectedComponents S → ConnectedComponents B := hg.connectedComponentsMap
  have hG : Surjective G := by
    intro u
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe u
    obtain ⟨x,hx⟩ := return_surjective c n (y : ℂ)
    have hxS : x ∈ S := by
      change returnMap c n x ∈ B
      rw [hx]
      exact y.property
    refine ⟨ConnectedComponents.mk (⟨x,hxS⟩ : S),?_⟩
    change ConnectedComponents.mk (g ⟨x,hxS⟩) = ConnectedComponents.mk y
    congr 1
    exact Subtype.ext hx
  have hI : Surjective I := by
    intro u
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe u
    obtain ⟨a,ha,hm⟩ := hcover (x : ℂ) x.property
    refine ⟨ConnectedComponents.mk (⟨a,ha⟩ : A),?_⟩
    change ConnectedComponents.mk (i ⟨a,ha⟩) = ConnectedComponents.mk x
    exact comp_mk_eq_of_mem hm
  have hcomp : Surjective (G ∘ I) := hG.comp hI
  refine ⟨Nat.card_le_card_of_surjective _ hcomp,?_⟩
  intro hnum
  letI : Fintype (ConnectedComponents B) := Fintype.ofFinite _
  letI : Nontrivial (ConnectedComponents B) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      simpa only [Nat.card_eq_fintype_card] using hnum)
  by_contra hnot
  have hle : Nat.card (ConnectedComponents A) ≤ Nat.card (ConnectedComponents B) :=
    Nat.le_of_not_gt hnot
  have hinj : Injective (G ∘ I) := (hcomp.bijective_of_nat_card_le hle).1
  have hGi : Injective G := by
    intro a b hab
    obtain ⟨a',ha'⟩ := hI a
    obtain ⟨b',hb'⟩ := hI b
    have hab' : a' = b' := hinj (by simpa only [Function.comp_apply,ha',hb'] using hab)
    exact ha'.symm.trans ((congrArg I hab').trans hb')
  have htarget : ∃ y : B, F 0 ∉ connectedComponentIn B (y : ℂ) := by
    by_cases h0 : F 0 ∈ B
    · let z0 : B := ⟨F 0,h0⟩
      obtain ⟨u,hu⟩ := exists_ne (ConnectedComponents.mk z0)
      obtain ⟨y,hy⟩ := ConnectedComponents.surjective_coe u
      refine ⟨y,?_⟩
      intro hz
      have hz' : ConnectedComponents.mk z0 = ConnectedComponents.mk y :=
        comp_mk_eq_of_mem hz
      exact hu (hy.symm.trans hz'.symm)
    · let u : ConnectedComponents B := Classical.choice (inferInstance : Nonempty (ConnectedComponents B))
      obtain ⟨y,_⟩ := ConnectedComponents.surjective_coe u
      exact ⟨y, fun hz => h0 (connectedComponentIn_subset B (y : ℂ) hz)⟩
  obtain ⟨y,hysep⟩ := htarget
  obtain ⟨x,hx⟩ := return_surjective c n (y : ℂ)
  have hxS : x ∈ S := by
    change returnMap c n x ∈ B
    rw [hx]
    exact y.property
  have hnxS : -x ∈ S := by
    change returnMap c n (-x) ∈ B
    rw [return_even c n]
    exact hxS
  have hsep : returnMap c n 0 ∉ connectedComponentIn B (returnMap c n x) := by
    rw [hx]
    exact hysep
  have hpair : G (ConnectedComponents.mk (⟨-x,hnxS⟩ : S)) =
      G (ConnectedComponents.mk (⟨x,hxS⟩ : S)) := by
    change ConnectedComponents.mk (g ⟨-x,hnxS⟩) =
      ConnectedComponents.mk (g ⟨x,hxS⟩)
    congr 1
    exact Subtype.ext (return_even c n x)
  have hn : -x ∈ connectedComponentIn S x := mem_comp_of_mk_eq (hGi hpair)
  exact opposite_components_distinct c n B hB hBK he x hxS hsep hn

/-- No cyclic finite stage-dependent full-obstacle repair can avoid an
entire new component. Every arrow is a positive actual physical iterate
with its own clock. Only the initial packet needs two distinct components;
the proof does not assume that zero is retained at every stage. -/
theorem cyclic_packet_has_excess (c : ℂ) (N : ℕ) (hN : 0 < N)
    (P : ℕ → Set ℂ) (clock : ℕ → ℕ)
    (hfin : ∀ j, Finite (ConnectedComponents (P j)))
    (hcpt : ∀ j, IsCompact (P j))
    (hsub : ∀ j, P j ⊆ quadraticFilled c)
    (he : interior (quadraticFilled c) = ∅)
    (hclose : P N = P 0)
    (hnum : 1 < Nat.card (ConnectedComponents (P 0)))
    (hforward : ∀ j < N, MapsTo (returnMap c (clock j)) (P j) (P (j+1))) :
    ∃ j < N, ∃ x : ℂ, returnMap c (clock j) x ∈ P (j+1) ∧
      Disjoint (connectedComponentIn (returnMap c (clock j) ⁻¹' P (j+1)) x) (P j) := by
  classical
  by_contra hno
  have hdrop (j : ℕ) (hj : j < N) :
      Nat.card (ConnectedComponents (P (j+1))) ≤ Nat.card (ConnectedComponents (P j)) ∧
      (1 < Nat.card (ConnectedComponents (P (j+1))) →
        Nat.card (ConnectedComponents (P (j+1))) < Nat.card (ConnectedComponents (P j))) := by
    letI : Finite (ConnectedComponents (P j)) := hfin j
    letI : Finite (ConnectedComponents (P (j+1))) := hfin (j+1)
    apply covered_packet_card_drop c (clock j) (P j) (P (j+1)) (hcpt _) (hsub _) he
      (hforward j hj)
    intro x hx
    by_contra hmiss
    apply hno
    refine ⟨j,hj,x,hx,Set.disjoint_left.mpr ?_⟩
    intro z hzC hzP
    exact hmiss ⟨z,hzP,hzC⟩
  have hbound : ∀ j ≤ N,
      Nat.card (ConnectedComponents (P j)) ≤ Nat.card (ConnectedComponents (P 0)) := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      exact (hdrop j (by omega)).1.trans (ih (by omega))
  let k := N-1
  have hk : k < N := by dsimp [k]; omega
  have hkn : k+1 = N := by dsimp [k]; omega
  have hlast : 1 < Nat.card (ConnectedComponents (P (k+1))) := by
    rw [hkn,hclose]
    exact hnum
  have hstrict := (hdrop k hk).2 hlast
  rw [hkn,hclose] at hstrict
  exact (not_lt_of_ge (hbound k (Nat.le_of_lt hk))) hstrict

end

end TelescopeObstacleSynchronization
