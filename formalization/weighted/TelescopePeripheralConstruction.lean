import TelescopeCyclicJordan
import Mathlib.Topology.Homotopy.Lifting

/-!
# Peripheral sections and global based maps

Instead of testing a proposed pair of lifted paths for phase compatibility,
construct a section of the actual peripheral cover from its defining
subgroup. Its fundamental-group map is surjective. A physical map
carrying the source collar into the target collar therefore has a
unique global lift extending the prescribed physical map on the sections.
-/

namespace LoopsPeripheralConstruction

open Set Function
open QuadraticEscape LoopsSaturatedTelescope LoopsCyclicMargins

noncomputable section

private theorem map_comp_at {A E X : Type*}
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    (s : C(A,E)) (p : C(E,X)) (a : A) (γ : FundamentalGroup A a) :
    FundamentalGroup.map p (s a) (FundamentalGroup.map s a γ) =
      FundamentalGroup.map (p.comp s) a γ := by
  change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map
    (FundamentalGroup.toPath γ) s) p =
      Path.Homotopic.Quotient.map (FundamentalGroup.toPath γ) (p.comp s)
  exact Path.Homotopic.Quotient.map_comp.symm

private theorem mapOfEq_comp_at {A E X : Type*}
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    (s : C(A,E)) (p : C(E,X)) (i : C(A,X)) (a : A)
    (he : p (s a) = i a) (hcomp : p.comp s = i)
    (γ : FundamentalGroup A a) :
    FundamentalGroup.mapOfEq p he (FundamentalGroup.map s a γ) =
      FundamentalGroup.map i a γ := by
  subst i
  rw [FundamentalGroup.mapOfEq_apply]
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map
    (FundamentalGroup.toPath γ) s) p).cast _ _ =
      Path.Homotopic.Quotient.map (FundamentalGroup.toPath γ) (p.comp s)
  rw [← Path.Homotopic.Quotient.map_comp]
  exact Path.Homotopic.Quotient.cast_rfl_rfl
    (Path.Homotopic.Quotient.map (FundamentalGroup.toPath γ) (p.comp s))

private theorem cover_group_injective {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (cov : IsCoveringMap p) (e : E) (b : X) (he : p e = b) :
    Injective (FundamentalGroup.mapOfEq (⟨p,cov.continuous⟩ : C(E,X)) he) := by
  subst b
  intro u v huv
  apply cov.injective_path_homotopic_map e e
  simp only [FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl] at huv
  change Path.Homotopic.Quotient.map (FundamentalGroup.toPath u)
      (⟨p,cov.continuous⟩ : C(E,X)) =
    Path.Homotopic.Quotient.map (FundamentalGroup.toPath v)
      (⟨p,cov.continuous⟩ : C(E,X)) at huv
  exact huv

/-- The collar section is constructed from the actual peripheral
subgroup equality. In addition to its existence, every loop class
in the whole covering space is represented by a loop in this section. -/
theorem peripheral_section_generates {A E X : Type*}
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (p : E → X) (cov : IsCoveringMap p) (i : C(A,X))
    (a : A) (e : E) (he : p e = i a)
    (hrange : (FundamentalGroup.mapOfEq
      (⟨p,cov.continuous⟩ : C(E,X)) he).range = (FundamentalGroup.map i a).range) :
    ∃ s : C(A,E), s a = e ∧ p ∘ s = i ∧
      Surjective (FundamentalGroup.map s a) := by
  obtain ⟨s,⟨hsa,hps⟩,_⟩ :=
    cov.existsUnique_continuousMap_lifts_of_range_le he hrange.ge
  refine ⟨s,hsa,hps,?_⟩
  subst e
  let pc : C(E,X) := ⟨p,cov.continuous⟩
  have hcomp : pc.comp s = i := by
    ext x
    exact congrFun hps x
  intro γ
  have hmem : FundamentalGroup.mapOfEq pc he γ ∈
      (FundamentalGroup.map i a).range := by
    rw [← hrange]
    exact ⟨γ,rfl⟩
  obtain ⟨β,hβ⟩ := hmem
  refine ⟨β,?_⟩
  apply cover_group_injective p cov (s a) (i a) he
  exact (mapOfEq_comp_at s pc i a he hcomp β).trans hβ

/-- A globally defined based lift is produced by the subgroup
criterion, not by assuming that prescribed individual phases agree.
The lift agrees with the physical section on the entire collar. -/
theorem global_lift_extends_peripheral_section {A E X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] [PreconnectedSpace A]
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (s : C(A,E)) (a : A) (hs : Surjective (FundamentalGroup.map s a))
    (g : C(E,X)) (p : Y → X) (cov : IsCoveringMap p)
    (l : C(A,Y)) (hl : ∀ x, p (l x) = g (s x)) :
    ∃ L : C(E,Y), p ∘ L = g ∧ L ∘ s = l ∧ L (s a) = l a := by
  let pc : C(Y,X) := ⟨p,cov.continuous⟩
  have he : p (l a) = g (s a) := hl a
  have hcomp : pc.comp l = g.comp s := by
    ext x
    exact hl x
  have hle : (FundamentalGroup.map g (s a)).range ≤
      (FundamentalGroup.mapOfEq pc he).range := by
    rintro _ ⟨γ,rfl⟩
    obtain ⟨β,rfl⟩ := hs γ
    refine ⟨FundamentalGroup.map l a β,?_⟩
    exact (mapOfEq_comp_at l pc (g.comp s) a he hcomp β).trans
      (map_comp_at s g a β).symm
  obtain ⟨L,⟨hbase,hproj⟩,_⟩ :=
    cov.existsUnique_continuousMap_lifts_of_range_le he hle
  refine ⟨L,hproj,?_,hbase⟩
  apply cov.eq_of_comp_eq (L.continuous.comp s.continuous) l.continuous
  · funext x
    exact (congrFun hproj (s x)).trans (hl x).symm
  · exact hbase

/-- Transport on the whole collar is an actual equality of maps; it
retains every marked endpoint in the section without a finite list
of independent phase tests. -/
theorem peripheral_path_transport {A E X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] (s : C(A,E)) (l : C(A,Y)) (L : C(E,Y))
    (h : L ∘ s = l) {a b : A} (γ : Path a b) :
    (fun t => L (s (γ t))) = fun t => l (γ t) := by
  funext t
  exact congrFun h (γ t)

def actualMarkedBase (H M : Set ℂ) (b : ℂ) : Set ℂ :=
  connectedComponentIn (H ∪ M)ᶜ b

def actualSourceBase (c : ℂ) (X : Set ℂ) (a : ℂ) : Set ℂ :=
  connectedComponentIn (orbit c 1 ⁻¹' X) a

/-- Global complement domains, not just bounded cores, are used here.
The physical forward-closure condition yields inclusion of the
entire selected preimage component into the corresponding target
complement component. No equality of all obstacle preimages is required. -/
theorem actual_peripheral_bases (c : ℂ) (A B C H K M N : Set ℂ) (a b d : ℂ)
    (hAB : A ⊆ B) (hb : b ∈ B \ H) (ha : a ∈ A \ H) (hd : d ∈ C \ K)
    (hconnA : IsPreconnected (A \ H)) (hconnB : IsPreconnected (B \ H))
    (hconnC : IsPreconnected (C \ K))
    (hBM : Disjoint B M) (hCN : Disjoint C N)
    (hret : MapsTo (orbit c 1) (A \ H) (C \ K))
    (hclosed : MapsTo (orbit c 1) (H ∪ M) (K ∪ N)) :
    let X := actualMarkedBase H M b
    let Y := actualMarkedBase K N d
    let X' := actualSourceBase c Y a
    B \ H ⊆ X ∧ C \ K ⊆ Y ∧ A \ H ⊆ X' ∧ X' ⊆ X ∧
      MapsTo (orbit c 1) X' Y := by
  let X := actualMarkedBase H M b
  let Y := actualMarkedBase K N d
  let X' := actualSourceBase c Y a
  have hBX : B \ H ⊆ X := by
    apply hconnB.subset_connectedComponentIn hb
    intro z hz
    rw [mem_compl_iff,mem_union]
    exact fun he => he.elim hz.2 (fun hm => Set.disjoint_left.mp hBM hz.1 hm)
  have hCY : C \ K ⊆ Y := by
    apply hconnC.subset_connectedComponentIn hd
    intro z hz
    rw [mem_compl_iff,mem_union]
    exact fun he => he.elim hz.2 (fun hm => Set.disjoint_left.mp hCN hz.1 hm)
  have hAX' : A \ H ⊆ X' :=
    hconnA.subset_connectedComponentIn ha (fun z hz => hCY (hret hz))
  have haX : a ∈ X := hBX ⟨hAB ha.1,ha.2⟩
  have hsub : X' ⊆ (H ∪ M)ᶜ := by
    intro z hz
    intro hm
    have hy : orbit c 1 z ∈ Y := connectedComponentIn_subset (orbit c 1 ⁻¹' Y) a hz
    have hy' : orbit c 1 z ∈ (K ∪ N)ᶜ := connectedComponentIn_subset (K ∪ N)ᶜ d hy
    exact hy' (hclosed hm)
  have hjoin : X' ∪ X ⊆ (H ∪ M)ᶜ :=
    union_subset hsub (connectedComponentIn_subset _ _)
  have hpre : IsPreconnected (X' ∪ X) :=
    IsPreconnected.union a (hAX' ha) haX isPreconnected_connectedComponentIn
      isPreconnected_connectedComponentIn
  have hba : b ∈ X' ∪ X := Or.inr (hBX hb)
  have hX'X : X' ⊆ X := subset_union_left.trans
    (hpre.subset_connectedComponentIn hba hjoin)
  exact ⟨hBX,hCY,hAX',hX'X,fun z hz => connectedComponentIn_subset (orbit c 1 ⁻¹' Y) a hz⟩

end
end LoopsPeripheralConstruction
