import StationaryGeometricFibers
import LeastSaturatedCarrier
import Mathlib.Data.Set.Card

/-!
# Finite-factor obstruction on the actual rooted decoration package

The inverse branches have the physical quadratic iterate as their left
inverse on the closed source puzzle. The objects below are their actual
images and nested intersections in the complex plane.
-/
namespace NativeRootedFiniteFactor

open Set Function QuadraticEscape

noncomputable section

/-- The geometric inputs from the closed direct-decoration compactification
theorem. Branch values outside the puzzle are irrelevant. -/
structure Native (c : ℂ) (q : ℕ) where
  puzzle : Set ℂ
  root : Set ℂ
  branch : Bool → ℂ → ℂ
  compact_puzzle : IsCompact puzzle
  connected_puzzle : IsPreconnected puzzle
  root_nonempty : root.Nonempty
  root_inside : root ⊆ puzzle
  branch_inside : ∀ b, MapsTo (branch b) puzzle puzzle
  branch_continuous : ∀ b, ContinuousOn (branch b) puzzle
  branch_inverse : ∀ b z, z ∈ puzzle → orbit c q (branch b z) = z
  root_gap : ∀ b, Disjoint root (branch b '' puzzle)

variable {c : ℂ} {q : ℕ}

def liftWord (D : Native c q) : List Bool → ℂ → ℂ
  | [], z => z
  | b :: w, z => D.branch b (liftWord D w z)

def cylinder (D : Native c q) (w : List Bool) : Set ℂ :=
  liftWord D w '' D.puzzle

def atom (D : Native c q) (w : List Bool) : Set ℂ :=
  liftWord D w '' D.root

def finiteAtoms (D : Native c q) : Set ℂ :=
  ⋃ w : List Bool, atom D w

/-- All finite atoms with the given physical prefix, including the atom
at the prefix itself. -/
def descendants (D : Native c q) (w : List Bool) : Set ℂ :=
  liftWord D w '' finiteAtoms D

def addressPrefix (a : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => addressPrefix a n ++ [a n]

def endFiber (D : Native c q) (a : ℕ → Bool) : Set ℂ :=
  ⋂ n : ℕ, cylinder D (addressPrefix a n)

def package (D : Native c q) : Set ℂ :=
  finiteAtoms D ∪ ⋃ a : ℕ → Bool, endFiber D a

/-- Equality of observed states must be respected by each actual
non-root return. The root transition is not imposed. -/
def Descends {Y : Type*} (D : Native c q) (π : ℂ → Y) : Prop :=
  ∀ x ∈ finiteAtoms D \ D.root, ∀ y ∈ finiteAtoms D \ D.root,
    π x = π y → π (orbit c q x) = π (orbit c q y)

theorem liftWord_maps (D : Native c q) (w : List Bool) :
    MapsTo (liftWord D w) D.puzzle D.puzzle := by
  intro z hz
  induction w with
  | nil => exact hz
  | cons b w ih => exact D.branch_inside b ih

theorem liftWord_continuousOn (D : Native c q) (w : List Bool) :
    ContinuousOn (liftWord D w) D.puzzle := by
  induction w with
  | nil =>
    change ContinuousOn (fun z : ℂ => z) D.puzzle
    exact continuous_id.continuousOn
  | cons b w ih =>
    change ContinuousOn (D.branch b ∘ liftWord D w) D.puzzle
    exact (D.branch_continuous b).comp ih (liftWord_maps D w)

theorem liftWord_append (D : Native c q) (u v : List Bool) (z : ℂ) :
    liftWord D (u++v) z = liftWord D u (liftWord D v z) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append,liftWord,ih]

theorem cylinder_append_subset (D : Native c q) (u v : List Bool) :
    cylinder D (u++v) ⊆ cylinder D u := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨liftWord D v z,liftWord_maps D v hz,
    (liftWord_append D u v z).symm⟩

theorem cylinder_compact (D : Native c q) (w : List Bool) :
    IsCompact (cylinder D w) :=
  D.compact_puzzle.image_of_continuousOn (liftWord_continuousOn D w)

theorem cylinder_preconnected (D : Native c q) (w : List Bool) :
    IsPreconnected (cylinder D w) :=
  D.connected_puzzle.image _ (liftWord_continuousOn D w)

theorem prefix_cylinder_antitone (D : Native c q) (a : ℕ → Bool) :
    Antitone (fun n => cylinder D (addressPrefix a n)) := by
  apply antitone_nat_of_succ_le
  intro n
  exact cylinder_append_subset D (addressPrefix a n) [a n]

theorem endFiber_preconnected (D : Native c q) (a : ℕ → Bool) :
    IsPreconnected (endFiber D a) := by
  let Q := fun n => cylinder D (addressPrefix a n)
  have hanti := prefix_cylinder_antitone D a
  apply LoopsLeastCarrier.directed_carrier_preconnected (Q 0)
    (cylinder_compact D (addressPrefix a 0)) Q
    (fun n => cylinder_compact D (addressPrefix a n))
    (fun n => cylinder_preconnected D (addressPrefix a n))
    (fun n => hanti (Nat.zero_le n))
  intro m n
  exact ⟨max m n,hanti (le_max_left m n),hanti (le_max_right m n)⟩

theorem atom_nonempty (D : Native c q) (w : List Bool) :
    (atom D w).Nonempty := D.root_nonempty.image _

theorem root_mem_finiteAtoms (D : Native c q) : D.root ⊆ finiteAtoms D := by
  intro x hx
  exact mem_iUnion.mpr ⟨[],x,hx,rfl⟩

theorem finiteAtoms_inside (D : Native c q) : finiteAtoms D ⊆ D.puzzle := by
  intro x hx
  obtain ⟨w,z,hz,rfl⟩ := mem_iUnion.mp hx
  exact liftWord_maps D w (D.root_inside hz)

theorem liftWord_mem_finiteAtoms (D : Native c q) (w : List Bool)
    {z : ℂ} (hz : z ∈ finiteAtoms D) : liftWord D w z ∈ finiteAtoms D := by
  obtain ⟨v,x,hx,rfl⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨w++v,x,hx,?_⟩
  exact liftWord_append D w v x

theorem descendants_inside (D : Native c q) (w : List Bool) :
    descendants D w ⊆ finiteAtoms D ∩ cylinder D w := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨liftWord_mem_finiteAtoms D w hz, z, finiteAtoms_inside D hz,rfl⟩

theorem nonroot_lift (D : Native c q) (b : Bool) (w : List Bool)
    {z : ℂ} (hz : z ∈ finiteAtoms D) :
    liftWord D (b::w) z ∈ finiteAtoms D \ D.root := by
  refine ⟨liftWord_mem_finiteAtoms D (b::w) hz,?_⟩
  intro hr
  apply Set.disjoint_left.mp (D.root_gap b) hr
  exact ⟨liftWord D w z,liftWord_maps D w (finiteAtoms_inside D hz),rfl⟩

/-- This is the exact pre-root physical shift on the word pullbacks. -/
theorem physical_shift (D : Native c q) (b : Bool) (w : List Bool)
    {z : ℂ} (hz : z ∈ D.puzzle) :
    orbit c q (liftWord D (b::w) z) = liftWord D w z :=
  D.branch_inverse b _ (liftWord_maps D w hz)

theorem physical_descendant_image (D : Native c q) (b : Bool) (w : List Bool) :
    orbit c q '' descendants D (b::w) = descendants D w := by
  apply Subset.antisymm
  · rintro _ ⟨x,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,(physical_shift D b w (finiteAtoms_inside D hz)).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨liftWord D (b::w) z,⟨z,hz,rfl⟩,
      physical_shift D b w (finiteAtoms_inside D hz)⟩

theorem word_equality_descends {Y : Type*} (D : Native c q) (π : ℂ → Y)
    (h : Descends D π) (w : List Bool) {x y : ℂ}
    (hx : x ∈ finiteAtoms D) (hy : y ∈ finiteAtoms D)
    (he : π (liftWord D w x) = π (liftWord D w y)) :
    π x = π y := by
  induction w with
  | nil => exact he
  | cons b w ih =>
    have he' := h _ (nonroot_lift D b w hx) _ (nonroot_lift D b w hy) he
    rw [physical_shift D b w (finiteAtoms_inside D hx),
      physical_shift D b w (finiteAtoms_inside D hy)] at he'
    exact ih he'

/-- Even allowing arbitrary clustering, a finite set of labels cannot
lose any label in a prefix if equality descends through that prefix.
No continuity is required for this finite-cardinality step. -/
theorem prefix_label_saturation_of_word {Y : Type*} (D : Native c q) (π : ℂ → Y)
    (hfin : (π '' finiteAtoms D).Finite) (w : List Bool)
    (hword : ∀ x ∈ finiteAtoms D, ∀ y ∈ finiteAtoms D,
      π (liftWord D w x) = π (liftWord D w y) → π x = π y) :
    π '' descendants D w = π '' finiteAtoms D := by
  classical
  let S := π '' finiteAtoms D
  let T := π '' descendants D w
  have hTS : T ⊆ S := by
    apply image_mono
    exact (descendants_inside D w).trans inter_subset_left
  let select : Y → Y := fun s => if hs : s ∈ S then
    π (liftWord D w (Classical.choose hs)) else s
  have hmaps : ∀ s ∈ S, select s ∈ T := by
    intro s hs
    have hx : Classical.choose hs ∈ finiteAtoms D := (Classical.choose_spec hs).1
    simp only [select,dif_pos hs]
    exact ⟨liftWord D w (Classical.choose hs),⟨_,hx,rfl⟩,rfl⟩
  have hi : InjOn select S := by
    intro s hs t ht he
    have hs' := Classical.choose_spec hs
    have ht' := Classical.choose_spec ht
    simp only [select,dif_pos hs,dif_pos ht] at he
    have hh := hword _ hs'.1 _ ht'.1 he
    exact hs'.2.symm.trans (hh.trans ht'.2)
  have hcard : S.ncard ≤ T.ncard :=
    ncard_le_ncard_of_injOn select hmaps hi (hfin.subset hTS)
  exact eq_of_subset_of_ncard_le hTS hcard hfin

/-- Every physical prefix contains every label of a finite exact
pre-root factor. The proof does not assume separate sibling labels,
injectivity on atoms, or recognition of the root. -/
theorem native_prefix_label_saturation {Y : Type*} (D : Native c q) (π : ℂ → Y)
    (hfin : (π '' finiteAtoms D).Finite) (h : Descends D π) (w : List Bool) :
    π '' descendants D w = π '' finiteAtoms D :=
  prefix_label_saturation_of_word D π hfin w
    (fun x hx y hy he => word_equality_descends D π h w hx hy he)

/-- If two suffix labels disagree but their physical lifts agree,
an actual one-step conflict occurs on a nonempty suffix of the given
word. All witnesses are genuine physical descendants, not abstract
edge states. -/
theorem first_physical_prefix_conflict {Y : Type*} (D : Native c q) (π : ℂ → Y)
    (w : List Bool) (x y : ℂ) (hx : x ∈ finiteAtoms D) (hy : y ∈ finiteAtoms D)
    (he : π (liftWord D w x) = π (liftWord D w y)) (hne : π x ≠ π y) :
    ∃ u v : List Bool, w = u++v ∧ v ≠ [] ∧
      ∃ a ∈ descendants D v, ∃ b ∈ descendants D v,
        π a = π b ∧ π (orbit c q a) ≠ π (orbit c q b) := by
  classical
  induction w with
  | nil => exact False.elim (hne he)
  | cons b w ih =>
    by_cases hnext : π (liftWord D w x) = π (liftWord D w y)
    · obtain ⟨u,v,hu,hv,a,ha,z,hz,haz,hbad⟩ := ih hnext
      exact ⟨b::u,v,by simp only [List.cons_append,hu],hv,a,ha,z,hz,haz,hbad⟩
    · refine ⟨[],b::w,rfl,by simp, liftWord D (b::w) x,⟨x,hx,rfl⟩,
        liftWord D (b::w) y,⟨y,hy,rfl⟩,he,?_⟩
      rw [physical_shift D b w (finiteAtoms_inside D hx),
        physical_shift D b w (finiteAtoms_inside D hy)]
      exact hnext

/-- Failure of any prefix to carry the entire finite label inventory
has a physical first-failure certificate strictly within that prefix. -/
theorem missing_prefix_label_forces_conflict {Y : Type*} (D : Native c q) (π : ℂ → Y)
    (hfin : (π '' finiteAtoms D).Finite) (w : List Bool)
    (hmiss : ∃ s ∈ π '' finiteAtoms D, s ∉ π '' descendants D w) :
    ∃ u v : List Bool, w = u++v ∧ v ≠ [] ∧
      ∃ a ∈ descendants D v, ∃ b ∈ descendants D v,
        π a = π b ∧ π (orbit c q a) ≠ π (orbit c q b) := by
  classical
  have hex : ∃ x ∈ finiteAtoms D, ∃ y ∈ finiteAtoms D,
      π (liftWord D w x) = π (liftWord D w y) ∧ π x ≠ π y := by
    by_contra hn
    have hword : ∀ x ∈ finiteAtoms D, ∀ y ∈ finiteAtoms D,
        π (liftWord D w x) = π (liftWord D w y) → π x = π y := by
      intro x hx y hy he
      by_contra hh
      exact hn ⟨x,hx,y,hy,he,hh⟩
    obtain ⟨s,hs,ht⟩ := hmiss
    exact ht ((prefix_label_saturation_of_word D π hfin w hword).symm ▸ hs)
  obtain ⟨x,hx,y,hy,he,hne⟩ := hex
  exact first_physical_prefix_conflict D π w x y hx hy he hne

/-- All finite labels must physically survive in each end fiber.
The compact carrier need only contain the finite atoms; no pointness
of ends or a priori modulus or shrinking estimate is assumed. -/
theorem native_every_end_contains_all_labels {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (D : Native c q) (π : ℂ → Y) (C : Set ℂ) (hC : IsCompact C)
    (hFC : finiteAtoms D ⊆ C) (hπ : ContinuousOn π C)
    (hfin : (π '' finiteAtoms D).Finite) (h : Descends D π)
    (a : ℕ → Bool) :
    π '' finiteAtoms D ⊆ π '' endFiber D a := by
  intro s hs
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let p : C → Y := fun x => π x.val
  have hp : Continuous p := by
    rw [continuousOn_iff_continuous_restrict] at hπ
    exact hπ
  let A : ℕ → Set C := fun n =>
    (Subtype.val : C → ℂ) ⁻¹' cylinder D (addressPrefix a n) ∩ p ⁻¹' {s}
  have hclosed (n : ℕ) : IsClosed (A n) :=
    ((cylinder_compact D (addressPrefix a n)).isClosed.preimage continuous_subtype_val).inter
      (isClosed_singleton.preimage hp)
  have hanti : Antitone A := by
    intro m n hmn z hz
    exact ⟨prefix_cylinder_antitone D a hmn hz.1,hz.2⟩
  have hdir : Directed (· ⊇ ·) A := by
    intro m n
    exact ⟨max m n,hanti (le_max_left m n),hanti (le_max_right m n)⟩
  have hne (n : ℕ) : (A n).Nonempty := by
    have hm : s ∈ π '' descendants D (addressPrefix a n) := by
      rw [native_prefix_label_saturation D π hfin h]
      exact hs
    obtain ⟨z,hz,hzs⟩ := hm
    have hz' := descendants_inside D (addressPrefix a n) hz
    exact ⟨⟨z,hFC hz'.1⟩,hz'.2,mem_singleton_iff.mpr hzs⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hdir hne (fun n => (hclosed n).isCompact) hclosed
  refine ⟨z.val,mem_iInter.mpr (fun n => (mem_iInter.mp hz n).1),?_⟩
  exact mem_singleton_iff.mp (mem_iInter.mp hz 0).2

/-- Clustering even one actual infinite end to one point forces every
finite atom label to coincide if the finite factor descends. -/
theorem native_single_end_clustering_forces_constant {Y : Type*}
    [TopologicalSpace Y] [T2Space Y]
    (D : Native c q) (π : ℂ → Y) (C : Set ℂ) (hC : IsCompact C)
    (hFC : finiteAtoms D ⊆ C) (hπ : ContinuousOn π C)
    (hfin : (π '' finiteAtoms D).Finite) (h : Descends D π)
    (a : ℕ → Bool) (ha : (π '' endFiber D a).Subsingleton) :
    (π '' finiteAtoms D).Subsingleton := by
  intro x hx y hy
  have hsub := native_every_end_contains_all_labels D π C hC hFC hπ hfin h a
  exact ha (hsub hx) (hsub hy)

/-- This stronger obstruction permits the infinite fibers to have
nontrivial size. If the finite-atom labels are nonconstant, no actual
end is allowed to be one collapsed atom under exact deterministic
partial dynamics. -/
theorem native_nonconstant_factor_splits_every_end {Y : Type*}
    [TopologicalSpace Y] [T2Space Y]
    (D : Native c q) (π : ℂ → Y) (C : Set ℂ) (hC : IsCompact C)
    (hFC : finiteAtoms D ⊆ C) (hπ : ContinuousOn π C)
    (hfin : (π '' finiteAtoms D).Finite) (h : Descends D π)
    (hne : ¬ (π '' finiteAtoms D).Subsingleton) :
    ∀ a : ℕ → Bool, ¬ (π '' endFiber D a).Subsingleton := by
  intro a ha
  exact hne (native_single_end_clustering_forces_constant D π C hC hFC hπ hfin h a ha)

/-- No nontrivial continuous finite image of the complete actual
rooted inventory descends the partial pre-root map, even if
all distinct addresses are allowed to cluster initially. -/
theorem native_finite_factor_constant {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (D : Native c q) (π : ℂ → Y) (C : Set ℂ) (hC : IsCompact C)
    (hUC : package D ⊆ C) (hπ : ContinuousOn π C)
    (hfin : (π '' package D).Finite) (h : Descends D π) :
    (π '' package D).Subsingleton := by
  have hF : finiteAtoms D ⊆ package D := subset_union_left
  have hfinF := hfin.subset (image_mono hF)
  have hE (a : ℕ → Bool) : endFiber D a ⊆ package D := by
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨a,hx⟩)
  have hsingle (a : ℕ → Bool) : (π '' endFiber D a).Subsingleton :=
    LoopsStationaryGeometricFibers.preconnected_finite_subsingleton
      ((endFiber_preconnected D a).image _ (hπ.mono ((hE a).trans hUC)))
      (hfin.subset (image_mono (hE a)))
  have hsurvive (a : ℕ → Bool) : π '' finiteAtoms D ⊆ π '' endFiber D a :=
    native_every_end_contains_all_labels D π C hC (hF.trans hUC) hπ hfinF h a
  obtain ⟨z,hz⟩ := D.root_nonempty
  have hzF : π z ∈ π '' finiteAtoms D := ⟨z,root_mem_finiteAtoms D hz,rfl⟩
  have hconst : ∀ y ∈ π '' package D, y = π z := by
    rintro y ⟨x,hx,rfl⟩
    rcases hx with hx | hx
    · exact (hsingle (fun _ => false))
        (hsurvive _ ⟨x,hx,rfl⟩) (hsurvive _ hzF)
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      exact (hsingle a) ⟨x,ha,rfl⟩ (hsurvive a hzF)
  intro x hx y hy
  exact (hconst x hx).trans (hconst y hy).symm

/-- In particular assigning the complete rooted inventory to any
finite set of marked tree vertices, while retaining any distinction,
forces an actual collision of next-return labels at nonroot points. -/
theorem native_finite_vertex_route_dead {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (D : Native c q) (π : ℂ → Y) (C : Set ℂ) (hC : IsCompact C)
    (hUC : package D ⊆ C) (hπ : ContinuousOn π C)
    (V : Set Y) (hV : V.Finite) (hmark : π '' package D ⊆ V)
    (hne : ¬ (π '' package D).Subsingleton) :
    ∃ x ∈ finiteAtoms D \ D.root, ∃ y ∈ finiteAtoms D \ D.root,
      π x = π y ∧ π (orbit c q x) ≠ π (orbit c q y) := by
  classical
  by_contra hn
  have h : Descends D π := by
    intro x hx y hy he
    by_contra hbad
    exact hn ⟨x,hx,y,hy,he,hbad⟩
  exact hne (native_finite_factor_constant D π C hC hUC hπ (hV.subset hmark) h)


/-- A finite-depth lower bound, requiring neither continuity nor any
infinite-address demand. Follow one physical branch from one root point.
If its root label is protected against every positive-depth occurrence,
then fewer than N+1 labels force a deterministic-return collision
among occurrences of depth at most N. -/
theorem native_root_guard_finite_depth_budget {Y : Type*}
    (D : Native c q) (π : ℂ → Y) (b : Bool) (z : ℂ) (hz : z ∈ D.root)
    (N : ℕ) (V : Set Y) (hV : V.Finite)
    (hlabels : ∀ i : ℕ, i ≤ N → π (liftWord D (List.replicate i b) z) ∈ V)
    (hguard : ∀ i : ℕ, 0 < i → i ≤ N →
      π (liftWord D (List.replicate i b) z) ≠ π z)
    (hbudget : V.ncard < N+1) :
    ∃ i j : ℕ, 0 < i ∧ i ≤ N ∧ 0 < j ∧ j ≤ N ∧
      π (liftWord D (List.replicate i b) z) =
        π (liftWord D (List.replicate j b) z) ∧
      π (orbit c q (liftWord D (List.replicate i b) z)) ≠
        π (orbit c q (liftWord D (List.replicate j b) z)) := by
  classical
  let L : ℕ → ℂ := fun i => liftWord D (List.replicate i b) z
  have hzero : L 0 = z := rfl
  have hnext (i : ℕ) : orbit c q (L (i+1)) = L i := by
    change orbit c q (liftWord D (List.replicate (i+1) b) z) =
      liftWord D (List.replicate i b) z
    rw [List.replicate_succ]
    exact physical_shift D b _ (D.root_inside hz)
  by_contra hn
  have hdesc : ∀ i j : ℕ, 0 < i → i ≤ N → 0 < j → j ≤ N →
      π (L i) = π (L j) → π (orbit c q (L i)) = π (orbit c q (L j)) := by
    intro i j hi hiN hj hjN he
    by_contra hbad
    exact hn ⟨i,j,hi,hiN,hj,hjN,he,hbad⟩
  have hdistinct : ∀ i j : ℕ, i ≤ N → j ≤ N → π (L i) = π (L j) → i = j := by
    intro i
    induction i with
    | zero =>
      intro j hi hj he
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        rw [hzero] at he
        exact (hguard (j+1) (Nat.zero_lt_succ j) hj) he.symm
    | succ i ih =>
      intro j hi hj he
      cases j with
      | zero =>
        exfalso
        rw [hzero] at he
        exact (hguard (i+1) (Nat.zero_lt_succ i) hi) he
      | succ j =>
        have he' := hdesc (i+1) (j+1) (Nat.zero_lt_succ i) hi
          (Nat.zero_lt_succ j) hj he
        rw [hnext i,hnext j] at he'
        exact congrArg Nat.succ (ih j (by omega) (by omega) he')
  let S : Set ℕ := ↑(Finset.range (N+1))
  have hmaps : ∀ i ∈ S, π (L i) ∈ V := by
    intro i hi
    have hlt : i < N+1 := Finset.mem_range.mp hi
    exact hlabels i (by omega)
  have hinj : InjOn (fun i => π (L i)) S := by
    intro i hi j hj he
    have hilt : i < N+1 := Finset.mem_range.mp hi
    have hjlt : j < N+1 := Finset.mem_range.mp hj
    exact hdistinct i j (by omega) (by omega) he
  have hcard : S.ncard ≤ V.ncard :=
    ncard_le_ncard_of_injOn (fun i => π (L i)) hmaps hinj hV
  have hs : S.ncard = N+1 := by
    simp [S]
  omega

end
end NativeRootedFiniteFactor
