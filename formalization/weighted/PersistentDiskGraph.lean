import PersistentParameterJoins

/-! Finite overlap graphs and two-clock persistent connectivity.
All connected sets used here are geometric sets, not abstract graph vertices. -/
namespace LoopsPersistentDiskGraph

open Set Metric Filter Topology
open LoopsPersistentParameterJoins

noncomputable section
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

def Reach {ι : Type*} (D : ι → Set X) (i j : ι) : Prop :=
  Relation.ReflTransGen (fun u v => (D u ∩ D v).Nonempty) i j

theorem reach_component {ι : Type*} (D : ι → Set X)
    (hp : ∀ i, IsPreconnected (D i)) {i j : ι} {x y : X}
    (hx : x ∈ D i) (hy : y ∈ D j) (h : Reach D i j) :
    y ∈ connectedComponentIn (⋃ k, D k) x := by
  have hsub (k : ι) : D k ⊆ ⋃ l, D l := subset_iUnion D k
  have hall : D j ⊆ connectedComponentIn (⋃ k, D k) x := by
    clear hy
    induction h with
    | refl => exact (hp i).subset_connectedComponentIn hx (hsub i)
    | @tail b c hab hbc ih =>
      obtain ⟨z, hzb, hzc⟩ := hbc
      have hz := ih hzb
      rw [connectedComponentIn_eq hz]
      exact (hp c).subset_connectedComponentIn hzc (hsub c)
  exact hall hy

/-- A connected subset of a finite compact cover cannot cross the separation
between a graph component and the rest of the graph. -/
theorem preconnected_forces_reach {ι : Type*} [Finite ι] [T2Space X]
    (D : ι → Set X) (hc : ∀ i, IsCompact (D i))
    {C : Set X} (hp : IsPreconnected C) (hsub : C ⊆ ⋃ k, D k)
    {i j : ι} {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (hxi : x ∈ D i) (hyj : y ∈ D j) : Reach D i j := by
  classical
  let R : Set X := ⋃ k : {k : ι // Reach D i k}, D k
  let N : Set X := ⋃ k : {k : ι // ¬ Reach D i k}, D k
  have hR : IsClosed R := (isCompact_iUnion (fun k : {k : ι // Reach D i k} =>
    hc k)).isClosed
  have hN : IsClosed N := (isCompact_iUnion (fun k : {k : ι // ¬ Reach D i k} =>
    hc k)).isClosed
  have hcov : C ⊆ R ∪ N := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsub hz)
    by_cases h : Reach D i k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
  have hdis : Disjoint R N := by
    apply Set.disjoint_left.mpr
    intro z hzR hzN
    obtain ⟨u, hu⟩ := mem_iUnion.mp hzR
    obtain ⟨v, hv⟩ := mem_iUnion.mp hzN
    exact v.property (Relation.ReflTransGen.tail u.property
      (show (D u ∩ D v).Nonempty from ⟨z, hu, hv⟩))
  by_contra hnot
  have hxR : x ∈ R := mem_iUnion.mpr ⟨⟨i, Relation.ReflTransGen.refl⟩, hxi⟩
  have hyN : y ∈ N := mem_iUnion.mpr ⟨⟨j, hnot⟩, hyj⟩
  obtain ⟨z, _, hzR, hzN⟩ := (isPreconnected_closed_iff.mp hp)
    R N hR hN hcov ⟨x,hx,hxR⟩ ⟨y,hy,hyN⟩
  exact (Set.disjoint_left.mp hdis) hzR hzN

theorem finite_cover_component_iff {ι : Type*} [Finite ι] [T2Space X]
    (D : ι → Set X) (hc : ∀ i, IsCompact (D i))
    (hp : ∀ i, IsPreconnected (D i))
    {i j : ι} {x y : X} (hx : x ∈ D i) (hy : y ∈ D j) :
    y ∈ connectedComponentIn (⋃ k, D k) x ↔ Reach D i j := by
  constructor
  · intro h
    exact preconnected_forces_reach D hc isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn
        (mem_iUnion.mpr ⟨i,hx⟩)) h hx hy
  · exact reach_component D hp hx hy

structure DiskSystem where
  centers : ℕ → Finset ℂ
  radius : ℕ → ℝ
  positive : ∀ n, 0 < radius n

def cell (G : DiskSystem) (n : ℕ) (q : ℂ) : Set ℂ := closedBall q (G.radius n)
def carrier (G : DiskSystem) (n : ℕ) : Set ℂ :=
  ⋃ q : {q : ℂ // q ∈ G.centers n}, cell G n q
def localCenters (G : DiskSystem) (n : ℕ) (a : ℂ) (r : ℝ) : Finset ℂ :=
  (G.centers n).filter (fun q => dist q a ≤ r)
def localCarrier (G : DiskSystem) (n : ℕ) (a : ℂ) (r : ℝ) : Set ℂ :=
  ⋃ q : {q : ℂ // q ∈ localCenters G n a r}, cell G n q
def localReach (G : DiskSystem) (n : ℕ) (a : ℂ) (r : ℝ) (u v : ℂ) : Prop :=
  ∃ hu : u ∈ localCenters G n a r, ∃ hv : v ∈ localCenters G n a r,
    Reach (fun q : {q : ℂ // q ∈ localCenters G n a r} => cell G n q)
      ⟨u,hu⟩ ⟨v,hv⟩

def GridTest (G : DiskSystem) (r δ : ℝ) (n m : ℕ) : Prop :=
  ∀ a ∈ G.centers m, ∀ b ∈ G.centers m, dist a b < δ →
    ∀ u ∈ G.centers n, ∀ v ∈ G.centers n,
      (cell G n u ∩ cell G m a).Nonempty →
      (cell G n v ∩ cell G m b).Nonempty →
      localReach G n a r u v

def GridPersistent (G : DiskSystem) : Prop :=
  ∀ r > 0, ∃ δ > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ n, GridTest G r δ n m

theorem mem_carrier_iff (G : DiskSystem) (n : ℕ) (z : ℂ) :
    z ∈ carrier G n ↔ ∃ q ∈ G.centers n, z ∈ cell G n q := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    exact ⟨q,q.property,hq⟩
  · rintro ⟨q,hq,hz⟩
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hz⟩

theorem center_mem_carrier (G : DiskSystem) (n : ℕ) {q : ℂ}
    (hq : q ∈ G.centers n) : q ∈ carrier G n :=
  (mem_carrier_iff G n q).mpr ⟨q,hq,mem_closedBall_self (G.positive n).le⟩

theorem localCarrier_subset (G : DiskSystem) (n : ℕ) (a : ℂ) (r : ℝ) :
    localCarrier G n a r ⊆ carrier G n ∩ closedBall a (r+G.radius n) := by
  intro z hz
  obtain ⟨q,hq⟩ := mem_iUnion.mp hz
  have hmem : (q : ℂ) ∈ G.centers n ∧ dist (q : ℂ) a ≤ r :=
    Finset.mem_filter.mp q.property
  refine ⟨(mem_carrier_iff G n z).mpr ⟨q,hmem.1,hq⟩, ?_⟩
  have h1 : dist z (q : ℂ) ≤ G.radius n := hq
  change dist z a ≤ r+G.radius n
  linarith [dist_triangle z (q : ℂ) a, hmem.2]

theorem localReach_join (G : DiskSystem) (n : ℕ) (a : ℂ) (r : ℝ)
    {u v x y : ℂ} (h : localReach G n a r u v)
    (hx : x ∈ cell G n u) (hy : y ∈ cell G n v) :
    y ∈ connectedComponentIn (localCarrier G n a r) x := by
  obtain ⟨hu,hv,hreach⟩ := h
  exact reach_component
    (fun q : {q : ℂ // q ∈ localCenters G n a r} => cell G n q)
    (fun q => (convex_closedBall (q : ℂ) (G.radius n)).isPreconnected)
    (i := ⟨u,hu⟩) (j := ⟨v,hv⟩) hx hy hreach

theorem uniformJoin_of_grid (G : DiskSystem) (A : ℕ → Set ℂ)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hupper : ∀ n, carrier G n ⊆ A n)
    (hlower : ∀ n, (⋂ k, A k) ⊆ carrier G n)
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, G.radius n < ε)
    (h : GridPersistent G) : UniformJoin (⋂ k, A k) := by
  intro r hr
  obtain ⟨d, hd, htest⟩ := h (r/2) (by linarith)
  obtain ⟨N₀,hN₀⟩ := hmesh (min (r/8) (d/8)) (lt_min (by linarith) (by linarith))
  refine ⟨d/2, by linarith, ?_⟩
  intro x hx y hy hxy
  unfold JoinWithin
  rw [← clipped_component_limit A ha hc (closedBall x r) isClosed_closedBall x
    ⟨hx,mem_closedBall_self hr.le⟩]
  apply mem_iInter.mpr
  intro N
  obtain ⟨n,hn,m,hm,hT⟩ := htest (max N N₀)
  have hnN := (le_max_left N N₀).trans hn
  have hnmesh := hN₀ n ((le_max_right N N₀).trans hn)
  have hmmesh := hN₀ m (((le_max_right N N₀).trans hn).trans hm)
  have hnr := hnmesh.trans_le (min_le_left _ _)
  have hmr := hmmesh.trans_le (min_le_left _ _)
  have hmd := hmmesh.trans_le (min_le_right _ _)
  obtain ⟨a,haM,hxa⟩ := (mem_carrier_iff G m x).mp (hlower m hx)
  obtain ⟨b,hbM,hyb⟩ := (mem_carrier_iff G m y).mp (hlower m hy)
  obtain ⟨u,huN,hxu⟩ := (mem_carrier_iff G n x).mp (hlower n hx)
  obtain ⟨v,hvN,hyv⟩ := (mem_carrier_iff G n y).mp (hlower n hy)
  have hxa' : dist x a ≤ G.radius m := hxa
  have hyb' : dist y b ≤ G.radius m := hyb
  have hab : dist a b < d := by
    have h1 := dist_triangle a x b
    rw [dist_comm a x] at h1
    linarith [dist_triangle x y b]
  have hreach := hT a haM b hbM hab u huN v hvN ⟨x,hxu,hxa⟩ ⟨y,hyv,hyb⟩
  have hj := localReach_join G n a (r/2) hreach hxu hyv
  apply connectedComponentIn_mono x ?_ hj
  intro z hz
  have hs := localCarrier_subset G n a (r/2) hz
  refine ⟨ha hnN (hupper n hs.1), ?_⟩
  have hza : dist z a ≤ r/2 + G.radius n := hs.2
  change dist z x ≤ r
  linarith [dist_triangle_right z x a]

theorem grid_of_persistent (G : DiskSystem) (A : ℕ → Set ℂ)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hupper : ∀ n, carrier G n ⊆ A n)
    (hlower : ∀ n, (⋂ k, A k) ⊆ interior (carrier G n))
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, G.radius n < ε)
    (h : PersistentJoin A) : GridPersistent G := by
  intro r hr
  obtain ⟨d,hd,hT⟩ := h (r/2) (by linarith)
  obtain ⟨N₀,hN₀⟩ := hmesh (r/8) (by linarith)
  refine ⟨d,hd,?_⟩
  intro N
  let n := max N N₀
  have hn : N ≤ n := le_max_left _ _
  have hn₀ : N₀ ≤ n := le_max_right _ _
  have hnmesh := hN₀ n hn₀
  obtain ⟨l,hl⟩ := stage_inside_open A ha hc (interior (carrier G n))
    isOpen_interior (hlower n)
  obtain ⟨s,hls,hs⟩ := hT l
  let m := max n s
  have hnm : n ≤ m := le_max_left _ _
  have hsm : s ≤ m := le_max_right _ _
  have hmmesh := hN₀ m (hn₀.trans hnm)
  have hmSub : carrier G m ⊆ A s := (hupper m).trans (ha hsm)
  have hmCarrier : carrier G m ⊆ carrier G n :=
    (hmSub.trans (ha hls)).trans (hl.trans interior_subset)
  refine ⟨n,hn,m,hnm,?_⟩
  intro a haM b hbM hab u huN v hvN huTouch hvTouch
  have haS := hmSub (center_mem_carrier G m haM)
  have hbS := hmSub (center_mem_carrier G m hbM)
  let C := connectedComponentIn (A l ∩ closedBall a (r/2)) a
  have haC : a ∈ C := mem_connectedComponentIn
    ⟨ha hls haS,mem_closedBall_self (by linarith)⟩
  have hbC : b ∈ C := hs a haS b hbS hab
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  let D := (C ∪ cell G m a) ∪ cell G m b
  have hDp : IsPreconnected D :=
    (hCp.union a haC (mem_closedBall_self (G.positive m).le)
      (convex_closedBall a (G.radius m)).isPreconnected).union b
      (Or.inl hbC) (mem_closedBall_self (G.positive m).le)
      (convex_closedBall b (G.radius m)).isPreconnected
  have haCell : cell G m a ⊆ carrier G n := by
    intro z hz
    exact hmCarrier ((mem_carrier_iff G m z).mpr ⟨a,haM,hz⟩)
  have hbCell : cell G m b ⊆ carrier G n := by
    intro z hz
    exact hmCarrier ((mem_carrier_iff G m z).mpr ⟨b,hbM,hz⟩)
  have hCCarrier : C ⊆ carrier G n := by
    intro z hz
    exact interior_subset (hl (connectedComponentIn_subset _ _ hz).1)
  have hDcarrier : D ⊆ carrier G n := union_subset
    (union_subset hCCarrier haCell) hbCell
  have hbDist : dist b a ≤ r/2 := (connectedComponentIn_subset _ _ hbC).2
  have hDbound : ∀ z ∈ D, dist z a ≤ r/2 + G.radius m := by
    intro z hz
    rcases hz with (hz|hz)|hz
    · have hz' : dist z a ≤ r/2 := (connectedComponentIn_subset _ _ hz).2
      linarith [G.positive m]
    · have hz' : dist z a ≤ G.radius m := hz
      linarith
    · have hz' : dist z b ≤ G.radius m := hz
      linarith [dist_triangle z b a]
  have hLocal (q z : ℂ) (hq : q ∈ G.centers n) (hz : z ∈ D)
      (hzq : z ∈ cell G n q) : q ∈ localCenters G n a r := by
    apply Finset.mem_filter.mpr
    refine ⟨hq,?_⟩
    have h1 : dist z q ≤ G.radius n := hzq
    have h2 := hDbound z hz
    have h3 := dist_triangle q z a
    rw [dist_comm q z] at h3
    linarith
  have hDlocal : D ⊆ localCarrier G n a r := by
    intro z hz
    obtain ⟨q,hq,hzq⟩ := (mem_carrier_iff G n z).mp (hDcarrier hz)
    exact mem_iUnion.mpr ⟨⟨q,hLocal q z hq hz hzq⟩,hzq⟩
  obtain ⟨x,hxu,hxa⟩ := huTouch
  obtain ⟨y,hyv,hyb⟩ := hvTouch
  have hxD : x ∈ D := Or.inl (Or.inr hxa)
  have hyD : y ∈ D := Or.inr hyb
  have huL := hLocal u x huN hxD hxu
  have hvL := hLocal v y hvN hyD hyv
  refine ⟨huL,hvL,?_⟩
  exact preconnected_forces_reach
    (fun q : {q : ℂ // q ∈ localCenters G n a r} => cell G n q)
    (fun q => isCompact_closedBall (q : ℂ) (G.radius n)) hDp hDlocal
    (i := ⟨u,huL⟩) (j := ⟨v,hvL⟩) hxD hyD hxu hyv

theorem grid_iff_locallyConnected (G : DiskSystem) (A : ℕ → Set ℂ)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hpad : ∀ n, (⋂ k, A k) ⊆ interior (A n))
    (hupper : ∀ n, carrier G n ⊆ A n)
    (hlower : ∀ n, (⋂ k, A k) ⊆ interior (carrier G n))
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, G.radius n < ε) :
    LocallyConnectedSpace (⋂ k, A k) ↔ GridPersistent G := by
  constructor
  · intro h
    exact grid_of_persistent G A ha hc hupper hlower hmesh
      ((persistent_iff_locallyConnected A ha hc hpad).mpr h)
  · intro h
    exact locallyConnected_of_uniformJoin _
      (uniformJoin_of_grid G A ha hc hupper
        (fun n => (hlower n).trans interior_subset) hmesh h)

end
end LoopsPersistentDiskGraph
