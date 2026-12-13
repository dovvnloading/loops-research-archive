import RationalParameterGrid

/-!
# A margin-stable defect spectrum

Bad distances are genuine finite minima, and not measurements at an
arbitrarily shrinking tolerance. Two-sided margin transfer relates these
finite thresholds to the actual compact limit. A cut distinguishes an
internal graph obstruction from mere clipping at the edge of a window.
-/
namespace LoopsPersistenceDefects

open Set Metric Filter Topology
open LoopsPersistentParameterJoins LoopsPersistentDiskGraph
open LoopsRationalParameterGrid

noncomputable section
open scoped Classical

def GoodAt (K : Set ℂ) (r δ : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → JoinWithin K r x y

def CofinalGrid (G : DiskSystem) (r δ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ n, GridTest G r δ n m

def EventualGrid (G : DiskSystem) (r δ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ M ≥ n, ∀ m ≥ M, GridTest G r δ n m

def TailFailure (G : DiskSystem) (r δ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, ¬ GridTest G r δ n m

theorem eventual_implies_cofinal (G : DiskSystem) (r δ : ℝ)
    (h : EventualGrid G r δ) : CofinalGrid G r δ := by
  obtain ⟨N,hN⟩ := h
  intro k
  obtain ⟨M,hM,hT⟩ := hN (max N k) (le_max_left _ _)
  exact ⟨max N k,le_max_right _ _,M,hM,hT M le_rfl⟩

theorem tailFailure_iff_not_cofinal (G : DiskSystem) (r δ : ℝ) :
    TailFailure G r δ ↔ ¬ CofinalGrid G r δ := by
  unfold TailFailure CofinalGrid
  push_neg <;> rfl

/-- Cofinal graph success implies actual small joins, with arbitrarily
small positive margins in both radius and endpoint threshold. -/
theorem goodAt_of_cofinal_grid (G : DiskSystem) (A : ℕ → Set ℂ)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hupper : ∀ n, carrier G n ⊆ A n)
    (hlower : ∀ n, (⋂ k, A k) ⊆ carrier G n)
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, G.radius n < ε)
    {r R δ D : ℝ} (hR : 0 < R) (hr : r < R) (hD : D < δ)
    (h : CofinalGrid G r δ) : GoodAt (⋂ k, A k) R D := by
  obtain ⟨N₀,hN₀⟩ := hmesh (min ((R-r)/3) ((δ-D)/3))
    (lt_min (by linarith) (by linarith))
  intro x hx y hy hxy
  unfold JoinWithin
  rw [← clipped_component_limit A ha hc (closedBall x R) isClosed_closedBall x
    ⟨hx,mem_closedBall_self hR.le⟩]
  apply mem_iInter.mpr
  intro N
  obtain ⟨n,hn,m,hm,hT⟩ := h (max N N₀)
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
  have hab : dist a b < δ := by
    have h1 := dist_triangle a x b
    rw [dist_comm a x] at h1
    linarith [dist_triangle x y b]
  have hreach := hT a haM b hbM hab u huN v hvN ⟨x,hxu,hxa⟩ ⟨y,hyv,hyb⟩
  have hj := localReach_join G n a r hreach hxu hyv
  apply connectedComponentIn_mono x ?_ hj
  intro z hz
  have hs := localCarrier_subset G n a r hz
  refine ⟨ha hnN (hupper n hs.1), ?_⟩
  have hza : dist z a ≤ r + G.radius n := hs.2
  change dist z x ≤ R
  linarith [dist_triangle_right z x a]

/-- A genuine physical obstruction is not a subsequence effect. With
strict margins it forces every sufficiently late carrier and endpoint
clock to fail. This uses no local-connectivity assumption. -/
theorem physical_failure_forces_tail (G : DiskSystem) (A : ℕ → Set ℂ)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hupper : ∀ n, carrier G n ⊆ A n)
    (hlower : ∀ n, (⋂ k, A k) ⊆ carrier G n)
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, G.radius n < ε)
    {r R δ D : ℝ} (hR : 0 < R) (hr : r < R) (hD : D < δ)
    (hbad : ¬ GoodAt (⋂ k, A k) R D) : TailFailure G r δ := by
  apply (tailFailure_iff_not_cofinal G r δ).mpr
  intro h
  exact hbad (goodAt_of_cofinal_grid G A ha hc hupper hlower hmesh hR hr hD h)

/-- Reverse quantitative transfer at a single radius. The endpoint
clock is eventually universal, not just existential on a subsequence. -/
theorem eventual_grid_of_goodAt (G : DiskSystem) (A : ℕ → Set ℂ)
    (ha : Antitone A) (hc : ∀ n, IsCompact (A n))
    (hupper : ∀ n, carrier G n ⊆ A n)
    (hlower : ∀ n, (⋂ k, A k) ⊆ interior (carrier G n))
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, G.radius n < ε)
    {R r D δ : ℝ} (hR : 0 ≤ R) (hr : R < r) (hδ : δ < D)
    (hgood : GoodAt (⋂ k, A k) R D) : EventualGrid G r δ := by
  let K := ⋂ k, A k
  have hK : IsCompact K := limit_compact A hc
  obtain ⟨N,hN⟩ := hmesh ((r-R)/4) (by linarith)
  refine ⟨N,?_⟩
  intro n hn
  have hnmesh := hN n hn
  obtain ⟨e,he,heSub⟩ := hK.exists_thickening_subset_open isOpen_interior (hlower n)
  let t := min (e/4) (min ((r-R)/8) ((D-δ)/4))
  have ht : 0 < t := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hte : t ≤ e/4 := min_le_left _ _
  have htr : t ≤ (r-R)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have htd : t ≤ (D-δ)/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m₀,hm₀⟩ := stage_inside_open A ha hc (thickening t K)
    isOpen_thickening (self_subset_thickening ht K)
  obtain ⟨m₁,hm₁⟩ := hmesh t ht
  let M := max n (max m₀ m₁)
  refine ⟨M,le_max_left _ _,?_⟩
  intro m hm
  have hm0 : m₀ ≤ m := (le_max_left m₀ m₁).trans ((le_max_right n _).trans hm)
  have hm1 : m₁ ≤ m := (le_max_right m₀ m₁).trans ((le_max_right n _).trans hm)
  have hmmesh := hm₁ m hm1
  have hnear : carrier G m ⊆ thickening t K :=
    (hupper m).trans ((ha hm0).trans hm₀)
  intro a haM b hbM hab u huN v hvN huTouch hvTouch
  obtain ⟨x,hxK,hax⟩ := mem_thickening_iff.mp (hnear (center_mem_carrier G m haM))
  obtain ⟨y,hyK,hby⟩ := mem_thickening_iff.mp (hnear (center_mem_carrier G m hbM))
  have hxy : dist x y < D := by
    have h1 := dist_triangle x a y
    rw [dist_comm x a] at h1
    linarith [dist_triangle a b y]
  let C := connectedComponentIn (K ∩ closedBall x R) x
  have hxC : x ∈ C := mem_connectedComponentIn ⟨hxK,mem_closedBall_self hR⟩
  have hyC : y ∈ C := hgood x hxK y hyK hxy
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  let U := closedBall x (2*t)
  let V := closedBall y (2*t)
  let W := (C ∪ U) ∪ V
  have hWp : IsPreconnected W :=
    (hCp.union x hxC (mem_closedBall_self (by linarith))
      (convex_closedBall x (2*t)).isPreconnected).union y
      (Or.inl hyC) (mem_closedBall_self (by linarith))
      (convex_closedBall y (2*t)).isPreconnected
  have hU : U ⊆ carrier G n := by
    intro z hz
    have hz' : dist z x ≤ 2*t := hz
    exact interior_subset (heSub (mem_thickening_iff.mpr ⟨x,hxK,by linarith⟩))
  have hV : V ⊆ carrier G n := by
    intro z hz
    have hz' : dist z y ≤ 2*t := hz
    exact interior_subset (heSub (mem_thickening_iff.mpr ⟨y,hyK,by linarith⟩))
  have hC : C ⊆ carrier G n := by
    intro z hz
    exact interior_subset (hlower n (connectedComponentIn_subset _ _ hz).1)
  have hW : W ⊆ carrier G n := union_subset (union_subset hC hU) hV
  have hyx : dist y x ≤ R := (connectedComponentIn_subset _ _ hyC).2
  have hWbound : ∀ z ∈ W, dist z a ≤ R+3*t := by
    intro z hz
    rcases hz with (hz|hz)|hz
    · have hh : dist z x ≤ R := (connectedComponentIn_subset _ _ hz).2
      linarith [dist_triangle_right z a x]
    · have hh : dist z x ≤ 2*t := hz
      linarith [dist_triangle_right z a x]
    · have hh : dist z y ≤ 2*t := hz
      have hh' := dist_triangle z y x
      linarith [dist_triangle_right z a x]
  have hLocal (q z : ℂ) (hq : q ∈ G.centers n) (hz : z ∈ W)
      (hzq : z ∈ cell G n q) : q ∈ localCenters G n a r := by
    apply Finset.mem_filter.mpr
    refine ⟨hq,?_⟩
    have h1 : dist z q ≤ G.radius n := hzq
    have h2 := hWbound z hz
    have h3 := dist_triangle q z a
    rw [dist_comm q z] at h3
    linarith
  have hWlocal : W ⊆ localCarrier G n a r := by
    intro z hz
    obtain ⟨q,hq,hzq⟩ := (mem_carrier_iff G n z).mp (hW hz)
    exact mem_iUnion.mpr ⟨⟨q,hLocal q z hq hz hzq⟩,hzq⟩
  obtain ⟨p,hpu,hpa⟩ := huTouch
  obtain ⟨q,hqv,hqb⟩ := hvTouch
  have hpU : p ∈ U := by
    have h1 : dist p a ≤ G.radius m := hpa
    change dist p x ≤ 2*t
    linarith [dist_triangle p a x]
  have hqV : q ∈ V := by
    have h1 : dist q b ≤ G.radius m := hqb
    change dist q y ≤ 2*t
    linarith [dist_triangle q b y]
  have hpW : p ∈ W := Or.inl (Or.inr hpU)
  have hqW : q ∈ W := Or.inr hqV
  have huL := hLocal u p huN hpW hpu
  have hvL := hLocal v q hvN hqW hqv
  refine ⟨huL,hvL,?_⟩
  exact preconnected_forces_reach
    (fun q : {q : ℂ // q ∈ localCenters G n a r} => cell G n q)
    (fun q => isCompact_closedBall (q : ℂ) (G.radius n)) hWp hWlocal
    (i := ⟨u,huL⟩) (j := ⟨v,hvL⟩) hpW hqW hpu hqv

/-- Specialization to the actual rational lattice, with independent margins. -/
theorem actual_eventual_success {R r D δ : ℝ}
    (hR : 0 ≤ R) (hr : R < r) (hδ : δ < D)
    (h : GoodAt parameterSet R D) : EventualGrid rationalGrid r δ := by
  have hlower : ∀ n, (⋂ k, stage k) ⊆ interior (carrier rationalGrid n) := by
    intro n
    rw [stage_limit]
    exact rationalGrid_padding n
  rw [← stage_limit] at h
  exact eventual_grid_of_goodAt rationalGrid stage stage_antitone stage_compact
    rationalGrid_upper hlower mesh_cofinal hR hr hδ h

theorem actual_tail_failure {r R δ D : ℝ}
    (hR : 0 < R) (hr : r < R) (hD : D < δ)
    (h : ¬ GoodAt parameterSet R D) : TailFailure rationalGrid r δ := by
  have hlower : ∀ n, (⋂ k, stage k) ⊆ carrier rationalGrid n := by
    intro n
    rw [stage_limit]
    exact (rationalGrid_padding n).trans interior_subset
  rw [← stage_limit] at h
  exact physical_failure_forces_tail rationalGrid stage stage_antitone stage_compact
    rationalGrid_upper hlower mesh_cofinal hR hr hD h

/-- A bad pair is defined independently of the requested proximity threshold. -/
def BadPair (G : DiskSystem) (n m : ℕ) (r : ℝ) (a b : ℂ) : Prop :=
  ∃ u ∈ G.centers n, ∃ v ∈ G.centers n,
    (cell G n u ∩ cell G m a).Nonempty ∧
    (cell G n v ∩ cell G m b).Nonempty ∧
    ¬ localReach G n a r u v

def badSquared (G : DiskSystem) (n m : ℕ) (r : ℝ) : Finset ℝ :=
  (((G.centers m).product (G.centers m)).filter
    (fun p => BadPair G n m r p.1 p.2)).image (fun p => dist p.1 p.2 ^ 2)

theorem mem_badSquared (G : DiskSystem) (n m : ℕ) (r s : ℝ) :
    s ∈ badSquared G n m r ↔
      ∃ a ∈ G.centers m, ∃ b ∈ G.centers m,
        BadPair G n m r a b ∧ dist a b ^ 2 = s := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    have hp' := Finset.mem_filter.mp hp
    have hpair := Finset.mem_product.mp hp'.1
    exact ⟨p.1,hpair.1,p.2,hpair.2,hp'.2,he⟩
  · rintro ⟨a,ha,b,hb,hbad,he⟩
    exact Finset.mem_image.mpr ⟨(a,b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hbad⟩,he⟩

theorem gridTest_iff_bad_distance (G : DiskSystem) (n m : ℕ) (r δ : ℝ) :
    GridTest G r δ n m ↔
      ∀ a ∈ G.centers m, ∀ b ∈ G.centers m,
        BadPair G n m r a b → δ ≤ dist a b := by
  constructor
  · intro h a ha b hb hbad
    obtain ⟨u,hu,v,hv,hua,hvb,hno⟩ := hbad
    by_contra hlt
    exact hno (h a ha b hb (lt_of_not_ge hlt) u hu v hv hua hvb)
  · intro h a ha b hb hab u hu v hv hua hvb
    by_contra hno
    exact (not_lt_of_ge (h a ha b hb ⟨u,hu,v,hv,hua,hvb,hno⟩)) hab

theorem gridTest_iff_squared_spectrum (G : DiskSystem) (n m : ℕ) (r δ : ℝ)
    (hδ : 0 ≤ δ) :
    GridTest G r δ n m ↔ ∀ s ∈ badSquared G n m r, δ^2 ≤ s := by
  rw [gridTest_iff_bad_distance]
  constructor
  · intro h s hs
    obtain ⟨a,ha,b,hb,hbad,he⟩ := (mem_badSquared G n m r s).mp hs
    rw [← he]
    exact (sq_le_sq₀ hδ dist_nonneg).mpr (h a ha b hb hbad)
  · intro h a ha b hb hbad
    exact (sq_le_sq₀ hδ dist_nonneg).mp
      (h _ ((mem_badSquared G n m r _).mpr ⟨a,ha,b,hb,hbad,rfl⟩))

/-- The entire tolerance axis is characterized by a single exact finite
minimum, including equality at the critical value (strict proximity). -/
theorem gridTest_iff_min_defect (G : DiskSystem) (n m : ℕ) (r δ : ℝ)
    (hδ : 0 ≤ δ) (h : (badSquared G n m r).Nonempty) :
    GridTest G r δ n m ↔ δ^2 ≤ (badSquared G n m r).min' h := by
  rw [gridTest_iff_squared_spectrum G n m r δ hδ]
  constructor
  · intro hh
    exact hh _ (Finset.min'_mem _ h)
  · intro hh s hs
    exact hh.trans (Finset.min'_le _ _ hs)

theorem empty_spectrum_all_tolerances (G : DiskSystem) (n m : ℕ) (r δ : ℝ)
    (hδ : 0 ≤ δ) (h : badSquared G n m r = ∅) :
    GridTest G r δ n m := by
  rw [gridTest_iff_squared_spectrum G n m r δ hδ,h]
  simp

theorem min_defect_has_witness (G : DiskSystem) (n m : ℕ) (r : ℝ)
    (h : (badSquared G n m r).Nonempty) :
    ∃ a ∈ G.centers m, ∃ b ∈ G.centers m, BadPair G n m r a b ∧
      dist a b ^ 2 = (badSquared G n m r).min' h :=
  (mem_badSquared G n m r _).mp (Finset.min'_mem _ h)

/-- An unreachable graph target has a separating cut, and conversely.
Finiteness is not needed for this elementary certificate theorem. -/
theorem not_reach_iff_cut {ι X : Type*} (D : ι → Set X) (i j : ι) :
    ¬ Reach D i j ↔
      ∃ S : Set ι, i ∈ S ∧ j ∉ S ∧
        ∀ u ∈ S, ∀ v ∉ S, ¬ (D u ∩ D v).Nonempty := by
  constructor
  · intro h
    refine ⟨{k | Reach D i k},Relation.ReflTransGen.refl,h,?_⟩
    intro u hu v hv huv
    exact hv (Relation.ReflTransGen.tail hu huv)
  · rintro ⟨S,hi,hj,hcut⟩ h
    have hs : j ∈ S := by
      clear hj
      induction h with
      | refl => exact hi
      | @tail b c hab hbc ih =>
        by_contra hnot
        exact hcut b ih c hnot hbc
    exact hj hs

/-- With the proper mesh slack, a bad demand cannot be explained by
either carrier contact falling outside the chosen window. -/
theorem contacts_inside_window (G : DiskSystem) (n m : ℕ) (r δ : ℝ)
    (hδ : 0 < δ) (hslack : δ+G.radius n+G.radius m ≤ r)
    {a b u v : ℂ} (hab : dist a b < δ)
    (hu : u ∈ G.centers n) (hv : v ∈ G.centers n)
    (hua : (cell G n u ∩ cell G m a).Nonempty)
    (hvb : (cell G n v ∩ cell G m b).Nonempty) :
    u ∈ localCenters G n a r ∧ v ∈ localCenters G n a r := by
  have h1 : dist u a ≤ G.radius n + G.radius m :=
    dist_le_add_of_nonempty_closedBall_inter_closedBall hua
  have h2 : dist v b ≤ G.radius n + G.radius m :=
    dist_le_add_of_nonempty_closedBall_inter_closedBall hvb
  constructor
  · exact Finset.mem_filter.mpr ⟨hu,by linarith⟩
  · apply Finset.mem_filter.mpr
    refine ⟨hv,?_⟩
    have ht := dist_triangle v b a
    rw [dist_comm b a] at ht
    linarith

theorem bad_contact_cut (G : DiskSystem) (n m : ℕ) (r δ : ℝ)
    (hδ : 0 < δ) (hslack : δ+G.radius n+G.radius m ≤ r)
    {a b u v : ℂ} (hab : dist a b < δ)
    (hu : u ∈ G.centers n) (hv : v ∈ G.centers n)
    (hua : (cell G n u ∩ cell G m a).Nonempty)
    (hvb : (cell G n v ∩ cell G m b).Nonempty)
    (hbad : ¬ localReach G n a r u v) :
    ∃ huL : u ∈ localCenters G n a r, ∃ hvL : v ∈ localCenters G n a r,
      ∃ S : Set {q : ℂ // q ∈ localCenters G n a r},
        ⟨u,huL⟩ ∈ S ∧ ⟨v,hvL⟩ ∉ S ∧
        ∀ p ∈ S, ∀ q ∉ S, ¬ (cell G n p ∩ cell G n q).Nonempty := by
  obtain ⟨huL,hvL⟩ := contacts_inside_window G n m r δ hδ hslack hab hu hv hua hvb
  refine ⟨huL,hvL,?_⟩
  apply (not_reach_iff_cut
    (fun q : {q : ℂ // q ∈ localCenters G n a r} => cell G n q)
      ⟨u,huL⟩ ⟨v,hvL⟩).mp
  intro h
  exact hbad ⟨huL,hvL,h⟩


/-- Cap at one to give a nonempty bounded real set of admissible
tolerances even at radii where every tolerance works. -/
def cappedTolerance (K : Set ℂ) (r : ℝ) : ℝ :=
  sSup {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ GoodAt K r δ}

theorem goodAt_mono (K : Set ℂ) {r r' δ δ' : ℝ}
    (hr : r ≤ r') (hδ : δ' ≤ δ) (h : GoodAt K r δ) :
    GoodAt K r' δ' := by
  intro x hx y hy hxy
  have hj := h x hx y hy (hxy.trans_le hδ)
  unfold JoinWithin at hj ⊢
  -- Enlarge only the ball, keeping the ambient set and intersection order fixed.
  have hsub : K ∩ closedBall x r ⊆ K ∩ closedBall x r' := by
    intro z hz
    exact ⟨hz.1, closedBall_subset_closedBall hr hz.2⟩
  exact connectedComponentIn_mono x hsub hj

theorem tolerance_candidates_nonempty (K : Set ℂ) (r : ℝ) :
    ({δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ GoodAt K r δ} : Set ℝ).Nonempty := by
  refine ⟨0,le_rfl,zero_le_one,?_⟩
  intro x hx y hy hxy
  exact False.elim ((not_lt_of_ge dist_nonneg) hxy)

theorem tolerance_candidates_bdd (K : Set ℂ) (r : ℝ) :
    BddAbove {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ GoodAt K r δ} :=
  ⟨1,fun _ h => h.2.1⟩

theorem cappedTolerance_le_of_failure (K : Set ℂ) (r δ : ℝ)
    (hbad : ¬ GoodAt K r δ) : cappedTolerance K r ≤ δ := by
  apply csSup_le (tolerance_candidates_nonempty K r)
  intro D hD
  by_contra hnot
  exact hbad (goodAt_mono K le_rfl (le_of_lt (lt_of_not_ge hnot)) hD.2.2)

theorem cappedTolerance_pos_iff (K : Set ℂ) (r : ℝ) :
    0 < cappedTolerance K r ↔ ∃ δ > 0, GoodAt K r δ := by
  constructor
  · intro hp
    by_contra h
    push_neg at h
    have hz : cappedTolerance K r ≤ 0 := by
      apply csSup_le (tolerance_candidates_nonempty K r)
      intro δ hδ
      by_contra hnot
      exact h δ (lt_of_not_ge hnot) hδ.2.2
    exact (not_lt_of_ge hz) hp
  · rintro ⟨δ,hδ,h⟩
    have hp : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hm : min δ 1 ∈ {D : ℝ | 0 ≤ D ∧ D ≤ 1 ∧ GoodAt K r D} :=
      ⟨hp.le,min_le_right _ _,goodAt_mono K le_rfl (min_le_left _ _) h⟩
    exact hp.trans_le (le_csSup (tolerance_candidates_bdd K r) hm)

theorem actual_mlc_iff_positive_tolerance :
    LocallyConnectedSpace parameterSet ↔ ∀ r > 0, 0 < cappedTolerance parameterSet r := by
  have hc : IsCompact parameterSet := by
    rw [← stage_limit]
    exact limit_compact stage stage_compact
  constructor
  · intro h r hr
    exact (cappedTolerance_pos_iff parameterSet r).mpr
      (uniformJoin_of_locallyConnected parameterSet hc h r hr)
  · intro h
    apply locallyConnected_of_uniformJoin parameterSet
    intro r hr
    exact (cappedTolerance_pos_iff parameterSet r).mp (h r hr)

end
end LoopsPersistenceDefects
