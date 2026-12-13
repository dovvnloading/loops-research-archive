import PlanarFillLimit

/-!
# Stability and obstruction for postcritical-free filled collars

The relevant geometric quantity is the filled hull of an actual
metric thickening, not just distance to the obstacle inventory.
The archive's planar fill upper semicontinuity makes the forward
perturbation theorem possible. The converse retains an obstacle
trapped in a limiting hole, even when every finite seed is full.
-/

namespace DecorationHullCollar

open Set Metric Bornology
open LoopsFormal.ProtectedCarriers

/-- Stable simultaneous perturbation of both the physical seed and
the obstacle set. A margin is reserved for a further thickening of
the perturbed seed before fullification. -/
theorem hull_buffer_stable (K C : Set ℂ) (hK : IsCompact K)
    (hC : IsClosed C) (hd : Disjoint (planarFill K) C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T O : Set ℂ,
      T ⊆ cthickening δ K → O ⊆ cthickening δ C →
      Disjoint (planarFill (cthickening δ T)) O := by
  obtain ⟨ρ,hρ,hsep⟩ := hd.exists_cthickenings (planarFill_compact hK) hC
  let V := thickening ρ (planarFill K)
  have hVo : IsOpen V := isOpen_thickening
  have hKV : planarFill K ⊆ V := self_subset_thickening hρ _
  obtain ⟨d,hdpos,hfill⟩ := planarFill_upper_semicontinuous K hK V hVo hKV
  let δ : ℝ := min ρ (d/2)
  have hδ : 0 < δ := lt_min hρ (by linarith)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδd : δ+δ ≤ d := by
    have h := min_le_right ρ (d/2)
    dsimp [δ]
    linarith
  refine ⟨δ,hδ,?_⟩
  intro T O hT hO
  have hthick : cthickening δ T ⊆ cthickening d K := by
    calc
      cthickening δ T ⊆ cthickening δ (cthickening δ K) :=
        cthickening_subset_of_subset _ hT
      _ ⊆ cthickening (δ+δ) K := cthickening_cthickening_subset hδ.le hδ.le _
      _ ⊆ cthickening d K := cthickening_mono hδd _
  have h1 : planarFill (cthickening δ T) ⊆ cthickening ρ (planarFill K) :=
    (hfill _ hthick).trans (thickening_subset_cthickening ρ _)
  have h2 : O ⊆ cthickening ρ C := hO.trans (cthickening_mono hδρ _)
  exact Set.disjoint_left.mpr (fun _ hz ho => Set.disjoint_left.mp hsep (h1 hz) (h2 ho))

/-- A fixed point of the filled limiting seed has a neighborhood
that is trapped inside the filled positive thickening of every
sufficiently close one-sided approximant. For a hole point the
neighborhood is furnished by its actual open complementary component. -/
theorem hull_point_robust (K : Set ℂ) (hK : IsCompact K)
    (δ : ℝ) (hδ : 0 < δ) (z : ℂ) (hz : z ∈ planarFill K) :
    ∃ ε > 0, ∀ T : Set ℂ, K ⊆ cthickening (δ/2) T →
      ball z ε ⊆ planarFill (cthickening δ T) := by
  by_cases hzK : z ∈ K
  · refine ⟨δ/2,by linarith,?_⟩
    intro T hT x hx
    have hthick : cthickening (δ/2) K ⊆ cthickening δ T := by
      calc
        cthickening (δ/2) K ⊆ cthickening (δ/2) (cthickening (δ/2) T) :=
          cthickening_subset_of_subset _ hT
        _ ⊆ cthickening (δ/2+δ/2) T :=
          cthickening_cthickening_subset (by linarith) (by linarith) _
        _ = cthickening δ T := by rw [show δ/2+δ/2=δ by ring]
    have hxK : x ∈ cthickening (δ/2) K :=
      thickening_subset_cthickening _ _ (ball_subset_thickening hzK _ hx)
    exact planarFill_extensive _ (hthick hxK)
  · let U := connectedComponentIn Kᶜ z
    have hUo : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
    have hzU : z ∈ U := mem_connectedComponentIn hzK
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hUo z hzU
    have hU : U ⊆ planarFill K := by
      intro x hx
      change IsBounded (connectedComponentIn Kᶜ x)
      change IsBounded (connectedComponentIn Kᶜ z) at hz
      rw [← connectedComponentIn_eq hx]
      exact hz
    refine ⟨ε,hε,?_⟩
    intro T hT
    have hsub : K ⊆ cthickening δ T :=
      hT.trans (cthickening_mono (by linarith) _)
    exact hball.trans (hU.trans (planarFill_mono hsub))

/-- For a convergent pair of seed and obstacle inventories, a positive
eventual filled buffer exists exactly when the limiting obstacle
misses the entire filled limiting seed. The convergence is expressed
by explicit two-sided metric inclusions rather than an unverified
model-to-physical identification. -/
theorem hull_buffer_eventually_iff (Q O : ℕ → Set ℂ) (K C : Set ℂ)
    (hK : IsCompact K) (hC : IsClosed C)
    (hnear : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Q n ⊆ cthickening ε K ∧ O n ⊆ cthickening ε C ∧
      K ⊆ cthickening ε (Q n) ∧ C ⊆ cthickening ε (O n)) :
    (∃ δ > 0, ∃ N, ∀ n ≥ N,
      Disjoint (planarFill (cthickening δ (Q n))) (O n)) ↔
    Disjoint (planarFill K) C := by
  constructor
  · rintro ⟨δ,hδ,N,hbuf⟩
    apply Set.disjoint_left.mpr
    intro z hz hzC
    obtain ⟨ε,hε,hrob⟩ := hull_point_robust K hK δ hδ z hz
    let e := min (δ/2) (ε/2)
    have he : 0 < e := lt_min (by linarith) (by linarith)
    have heδ : e ≤ δ/2 := min_le_left _ _
    have heε : e < ε := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨M,hM⟩ := hnear e he
    let n := max N M
    have hnN : N ≤ n := le_max_left _ _
    have hnM : M ≤ n := le_max_right _ _
    have h := hM n hnM
    have hKQ : K ⊆ cthickening (δ/2) (Q n) :=
      h.2.2.1.trans (cthickening_mono heδ _)
    have hzO : z ∈ thickening ε (O n) :=
      cthickening_subset_thickening' hε heε _ (h.2.2.2 hzC)
    rw [thickening_eq_biUnion_ball] at hzO
    obtain ⟨p,hp⟩ := mem_iUnion.mp hzO
    obtain ⟨hpO,hzp⟩ := mem_iUnion.mp hp
    have hpz : p ∈ ball z ε := by simpa only [mem_ball,dist_comm] using hzp
    exact Set.disjoint_left.mp (hbuf n hnN) (hrob (Q n) hKQ hpz) hpO
  · intro hd
    obtain ⟨δ,hδ,hstable⟩ := hull_buffer_stable K C hK hC hd
    obtain ⟨N,hN⟩ := hnear δ hδ
    exact ⟨δ,hδ,N,fun n hn => hstable (Q n) (O n) (hN n hn).1 (hN n hn).2.1⟩

/-- A finite admissible reference atlas gives one uniform buffer
for every pair lying within the common perturbation radius of a
reference pair. No bound on the number of actual templates is used. -/
theorem uniform_hull_buffer_of_finite_atlas {ι : Type*} [Fintype ι] [Nonempty ι]
    (K C : ι → Set ℂ) (hK : ∀ i, IsCompact (K i))
    (hC : ∀ i, IsClosed (C i)) (hd : ∀ i, Disjoint (planarFill (K i)) (C i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T O : Set ℂ,
      (∃ i, T ⊆ cthickening δ (K i) ∧ O ⊆ cthickening δ (C i)) →
      Disjoint (planarFill (cthickening δ T)) O := by
  classical
  choose d hdpos hstable using fun i => hull_buffer_stable (K i) (C i) (hK i) (hC i) (hd i)
  obtain ⟨i,_,hmin⟩ := (Finset.univ : Finset ι).exists_min_image d Finset.univ_nonempty
  refine ⟨d i,hdpos i,?_⟩
  intro T O hex
  obtain ⟨j,hT,hO⟩ := hex
  have hle : d i ≤ d j := hmin j (Finset.mem_univ j)
  have hj := hstable j T O (hT.trans (cthickening_mono hle _))
    (hO.trans (cthickening_mono hle _))
  exact Set.disjoint_left.mpr (fun _ hz ho => Set.disjoint_left.mp hj
    (planarFill_mono (cthickening_mono hle _) hz) ho)

/-- Positive Euclidean clearance is not a uniform filled-collar
certificate: full connected arcs on a fixed circle can trap the
origin after an arbitrarily small prescribed thickening. This is
a planar obstruction, not a claimed native quadratic family. -/
theorem distance_alone_not_uniform_hull_buffer (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Set ℂ, IsCompact A ∧ IsConnected A ∧
      A ⊆ sphere (0 : ℂ) 1 ∧ planarFill A = A ∧
      (0 : ℂ) ∉ A ∧ (0 : ℂ) ∈ planarFill (cthickening δ A) := by
  obtain ⟨A,hcomp,hconn,_,_,hsub,hcover,hfull,_,hfill⟩ :=
    full_connected_approx_nonfull_unitSphere δ hδ
  have h0 : (0 : ℂ) ∉ A := by
    intro hz
    have hs := hsub hz
    simp at hs
  have hcircle : sphere (0 : ℂ) 1 ⊆ cthickening δ A :=
    hcover.trans (thickening_subset_cthickening _ _)
  have h0fill : (0 : ℂ) ∈ planarFill (sphere (0 : ℂ) 1) := by
    rw [planarFill_unitSphere]
    exact mem_closedBall_self (by norm_num)
  exact ⟨A,hcomp,hconn,hsub,hfull,h0,planarFill_mono hcircle h0fill⟩

end DecorationHullCollar
