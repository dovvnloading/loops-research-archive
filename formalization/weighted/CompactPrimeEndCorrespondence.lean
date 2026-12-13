import PrimeEndImpressionDecomposition

/-!
# Compact angular–physical impression correspondence

The joint graph remembers actual angular coordinates instead of
identifying angles with equal physical impressions. The compact
projection argument removes the finite-rank premise from the
partition-contact theorem.
-/

namespace CompactPrimeEndCorrespondence

open Set Metric PrimeEndSectorFilters PrimeEndImpressionDecomposition

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Joint angular and physical cluster relation. The positive height
is forgotten only after recording both coordinates. -/
def jointGraph (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) : Set (X × Y) :=
  ⋂ n, closure ((fun p : X × ℝ => (p.1, ψ p)) '' trace (A n) (H n))

theorem joint_graph_closed (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) : IsClosed (jointGraph ψ A H) := by
  unfold jointGraph
  exact isClosed_iInter (fun _ => isClosed_closure)

/-- The fiber of the joint cluster relation is precisely the localized
impression, not the unrestricted ordinary prime-end impression. -/
theorem joint_graph_iff (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) (ha : Antitone A) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε) (θ : X) (z : Y) :
    (θ,z) ∈ jointGraph ψ A H ↔ z ∈ restrictedImpression ψ A H θ := by
  constructor
  · intro h n ε he
    apply Metric.mem_closure_iff.mpr
    intro δ hd
    obtain ⟨j, hj⟩ := hsmall ε he
    let k := max n j
    have hk : H k < ε := (hh (le_max_right n j)).trans_lt hj
    have hcl : (θ,z) ∈ closure ((fun p : X × ℝ => (p.1, ψ p)) ''
        trace (A k) (H k)) := mem_iInter.mp h k
    obtain ⟨w, ⟨p, hp, rfl⟩, hw⟩ :=
      Metric.mem_closure_iff.mp hcl (min ε δ) (lt_min he hd)
    rw [Prod.dist_eq, max_lt_iff] at hw
    change dist θ p.1 < min ε δ ∧ dist z (ψ p) < min ε δ at hw
    refine ⟨ψ p, ⟨p, ⟨?_, ?_⟩, rfl⟩, hw.2.trans_le (min_le_right _ _)⟩
    · exact ⟨ha (le_max_left n j) hp.1, hp.2.1,
        hp.2.2.trans (hh (le_max_left n j))⟩
    · refine ⟨?_, hp.2.1, hp.2.2.trans_lt hk⟩
      apply Metric.mem_ball.mpr
      rw [dist_comm p.1 θ]
      exact hw.1.trans_le (min_le_left _ _)
  · intro hz
    apply mem_iInter.mpr
    intro n
    apply Metric.mem_closure_iff.mpr
    intro δ hd
    obtain ⟨w, ⟨p, hp, rfl⟩, hw⟩ :=
      Metric.mem_closure_iff.mp (hz n δ hd) δ hd
    refine ⟨(p.1, ψ p), ⟨p, hp.1, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    change dist θ p.1 < δ ∧ dist z (ψ p) < δ
    exact ⟨by rw [dist_comm θ p.1]; exact Metric.mem_ball.mp hp.2.1, hw⟩

/-- Every joint cluster pair belongs to the limiting angular footprint
and the actual nested physical cluster set. -/
theorem joint_graph_subset (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) (hc : ∀ n, IsClosed (A n)) :
    jointGraph ψ A H ⊆
      (⋂ n, A n) ×ˢ (⋂ n, closure (ψ '' trace (A n) (H n))) := by
  intro p hp
  have hstage (n : ℕ) : p ∈ A n ×ˢ closure (ψ '' trace (A n) (H n)) := by
    apply closure_minimal _ ((hc n).prod isClosed_closure) (mem_iInter.mp hp n)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hq.1, subset_closure ⟨q, hq, rfl⟩⟩
  exact ⟨mem_iInter.mpr (fun n => (hstage n).1),
    mem_iInter.mpr (fun n => (hstage n).2)⟩

/-- Compactness of the entire relation requires only compact initial
coordinate and physical bounds, and closed angular footprints. -/
theorem joint_graph_compact (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) (hc : ∀ n, IsClosed (A n))
    (hA : IsCompact (A 0))
    (hphys : IsCompact (closure (ψ '' trace (A 0) (H 0)))) :
    IsCompact (jointGraph ψ A H) := by
  apply (hA.prod hphys).of_isClosed_subset (joint_graph_closed ψ A H)
  intro p hp
  have h := joint_graph_subset ψ A H hc hp
  exact ⟨mem_iInter.mp h.1 0, mem_iInter.mp h.2 0⟩

/-- Both projections are exact. Surjectivity on the angular coordinate
uses the compact physical bound; the converse uses angular compactness. -/
theorem joint_graph_projections (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) (hc : ∀ n, IsCompact (A n)) (ha : Antitone A)
    (hp : ∀ n, 0 < H n) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hphys : IsCompact (closure (ψ '' trace (A 0) (H 0)))) :
    Prod.fst '' jointGraph ψ A H = (⋂ n, A n) ∧
    Prod.snd '' jointGraph ψ A H =
      (⋂ n, closure (ψ '' trace (A n) (H n))) := by
  have hsub := joint_graph_subset ψ A H (fun n => (hc n).isClosed)
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨p, hpG, rfl⟩
      exact (hsub hpG).1
    · intro θ hθ
      obtain ⟨z, hz⟩ := restricted_impression_nonempty ψ A H θ ha hp hh hsmall hθ hphys
      exact ⟨(θ,z), (joint_graph_iff ψ A H ha hh hsmall θ z).2 hz, rfl⟩
  · apply Subset.antisymm
    · rintro _ ⟨p, hpG, rfl⟩
      exact (hsub hpG).2
    · intro z hz
      rw [exterior_impression_decomposition ψ A H hc ha hp hh hsmall] at hz
      obtain ⟨θ, hθ⟩ := mem_iUnion.mp hz
      obtain ⟨_, hzθ⟩ := mem_iUnion.mp hθ
      exact ⟨(θ,z), (joint_graph_iff ψ A H ha hh hsmall θ z).2 hzθ, rfl⟩

/-- A compact family of angular labels has compact union of physical
impressions. No continuity of individual impressions is assumed. -/
theorem compact_impression_union (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) (ha : Antitone A) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hphys : IsCompact (closure (ψ '' trace (A 0) (H 0))))
    (P : Set X) (hP : IsCompact P) :
    IsCompact (⋃ θ ∈ P, restrictedImpression ψ A H θ) := by
  let C := closure (ψ '' trace (A 0) (H 0))
  let B := (P ×ˢ C) ∩ jointGraph ψ A H
  have hB : IsCompact B :=
    (hP.prod hphys).inter_right (joint_graph_closed ψ A H)
  have heq : Prod.snd '' B = ⋃ θ ∈ P, restrictedImpression ψ A H θ := by
    ext z
    constructor
    · rintro ⟨⟨θ,w⟩, hmem, rfl⟩
      exact mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hmem.1.1,
        (joint_graph_iff ψ A H ha hh hsmall θ w).1 hmem.2⟩⟩
    · intro hz
      obtain ⟨θ,hθ⟩ := mem_iUnion.mp hz
      obtain ⟨hPθ,hzθ⟩ := mem_iUnion.mp hθ
      have hzC : z ∈ C :=
        closure_mono (image_mono inter_subset_left) (hzθ 0 1 (by norm_num))
      exact ⟨(θ,z), ⟨⟨hPθ,hzC⟩,
        (joint_graph_iff ψ A H ha hh hsmall θ z).2 hzθ⟩, rfl⟩
  rw [← heq]
  exact hB.image continuous_snd

/-- Compact covers, not just finite partitions, must have a genuine
physical impression contact across their two nonempty sides. -/
theorem compact_partition_contact (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) (hc : ∀ n, IsCompact (A n)) (ha : Antitone A)
    (hp : ∀ n, 0 < H n) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hphys : IsCompact (closure (ψ '' trace (A 0) (H 0))))
    (hconn : IsPreconnected (⋂ n, closure (ψ '' trace (A n) (H n))))
    (P Q : Set X) (hPc : IsCompact P) (hQc : IsCompact Q)
    (hP : P ⊆ ⋂ n, A n) (hQ : Q ⊆ ⋂ n, A n)
    (hcover : (⋂ n, A n) ⊆ P ∪ Q)
    (hpn : P.Nonempty) (hqn : Q.Nonempty) :
    ∃ θ ∈ P, ∃ η ∈ Q,
      (restrictedImpression ψ A H θ ∩ restrictedImpression ψ A H η).Nonempty := by
  let L := ⋂ n, A n
  let E := ⋂ n, closure (ψ '' trace (A n) (H n))
  let U := ⋃ θ ∈ P, restrictedImpression ψ A H θ
  let V := ⋃ θ ∈ Q, restrictedImpression ψ A H θ
  have hEq : E = ⋃ θ ∈ L, restrictedImpression ψ A H θ :=
    exterior_impression_decomposition ψ A H hc ha hp hh hsmall
  have hu : IsClosed U := (compact_impression_union ψ A H ha hh hsmall hphys P hPc).isClosed
  have hv : IsClosed V := (compact_impression_union ψ A H ha hh hsmall hphys Q hQc).isClosed
  have hUV : E ⊆ U ∪ V := by
    intro z hz
    rw [hEq] at hz
    obtain ⟨θ,hθ⟩ := mem_iUnion.mp hz
    obtain ⟨hθL,hzθ⟩ := mem_iUnion.mp hθ
    rcases hcover hθL with hθP | hθQ
    · exact Or.inl (mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hθP,hzθ⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hθQ,hzθ⟩⟩)
  have hmeetU : (E ∩ U).Nonempty := by
    obtain ⟨θ,hθ⟩ := hpn
    obtain ⟨z,hz⟩ := restricted_impression_nonempty ψ A H θ ha hp hh hsmall (hP hθ) hphys
    refine ⟨z, ?_, mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hθ,hz⟩⟩⟩
    rw [hEq]
    exact mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hP hθ,hz⟩⟩
  have hmeetV : (E ∩ V).Nonempty := by
    obtain ⟨θ,hθ⟩ := hqn
    obtain ⟨z,hz⟩ := restricted_impression_nonempty ψ A H θ ha hp hh hsmall (hQ hθ) hphys
    refine ⟨z, ?_, mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hθ,hz⟩⟩⟩
    rw [hEq]
    exact mem_iUnion.mpr ⟨θ, mem_iUnion.mpr ⟨hQ hθ,hz⟩⟩
  have hconnE : IsPreconnected E := hconn
  obtain ⟨z, _, hzU, hzV⟩ := (isPreconnected_closed_iff.mp hconnE)
    U V hu hv hUV hmeetU hmeetV
  obtain ⟨θ,hθ⟩ := mem_iUnion.mp hzU
  obtain ⟨hθP,hzθ⟩ := mem_iUnion.mp hθ
  obtain ⟨η,hη⟩ := mem_iUnion.mp hzV
  obtain ⟨hηQ,hzη⟩ := mem_iUnion.mp hη
  exact ⟨θ,hθP,η,hηQ,z,hzθ,hzη⟩

/-- Infinite angular rank need not yield a finite exact overlap chain.
At every positive angular tolerance there is, however, a finite chain
of exact physical contacts or short angular steps. -/
theorem angular_contact_chain (ψ : X × ℝ → Y) (A : ℕ → Set X)
    (H : ℕ → ℝ) (hc : ∀ n, IsCompact (A n)) (ha : Antitone A)
    (hp : ∀ n, 0 < H n) (hh : Antitone H)
    (hsmall : ∀ ε > 0, ∃ n, H n < ε)
    (hphys : IsCompact (closure (ψ '' trace (A 0) (H 0))))
    (hconn : IsPreconnected (⋂ n, closure (ψ '' trace (A n) (H n))))
    (ε : ℝ) (he : 0 < ε) (a b : X)
    (haL : a ∈ ⋂ n, A n) (hbL : b ∈ ⋂ n, A n) :
    Relation.ReflTransGen (fun x y =>
      x ∈ (⋂ n, A n) ∧ y ∈ (⋂ n, A n) ∧
      (dist x y < ε ∨
        (restrictedImpression ψ A H x ∩ restrictedImpression ψ A H y).Nonempty)) a b := by
  let L := ⋂ n, A n
  let R : X → X → Prop := fun x y => x ∈ L ∧ y ∈ L ∧
    (dist x y < ε ∨
      (restrictedImpression ψ A H x ∩ restrictedImpression ψ A H y).Nonempty)
  change Relation.ReflTransGen R a b
  by_contra hn
  let P : Set X := {x | x ∈ L ∧ Relation.ReflTransGen R a x}
  let Q : Set X := L \ P
  have hLclosed : IsClosed L := isClosed_iInter (fun n => (hc n).isClosed)
  have hLc : IsCompact L := (hc 0).of_isClosed_subset hLclosed
    (fun _ hx => mem_iInter.mp hx 0)
  have hPsub : P ⊆ L := fun _ hx => hx.1
  have hQsub : Q ⊆ L := fun _ hx => hx.1
  have hPclosed : IsClosed P := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxL : x ∈ L := closure_minimal hPsub hLclosed hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx ε he
    have hstep : R y x := ⟨hy.1, hxL, Or.inl (by rwa [dist_comm y x])⟩
    exact ⟨hxL, hy.2.tail hstep⟩
  have hQclosed : IsClosed Q := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxL : x ∈ L := closure_minimal hQsub hLclosed hx
    refine ⟨hxL, ?_⟩
    intro hxP
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx ε he
    have hstep : R x y := ⟨hxL, hy.1, Or.inl hxy⟩
    exact hy.2 ⟨hy.1, hxP.2.tail hstep⟩
  have hPc : IsCompact P := hLc.of_isClosed_subset hPclosed hPsub
  have hQc : IsCompact Q := hLc.of_isClosed_subset hQclosed hQsub
  have hcover : L ⊆ P ∪ Q := by
    intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr ⟨hx,hxP⟩
  have hpn : P.Nonempty := ⟨a,haL,Relation.ReflTransGen.refl⟩
  have hqn : Q.Nonempty := ⟨b,hbL,fun hb => hn hb.2⟩
  obtain ⟨θ,hθ,η,hη,hcontact⟩ := compact_partition_contact
    ψ A H hc ha hp hh hsmall hphys hconn P Q hPc hQc hPsub hQsub hcover hpn hqn
  have hstep : R θ η := ⟨hθ.1,hη.1,Or.inr hcontact⟩
  exact hη.2 ⟨hη.1,hθ.2.tail hstep⟩

end CompactPrimeEndCorrespondence
