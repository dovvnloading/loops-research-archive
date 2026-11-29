import NativeAtomQuotient

/-!
# Canonical interval coordinate and physical gate test

On the real spine of the source-defined 3/9 decoration example, the
complete compact atom inventory determines a continuous gap-integral
coordinate. Its fibers are exactly the fixed inventory partition, so
the tree realization is constructed rather than quantified over.
-/

namespace LoopsNativeIntervalAtomQuotient

open Set Function Topology MeasureTheory
open LoopsNativeAtomQuotient

noncomputable section

def gapWeight (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if S.Nonempty then Metric.infDist x S else 1

theorem gapWeight_continuous (S : Set ℝ) : Continuous (gapWeight S) := by
  classical
  by_cases h : S.Nonempty
  · simpa [gapWeight,h] using (Metric.continuous_infDist_pt S)
  · simpa [gapWeight,h] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))

theorem gapWeight_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ gapWeight S x := by
  classical
  by_cases h : S.Nonempty <;> simp [gapWeight,h,Metric.infDist_nonneg]

theorem gapWeight_zero_iff (S : Set ℝ) (hS : IsClosed S) (x : ℝ) :
    gapWeight S x = 0 ↔ x ∈ S := by
  classical
  by_cases h : S.Nonempty
  · simpa [gapWeight,h] using (hS.mem_iff_infDist_zero h (x := x)).symm
  · have hn : x ∉ S := fun hx => h ⟨x,hx⟩
    simp [gapWeight,h,hn]

/-- This is determined by the physical gap set, including when the
inventory is empty. No candidate tree coordinate is an input. -/
def gapCoordinate (S : Set ℝ) (l x : ℝ) : ℝ :=
  ∫ t in l..x, gapWeight S t

theorem gapCoordinate_continuous (S : Set ℝ) (l : ℝ) :
    Continuous (gapCoordinate S l) :=
  intervalIntegral.continuous_primitive
    (fun a b => (gapWeight_continuous S).intervalIntegrable a b) l

theorem gapCoordinate_mono (S : Set ℝ) (l : ℝ) :
    Monotone (gapCoordinate S l) := by
  intro x y hxy
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((gapWeight_continuous S).intervalIntegrable (μ := volume) l x)
    ((gapWeight_continuous S).intervalIntegrable (μ := volume) x y)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy
    (gapWeight_nonneg S)
  change gapCoordinate S l x ≤ gapCoordinate S l y
  unfold gapCoordinate
  linarith

/-- A nontrivial subinterval is collapsed if and only if it lies
entirely in the actual compact inventory. This is the exact physical
collision test, not an assumed monotonicity of an unknown quotient. -/
theorem gapCoordinate_eq_iff (S : Set ℝ) (hS : IsClosed S) (l x y : ℝ)
    (hxy : x ≤ y) :
    gapCoordinate S l x = gapCoordinate S l y ↔
      x = y ∨ Icc x y ⊆ S := by
  have he : gapCoordinate S l x + (∫ t in x..y, gapWeight S t) =
      gapCoordinate S l y :=
    intervalIntegral.integral_add_adjacent_intervals
      ((gapWeight_continuous S).intervalIntegrable l x)
      ((gapWeight_continuous S).intervalIntegrable x y)
  constructor
  · intro h
    by_cases h' : x = y
    · exact Or.inl h'
    · right
      intro t ht
      by_contra hn
      have hp : 0 < gapWeight S t :=
        lt_of_le_of_ne (gapWeight_nonneg S t)
          (Ne.symm (fun hz => hn ((gapWeight_zero_iff S hS t).1 hz)))
      have hi : 0 < ∫ s in x..y, gapWeight S s :=
        intervalIntegral.integral_pos (lt_of_le_of_ne hxy h')
          (gapWeight_continuous S).continuousOn
          (fun u _ => gapWeight_nonneg S u) ⟨t,ht,hp⟩
      linarith
  · rintro (rfl | hsub)
    · rfl
    · have hz : (∫ t in x..y, gapWeight S t) = 0 := by
        calc
          (∫ t in x..y, gapWeight S t) = ∫ _ in x..y, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hxy] at ht
            exact (gapWeight_zero_iff S hS t).2 (hsub ht)
          _ = 0 := intervalIntegral.integral_zero
      linarith

section Interval

variable {l r : ℝ}

def realInventory (U : Set (Icc l r)) : Set ℝ :=
  (Subtype.val : Icc l r → ℝ) '' U

theorem realInventory_closed (U : Set (Icc l r)) (hU : IsCompact U) :
    IsClosed (realInventory U) :=
  (hU.image continuous_subtype_val).isClosed

theorem interval_atomRel_iff (U : Set (Icc l r)) (x y : Icc l r)
    (hxy : x.val ≤ y.val) :
    AtomRel U x y ↔ x = y ∨ Icc x.val y.val ⊆ realInventory U := by
  constructor
  · rintro (h | ⟨hx,hy,he⟩)
    · exact Or.inl h
    · right
      let f : U → ℝ := fun z => z.val.val
      have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
      have hc : IsPreconnected (f '' connectedComponent (⟨x,hx⟩ : U)) :=
        isPreconnected_connectedComponent.image _ hf.continuousOn
      have hyc : (⟨y,hy⟩ : U) ∈ connectedComponent (⟨x,hx⟩ : U) :=
        ConnectedComponents.coe_eq_coe'.mp he.symm
      have hI : Icc x.val y.val ⊆ f '' connectedComponent (⟨x,hx⟩ : U) :=
        hc.Icc_subset ⟨⟨x,hx⟩,mem_connectedComponent,rfl⟩ ⟨⟨y,hy⟩,hyc,rfl⟩
      intro t ht
      obtain ⟨z,_,rfl⟩ := hI ht
      exact ⟨z.val,z.property,rfl⟩
  · rintro (h | hI)
    · exact Or.inl h
    · let j : Icc x.val y.val → Icc l r := fun z =>
        ⟨z.val,⟨x.property.1.trans z.property.1,z.property.2.trans y.property.2⟩⟩
      have hj : Continuous j := continuous_subtype_val.subtype_mk _
      letI : PreconnectedSpace (Icc x.val y.val) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have hconn : IsPreconnected (range j) := isPreconnected_range hj
      have hxj : x ∈ range j := ⟨⟨x.val,le_rfl,hxy⟩,rfl⟩
      have hyj : y ∈ range j := ⟨⟨y.val,hxy,le_rfl⟩,rfl⟩
      have hsub : range j ⊆ U := by
        rintro _ ⟨z,rfl⟩
        obtain ⟨u,hu,he⟩ := hI z.property
        have he' : u = j z := Subtype.ext he
        rwa [he'] at hu
      have hxU := hsub hxj
      have hmem := hconn.subset_connectedComponentIn hxj hsub hyj
      have hp : atomProjection U y = atomProjection U x := by
        change y ∈ atomProjection U ⁻¹' {atomProjection U x}
        rw [atomProjection_fiber_inside U x hxU]
        exact hmem
      exact (atomProjection_eq_iff U x y).mp hp.symm

theorem interval_coordinate_exact (U : Set (Icc l r)) (hU : IsCompact U)
    (x y : Icc l r) :
    gapCoordinate (realInventory U) l x.val = gapCoordinate (realInventory U) l y.val ↔
      atomProjection U x = atomProjection U y := by
  have hc := realInventory_closed U hU
  have hordered (a b : Icc l r) (hab : a.val ≤ b.val) :
      gapCoordinate (realInventory U) l a.val = gapCoordinate (realInventory U) l b.val ↔
        atomProjection U a = atomProjection U b := by
    rw [gapCoordinate_eq_iff _ hc _ _ _ hab,atomProjection_eq_iff,
      interval_atomRel_iff U a b hab]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr h
  rcases le_total x.val y.val with h | h
  · exact hordered x y h
  · exact ⟨fun h' => ((hordered y x h).1 h'.symm).symm,
      fun h' => ((hordered y x h).2 h'.symm).symm⟩

def intervalTarget (U : Set (Icc l r)) : Set ℝ :=
  Icc (gapCoordinate (realInventory U) l l) (gapCoordinate (realInventory U) l r)

def intervalCoordinate (U : Set (Icc l r)) (x : Icc l r) : intervalTarget U :=
  ⟨gapCoordinate (realInventory U) l x.val,
    ⟨gapCoordinate_mono _ _ x.property.1,gapCoordinate_mono _ _ x.property.2⟩⟩

theorem intervalCoordinate_continuous (U : Set (Icc l r)) :
    Continuous (intervalCoordinate U) :=
  ((gapCoordinate_continuous _ _).comp continuous_subtype_val).subtype_mk _

theorem intervalCoordinate_surjective (U : Set (Icc l r)) (hlr : l ≤ r) :
    Surjective (intervalCoordinate U) := by
  let f := gapCoordinate (realInventory U) l
  have hconn : IsPreconnected (f '' Icc l r) :=
    isPreconnected_Icc.image _ (gapCoordinate_continuous _ _).continuousOn
  have hcover : Icc (f l) (f r) ⊆ f '' Icc l r :=
    hconn.Icc_subset ⟨l,⟨le_rfl,hlr⟩,rfl⟩ ⟨r,⟨hlr,le_rfl⟩,rfl⟩
  intro t
  obtain ⟨z,hz,hzt⟩ := hcover t.property
  exact ⟨⟨z,hz⟩,Subtype.ext hzt⟩

/-- The fixed inventory quotient is an actual compact interval.
The homeomorphism is constructed from the gap integral, not chosen
as an additional geometric hypothesis. -/
theorem fixed_interval_quotient (U : Set (Icc l r)) (hU : IsCompact U)
    (hlr : l ≤ r) :
    ∃ e : AtomQuotient U ≃ₜ intervalTarget U,
      ∀ x, e (atomProjection U x) = intervalCoordinate U x := by
  let f : AtomQuotient U → intervalTarget U := Quotient.lift (intervalCoordinate U)
    (by
      intro x y h
      exact Subtype.ext ((interval_coordinate_exact U hU x y).2
        ((atomProjection_eq_iff U x y).2 h)))
  have hf : Continuous f := (intervalCoordinate_continuous U).quotient_lift _
  have hbij : Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := atomProjection_surjective U a
      obtain ⟨y,rfl⟩ := atomProjection_surjective U b
      apply (interval_coordinate_exact U hU x y).1
      exact congrArg Subtype.val hab
    · intro t
      obtain ⟨x,rfl⟩ := intervalCoordinate_surjective U hlr t
      exact ⟨atomProjection U x,rfl⟩
  letI : CompactSpace (Icc l r) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (AtomQuotient U) := atomQuotient_compact U
  let e := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  exact ⟨e,fun _ => rfl⟩

/-- Nondegeneracy comes from a physical gap, not a presumed two-label
factor or a prescribed target edge. -/
theorem fixed_interval_nontrivial (U : Set (Icc l r)) (hU : IsCompact U)
    (hlr : l < r) (hgap : ∃ z ∈ Icc l r, z ∉ realInventory U) :
    gapCoordinate (realInventory U) l l < gapCoordinate (realInventory U) l r := by
  apply lt_of_le_of_ne (gapCoordinate_mono _ _ hlr.le)
  intro he
  rcases (gapCoordinate_eq_iff _ (realInventory_closed U hU) l l r hlr.le).1 he with h | h
  · exact hlr.ne h
  · obtain ⟨z,hz,hn⟩ := hgap
    exact hn (h hz)

/-- For a finite declared root gate list, its source landing and
ordered side determine the flag signature; there is no chosen
quotient observation. The test below is a literal interval test on
the physical inventory. Endpoint side validity is separate. -/
def gateSignature {G : Type*} (U : Set (Icc l r))
    (land : G → Icc l r) (side : G → Bool) (g : G) :
    AtomQuotient U × Bool :=
  (atomProjection U (land g),side g)

theorem fixed_gate_signature_iff {G : Type*} (U : Set (Icc l r))
    (land : G → Icc l r) (side : G → Bool) :
    Injective (gateSignature U land side) ↔
      ∀ g h : G, (land g).val ≤ (land h).val → side g = side h →
        (land g = land h ∨ Icc (land g).val (land h).val ⊆ realInventory U) →
        g = h := by
  constructor
  · intro hi g h hle hs hf
    apply hi
    exact Prod.ext ((atomProjection_eq_iff U _ _).2
      ((interval_atomRel_iff U _ _ hle).2 hf)) hs
  · intro hc g h he
    have hp : atomProjection U (land g) = atomProjection U (land h) :=
      congrArg Prod.fst he
    have hs : side g = side h := congrArg Prod.snd he
    rcases le_total (land g).val (land h).val with hle | hle
    · exact hc g h hle hs
        ((interval_atomRel_iff U _ _ hle).1 ((atomProjection_eq_iff U _ _).1 hp))
    · exact (hc h g hle hs.symm
        ((interval_atomRel_iff U _ _ hle).1 ((atomProjection_eq_iff U _ _).1 hp.symm))).symm

end Interval
end
end LoopsNativeIntervalAtomQuotient
