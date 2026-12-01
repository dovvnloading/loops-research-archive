import StationaryDisconnectedRootOnly

/-!
# Open covering marks and the stationary missed-contact residual

The two supports are distinguished: the impression of a specified
endpoint, and the union of impressions over an entire lifted ideal
interval. A separate anchor in the latter, not in the supplied path,
is sufficient. No arbitrary combinatorial label is identified with
that interval.
-/

namespace LoopsStationaryMissedContact

open Set Function
open LoopsStationaryMonotoneGeometry
open LoopsStationaryProperParentSelection
open LoopsStationaryRelativeCutpoint

section Sector

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- An open limb sector cannot contain an interior singleton gate.
The two closed sides of an extra gate cut, together with noncollapse
of open ideal intervals, would disconnect the actual punctured carrier.
The geometric cut and noncollapse inputs do not assume limb support
away from the gate. -/
theorem open_limb_sector_support (T D : Set X) (a : X)
    (B : Set A) (Imp : A → Set X)
    (hconn : IsPreconnected (T ∩ D))
    (hclosedsector : ∀ e ∈ B, Imp e ⊆ T ∩ (D ∪ {a}))
    (hsingle : ∀ e ∈ B, a ∈ Imp e → Imp e = {a})
    (hnocollapse : ∀ U : Set A, IsOpen U → U.Nonempty → U ⊆ B →
      ∃ e ∈ U, ∃ x ∈ Imp e, x ≠ a)
    (hcut : ∀ e ∈ B, Imp e = {a} →
      ∃ V W : Set X, IsClosed V ∧ IsClosed W ∧ T ∩ D ⊆ V ∪ W ∧
        (∀ x ∈ T ∩ D, x ∈ V → x ∈ W → False) ∧
        ∃ U R : Set A, IsOpen U ∧ U.Nonempty ∧ U ⊆ B ∧
          IsOpen R ∧ R.Nonempty ∧ R ⊆ B ∧
          (∀ e ∈ U, Imp e ⊆ V) ∧ (∀ e ∈ R, Imp e ⊆ W)) :
    ∀ e ∈ B, Imp e ⊆ D := by
  have hnonGate (e : A) (he : e ∈ B) (x : X) (hx : x ∈ Imp e)
      (hne : x ≠ a) : x ∈ T ∩ D := by
    have h := hclosedsector e he hx
    rcases h.2 with hd | ha
    · exact ⟨h.1, hd⟩
    · exact (hne (mem_singleton_iff.mp ha)).elim
  intro e he x hx
  have ha : a ∉ Imp e := by
    intro hae
    obtain ⟨V, W, hVc, hWc, hcov, hsep, U, R, hUo, hUne, hUB,
      hRo, hRne, hRB, hU, hR⟩ := hcut e he (hsingle e he hae)
    obtain ⟨u, hu, y, hy, hyne⟩ := hnocollapse U hUo hUne hUB
    obtain ⟨v, hv, z, hz, hzne⟩ := hnocollapse R hRo hRne hRB
    have hyTD := hnonGate u (hUB hu) y hy hyne
    have hzTD := hnonGate v (hRB hv) z hz hzne
    obtain ⟨w, hw, hwV, hwW⟩ :=
      (isPreconnected_closed_iff.mp hconn) V W hVc hWc hcov
        ⟨y, hyTD, hU u hu hy⟩ ⟨z, hzTD, hR v hv hz⟩
    exact hsep w hw hwV hwW
  have hne : x ≠ a := by
    intro h
    exact ha (h ▸ hx)
  exact (hnonGate e he x hx hne).2

/-- Once a relative impression meets an actual open limb, the
singleton-gate theorem and connectedness put the whole impression in
that limb. This is a test on the full prime-end impression, not on
the supplied path's smaller footprint. -/
theorem relative_impression_limb_support (C D : Set X) (a d : X)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hc : IsPreconnected C) (hs : a ∈ C → C = {a})
    (hcontact : (C ∩ D).Nonempty) :
    C ⊆ D := by
  obtain ⟨x, hxC, hxD⟩ := hcontact
  have hxa : x ≠ a := by
    intro he
    have hx := connectedComponentIn_subset ({a} : Set X)ᶜ d (hD ▸ hxD)
    exact hx (mem_singleton_iff.mpr he)
  have ha : a ∉ C := by
    intro ha
    exact hxa (mem_singleton_iff.mp ((hs ha) ▸ hxC))
  have heq : connectedComponentIn ({a} : Set X)ᶜ x = D :=
    (connectedComponentIn_eq (hD ▸ hxD)).symm.trans hD.symm
  rw [← heq]
  apply hc.subset_connectedComponentIn hxC
  intro y hy
  exact fun hya => ha ((mem_singleton_iff.mp hya) ▸ hy)

end Sector

section Lift

variable {X A G : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace G]

/-- The support of a whole connected lifted ideal interval is
preconnected, even when its individual impressions are not points.
The graph projection is the closed surjection with connected fibers;
the physical coordinate is continuous. -/
theorem marked_interval_support_preconnected
    (p : G → A) (z : G → X) (B : Set A)
    (hp : IsClosedMap p) (hsurj : Surjective p)
    (hf : ∀ e : A, IsPreconnected (p ⁻¹' {e}))
    (hz : Continuous z) (hB : IsPreconnected B) :
    IsPreconnected (z '' (p ⁻¹' B)) :=
  (preconnected_preimage_closed_fibers p hp hsurj hf hB).image z hz.continuousOn

/-- A selected small-Julia anchor in the entire lifted interval,
independent of the endpoint under investigation, fixes every parent
limb of its support. Only terminal support and the actual canonical
small-Julia parent identities are needed. -/
theorem marked_interval_all_parent_support
    (p : G → A) (z : G → X) (B : Set A)
    (hp : IsClosedMap p) (hsurj : Surjective p)
    (hf : ∀ e : A, IsPreconnected (p ⁻¹' {e}))
    (hz : Continuous z) (hB : IsPreconnected B)
    (F : X → X) (D : Set X) (Q : ℕ → Set X) (a d : X) (n : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hQ : ∀ j ≤ n, Q j ⊆ D)
    (hQparent : ∀ j < n, F '' Q (j+1) = Q j)
    (hterminal : ∀ g : G, p g ∈ B → (F^[n]) (z g) ∈ D)
    (g0 : G) (hg0 : p g0 ∈ B) (hanchor : z g0 ∈ Q n) :
    ∀ k ≤ n, ∀ g : G, p g ∈ B → (F^[k]) (z g) ∈ D := by
  have haD : a ∉ D := by
    intro ha
    have hh := connectedComponentIn_subset ({a} : Set X)ᶜ d (hD ▸ ha)
    exact hh (mem_singleton a)
  have hfixiter (m : ℕ) : (F^[m]) a = a := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hanchorOrbit : ∀ k ≤ n, (F^[k]) (z g0) ∈ Q (n-k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hanchor
    | succ k ih =>
      intro hk
      have he : n-k = (n-(k+1))+1 := by omega
      have hmem := ih (by omega)
      rw [he] at hmem
      rw [Function.iterate_succ_apply', ← hQparent (n-(k+1)) (by omega)]
      exact ⟨_, hmem, rfl⟩
  let C : Set X := z '' (p ⁻¹' B)
  have hC : IsPreconnected C := marked_interval_support_preconnected
    p z B hp hsurj hf hz hB
  intro k hk g hg
  let R : Set X := (F^[k]) '' C
  have hR : IsPreconnected R := hC.image _ (hF.iterate k).continuousOn
  have hbase : (F^[k]) (z g0) ∈ R :=
    ⟨z g0, ⟨g0, hg0, rfl⟩, rfl⟩
  have hbaseD : (F^[k]) (z g0) ∈ D :=
    hQ (n-k) (by omega) (hanchorOrbit k hk)
  have hRavoid : R ⊆ ({a} : Set X)ᶜ := by
    rintro x ⟨w, ⟨u, hu, rfl⟩, rfl⟩ hx
    have he : (F^[k]) (z u) = a := mem_singleton_iff.mp hx
    have hfactor : (F^[n]) (z u) = (F^[n-k]) ((F^[k]) (z u)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    have hgate := hterminal u hu
    rw [hfactor, he, hfixiter] at hgate
    exact haD hgate
  have heq : connectedComponentIn ({a} : Set X)ᶜ ((F^[k]) (z g0)) = D :=
    (connectedComponentIn_eq (hD ▸ hbaseD)).symm.trans hD.symm
  have hRD : R ⊆ D := by
    rw [← heq]
    exact hR.subset_connectedComponentIn hbase hRavoid
  exact hRD ⟨z g, ⟨g, hg, rfl⟩, rfl⟩

/-- Terminal support can be derived from covariance into the root
prime-end graph and the root open-limb mark, rather than assumed for
the source lift. In particular the smaller path impression need
not itself contain a prescribed root anchor. -/
theorem root_mark_covariance_support
    {A0 : Type*} (p : G → A) (z : G → X) (B : Set A)
    (c : A → A0) (Imp0 : A0 → Set X)
    (F : X → X) (D : Set X) (a d : X) (n : ℕ)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hconn : ∀ t : A0, IsPreconnected (Imp0 t))
    (hsingle : ∀ t : A0, a ∈ Imp0 t → Imp0 t = {a})
    (hrootmark : ∀ t ∈ B, (Imp0 (c t) ∩ D).Nonempty)
    (hcov : ∀ g : G, (F^[n]) (z g) ∈ Imp0 (c (p g))) :
    ∀ g : G, p g ∈ B → (F^[n]) (z g) ∈ D := by
  intro g hg
  exact relative_impression_limb_support (Imp0 (c (p g))) D a d hD
    (hconn _) (hsingle _) (hrootmark _ hg) (hcov g)

/-- There is at most one point over a root value with its entire
finite orbit in the critical limb. This uses the genuine one-step
critical inverse uniqueness, not an inverse of a symbolic word. -/
theorem critical_orbit_unique (F : X → X) (D : Set X)
    (hinj : InjOn F (D ∩ F ⁻¹' D)) (n : ℕ) (x y : X)
    (hx : ∀ k ≤ n, (F^[k]) x ∈ D)
    (hy : ∀ k ≤ n, (F^[k]) y ∈ D)
    (he : (F^[n]) x = (F^[n]) y) :
    x = y := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    have hxD : (F^[n]) x ∈ D ∩ F ⁻¹' D := by
      refine ⟨hx n (by omega), ?_⟩
      change F ((F^[n]) x) ∈ D
      rw [← Function.iterate_succ_apply' F n x]
      exact hx (n+1) (by omega)
    have hyD : (F^[n]) y ∈ D ∩ F ⁻¹' D := by
      refine ⟨hy n (by omega), ?_⟩
      change F ((F^[n]) y) ∈ D
      rw [← Function.iterate_succ_apply' F n y]
      exact hy (n+1) (by omega)
    rw [Function.iterate_succ_apply' F n x, Function.iterate_succ_apply' F n y] at he
    exact ih (fun k hk => hx k (by omega))
      (fun k hk => hy k (by omega)) (hinj hxD hyD he)

/-- Two distinct lifted intervals cannot both carry a central
predecessor anchor. Compare their ends over one regular singleton
root end. Their physical landings must agree by critical inverse
uniqueness, whereas local covering separation makes the two ends
distinct. The regular-end data are from the actual covering. -/
theorem two_anchored_lifts_not_disjoint
    (p : G → A) (z : G → X) (B C : Set A)
    (hp : IsClosedMap p) (hsurj : Surjective p)
    (hf : ∀ t : A, IsPreconnected (p ⁻¹' {t}))
    (hz : Continuous z) (hB : IsPreconnected B) (hC : IsPreconnected C)
    (F : X → X) (D : Set X) (Q : ℕ → Set X) (a d : X) (n : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hinj : InjOn F (D ∩ F ⁻¹' D))
    (hQ : ∀ j ≤ n, Q j ⊆ D)
    (hQparent : ∀ j < n, F '' Q (j+1) = Q j)
    (htB : ∀ g : G, p g ∈ B → (F^[n]) (z g) ∈ D)
    (htC : ∀ g : G, p g ∈ C → (F^[n]) (z g) ∈ D)
    (gB gC : G) (hgB : p gB ∈ B) (hgC : p gC ∈ C)
    (hqB : z gB ∈ Q n) (hqC : z gC ∈ Q n)
    (rB rC : G) (hrB : p rB ∈ B) (hrC : p rC ∈ C)
    (hroot : (F^[n]) (z rB) = (F^[n]) (z rC))
    (hregular : z rB = z rC → p rB = p rC) :
    ¬ Disjoint B C := by
  have hb := marked_interval_all_parent_support p z B hp hsurj hf hz hB
    F D Q a d n hF hfix hD hQ hQparent htB gB hgB hqB
  have hc := marked_interval_all_parent_support p z C hp hsurj hf hz hC
    F D Q a d n hF hfix hD hQ hQparent htC gC hgC hqC
  have he := critical_orbit_unique F D hinj n (z rB) (z rC)
    (fun k hk => hb k hk rB hrB) (fun k hk => hc k hk rC hrC) hroot
  intro hd
  exact (Set.disjoint_left.mp hd) hrB ((hregular he).symm ▸ hrC)

end Lift

section Restriction

variable {X A G : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace G]
    {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- Transfer whole-mark support to the actual mixed-projection
footprints. The only endpoint-specific mark input is membership of its
actual ideal end in the interval, plus containment of its cluster set
in that end's impression graph. The anchor is a separate graph point. -/
theorem marked_lift_no_missed_contact
    (p : G → A) (z : G → X) (B : Set A) (endPoint : A)
    (hp : IsClosedMap p) (hsurj : Surjective p)
    (hf : ∀ t : A, IsPreconnected (p ⁻¹' {t}))
    (hz : Continuous z) (hB : IsPreconnected B) (hend : endPoint ∈ B)
    (F : X → X) (D T : Set X) (Q : ℕ → Set X) (a d : X) (n : ℕ)
    (hF : Continuous F) (hfix : F a = a)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hQ : ∀ j ≤ n, Q j ⊆ D)
    (hQparent : ∀ j < n, F '' Q (j+1) = Q j)
    (hterminal : ∀ g : G, p g ∈ B → (F^[n]) (z g) ∈ D)
    (g0 : G) (hg0 : p g0 ∈ B) (hanchor : z g0 ∈ Q n)
    (i : X → Z) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ n, Continuous (M k))
    (hproper : IsProperMap (M n))
    (hK : (M n) ⁻¹' range i = K)
    (hgraph : ∀ (v : K) k, k ≤ n → M k v = i ((F^[k]) (e v)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M n '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M n) S ⊆ i '' T)
    (hfoot : ∀ v : K, (v : Y) ∈ ⋂ m, closure (S m) →
      ∃ g : G, p g = endPoint ∧ z g = e v) :
    (∀ k ≤ n, (endpointFootprint (M k) S).Nonempty ∧
      endpointFootprint (M k) S ⊆ i '' D) ∧
      ¬ MissedContact i M S D n := by
  obtain ⟨hneE, _, hcov⟩ :=
    proper_tail_covariance (M n) S (hM n le_rfl) hproper hcompact hnest hne hconn
  let E : Set Y := ⋂ m, closure (S m)
  have hEK : E ⊆ K := by
    intro v hv
    have hm : M n v ∈ endpointFootprint (M n) S := by
      rw [← hcov (M n) (hM n le_rfl)]
      exact ⟨v, hv, rfl⟩
    rw [← hK]
    obtain ⟨x, _, hx⟩ := hinner hm
    exact ⟨x, hx⟩
  have hs := marked_interval_all_parent_support p z B hp hsurj hf hz hB
    F D Q a d n hF hfix hD hQ hQparent hterminal g0 hg0 hanchor
  have hall : ∀ k ≤ n, (endpointFootprint (M k) S).Nonempty ∧
      endpointFootprint (M k) S ⊆ i '' D := by
    intro k hk
    rw [← hcov (M k) (hM k hk)]
    refine ⟨hneE.image _, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨g, hg, hgz⟩ := hfoot ⟨v, hEK hv⟩ hv
    have hgB : p g ∈ B := hg.symm ▸ hend
    refine ⟨(F^[k]) (e ⟨v, hEK hv⟩), ?_, ?_⟩
    · rw [← hgz]
      exact hs k hk g hgB
    · exact (hgraph ⟨v, hEK hv⟩ k hk).symm
  refine ⟨hall, ?_⟩
  rintro ⟨k, hk, hmiss⟩
  obtain ⟨hN, hsub⟩ := hall k hk
  obtain ⟨w, hw⟩ := hN
  exact hmiss ⟨w, hw, hsub hw⟩

/-- In the ledger's positive-depth conclusion, a missed contact is
impossible. Thus there is no nonempty successful missed-contact
subclass; the remaining native label question is an emptiness question. -/
theorem selection_excludes_missed_contact
    (F : X → X) (D : Set X) (L : ℕ → Set X)
    (i : X → Z) (hi : Injective i) (M : ℕ → Y → Z)
    (S : ℕ → Set Y) (n : ℕ) (hn : 0 < n)
    (hLD : ∀ j ≤ n, L j ⊆ D)
    (hLmap : F '' L 1 ⊆ L 0)
    (hsel : ProperParentSelection F i M S L n) :
    ¬ MissedContact i M S D n := by
  obtain ⟨hentries, x, hx⟩ := hsel
  rintro ⟨k, hk, hmiss⟩
  by_cases he : k = n
  · subst k
    obtain ⟨u, hu, heu⟩ := (hentries 1 (by omega) (by omega)).1 (hx 1 (by omega))
    have hxL : (F^[n-1]) x ∈ L 1 := (hi heu) ▸ hu
    have hfL : F ((F^[n-1]) x) ∈ L 0 := hLmap ⟨_, hxL, rfl⟩
    have hiter : (F^[n]) x = F ((F^[n-1]) x) := by
      calc
        (F^[n]) x = (F^[n-1+1]) x := congrArg (fun j : ℕ => (F^[j]) x) (by omega)
        _ = F ((F^[n-1]) x) := Function.iterate_succ_apply' F (n-1) x
    have hL : (F^[n]) x ∈ L 0 := hiter.symm ▸ hfL
    exact hmiss ⟨i ((F^[n]) x), by simpa using hx 0 (Nat.zero_le n),
      ⟨_, hLD 0 (Nat.zero_le n) hL, rfl⟩⟩
  · let j := n-k
    have hj : 0 < j := by dsimp [j]; omega
    have hjn : j ≤ n := by dsimp [j]; omega
    have hidx : n-j = k := by dsimp [j]; omega
    have hw := hx j hjn
    have hsub := (hentries j hj hjn).1
    have hd := (image_mono (hLD j hjn) : i '' L j ⊆ i '' D) (hsub hw)
    rw [hidx] at hw hd
    exact hmiss ⟨_, hw, hd⟩

end Restriction

section RealSlit

variable {X A : Type*} [TopologicalSpace X]
    {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- Depth one in the physical real slit. The chart is on the filled
set and r parametrizes the real segment. The mark is the geometric
central Q₁ immersion pullback on the actual source ideal circle.
Its support includes the attached contour; no endpoint contact
or selected-component conclusion is a case hypothesis. -/
def RealSlitCentralMarkCase
    (F : X → X) (a d : X) (Imp : A → Set X)
    (mark : Set A) (endPoint : A) (n : ℕ) : Prop :=
  n = 1 ∧ endPoint ∈ mark ∧
    ∃ (s t R alpha : ℝ) (coord : X → ℂ) (r : ℝ → X),
      0 ≤ R ∧ 0 ≤ t ∧ t ≤ s ∧ s ≤ 2 ∧ -R ≤ t^2 - s ∧
      alpha < -R ∧ Injective coord ∧ coord a = (alpha : ℂ) ∧
      ContinuousOn r (Icc (-R) s) ∧
      (∀ u ∈ Icc (-R) s, coord (r u) = (u : ℂ)) ∧ r 0 = d ∧
      (∀ x : X, coord (F x) = (coord x)^2 - (s : ℂ)) ∧
      (∀ theta ∈ mark, ∀ x ∈ Imp theta,
        ∃ u ∈ Icc t s, coord x = (u : ℂ))

/-- Both physical parent values of the whole central mark belong to
the actual critical limb. This includes the attached slit where the
immersion is improper as a path in the old tree complement. -/
theorem real_slit_central_mark_support
    (F : X → X) (D : Set X) (a d : X)
    (Imp : A → Set X) (mark : Set A) (endPoint : A) (n : ℕ)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (hcase : RealSlitCentralMarkCase F a d Imp mark endPoint n) :
    ∀ x ∈ Imp endPoint, x ∈ D ∧ F x ∈ D := by
  rcases hcase with ⟨_, hm, s, t, R, alpha, coord, r, hR, ht, hts,
    hs, hlow, halpha, hci, haCoord, hrcont, hrcoord, hr0, hFcoord, hmark⟩
  have hs0 : 0 ≤ s := ht.trans hts
  have hzero : (0 : ℝ) ∈ Icc (-R) s := ⟨by linarith, hs0⟩
  have hbase : d ∈ r '' Icc (-R) s := ⟨0, hzero, hr0⟩
  have havoid : r '' Icc (-R) s ⊆ ({a} : Set X)ᶜ := by
    rintro x ⟨u, hu, rfl⟩ hx
    have hxa : r u = a := mem_singleton_iff.mp hx
    have he : (u : ℂ) = (alpha : ℂ) :=
      (hrcoord u hu).symm.trans ((congrArg coord hxa).trans haCoord)
    have heu : u = alpha := by
      simpa using congrArg Complex.re he
    exact (not_le_of_gt halpha) (heu ▸ hu.1)
  have hconn : IsPreconnected (r '' Icc (-R) s) :=
    (isPreconnected_Icc : IsPreconnected (Icc (-R) s)).image r hrcont
  have hsegD : r '' Icc (-R) s ⊆ D := by
    rw [hD]
    exact hconn.subset_connectedComponentIn hbase havoid
  intro x hx
  obtain ⟨u, hu, hxcoord⟩ := hmark endPoint hm x hx
  have hu0 : 0 ≤ u := ht.trans hu.1
  have huFull : u ∈ Icc (-R) s := ⟨by linarith, hu.2⟩
  have hxu : x = r u := hci (hxcoord.trans (hrcoord u huFull).symm)
  have htSq : t^2 ≤ u^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) (add_nonneg hu0 ht)]
  have huSq : u^2 ≤ s^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (add_nonneg hs0 hu0)]
  have hsSq : s^2 ≤ 2*s := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs)]
  have huF : u^2-s ∈ Icc (-R) s := ⟨by linarith, by linarith⟩
  have hFreal : coord (F x) = ((u^2-s : ℝ) : ℂ) := by
    rw [hFcoord, hxcoord]
    push_cast <;> rfl
  have hFu : F x = r (u^2-s) := hci (hFreal.trans (hrcoord _ huF).symm)
  constructor
  · rw [hxu]
    exact hsegD ⟨u, huFull, rfl⟩
  · rw [hFu]
    exact hsegD ⟨u^2-s, huF, rfl⟩

/-- The exact MissedContact predicate is false on the real-slit case.
Properness supplies a common nonempty endpoint limit, and the actual
mixed projections agree on the filled graph. The source impression
is that of the same specified endpoint, not of an unrelated mark. -/
theorem native_real_slit_no_missed_contact
    (F : X → X) (D T : Set X) (a d : X)
    (Imp : A → Set X) (mark : Set A) (endPoint : A) (n : ℕ)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (i : X → Z) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ n, Continuous (M k))
    (hproper : IsProperMap (M n))
    (hK : (M n) ⁻¹' range i = K)
    (hgraph : ∀ (v : K) k, k ≤ n → M k v = i ((F^[k]) (e v)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M n '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M n) S ⊆ i '' T)
    (hfoot : ∀ v : K, (v : Y) ∈ ⋂ m, closure (S m) →
      e v ∈ Imp endPoint)
    (hcase : RealSlitCentralMarkCase F a d Imp mark endPoint n) :
    ¬ MissedContact i M S D n := by
  have hn : n = 1 := hcase.1
  have hs := real_slit_central_mark_support F D a d Imp mark endPoint n hD hcase
  obtain ⟨hneE, _, hcov⟩ :=
    proper_tail_covariance (M n) S (hM n le_rfl) hproper hcompact hnest hne hconn
  let E : Set Y := ⋂ m, closure (S m)
  have hEK : E ⊆ K := by
    intro v hv
    have hm : M n v ∈ endpointFootprint (M n) S := by
      rw [← hcov (M n) (hM n le_rfl)]
      exact ⟨v, hv, rfl⟩
    rw [← hK]
    obtain ⟨x, _, hx⟩ := hinner hm
    exact ⟨x, hx⟩
  obtain ⟨v, hv⟩ := hneE
  let w : K := ⟨v, hEK hv⟩
  have hw := hs (e w) (hfoot w hv)
  rintro ⟨k, hk, hmiss⟩
  have hlim : (F^[k]) (e w) ∈ D := by
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with h | h
    · simpa [h] using hw.1
    · simpa [h] using hw.2
  apply hmiss
  refine ⟨M k v, ?_, ?_⟩
  · rw [← hcov (M k) (hM k hk)]
    exact ⟨v, hv, rfl⟩
  · exact ⟨_, hlim, (hgraph w k hk).symm⟩

/-- The complementary case retains the original predicates and
excludes the real-slit central-mark case on the domain of proper
restrictions before the missed-contact test is imposed. -/
def RealSlitComplementaryMissedSelection
    (F : X → X) (D : Set X) (a d : X)
    (Imp : A → Set X) (mark : Set A) (endPoint : A)
    (i : X → Z) (M : ℕ → Y → Z) (S : ℕ → Set Y)
    (L : ℕ → Set X) (n : ℕ) : Prop :=
  ¬ RealSlitCentralMarkCase F a d Imp mark endPoint n →
    MissedContact i M S D n → ProperParentSelection F i M S L n

/-- Exact strict-prefix missed-contact implication from the single
named complementary case. The other branch is discharged by the
real-slit exclusion theorem, without assuming an endpoint contact. -/
theorem native_missed_selection_from_real_slit_complement
    (F : X → X) (D T : Set X) (a d : X)
    (Imp : A → Set X) (mark : Set A) (endPoint : A)
    (L : ℕ → Set X) (b n : ℕ) (_hn : 0 < n) (_hH : n < b+2)
    (hD : D = connectedComponentIn ({a} : Set X)ᶜ d)
    (i : X → Z) (K : Set Y) (e : K ≃ₜ X)
    (M : ℕ → Y → Z) (hM : ∀ k ≤ n, Continuous (M k))
    (hproper : IsProperMap (M n))
    (hK : (M n) ⁻¹' range i = K)
    (hgraph : ∀ (v : K) k, k ≤ n → M k v = i ((F^[k]) (e v)))
    (S : ℕ → Set Y) (hcompact : IsCompact (closure (M n '' S 0)))
    (hnest : Antitone S) (hne : ∀ m, (S m).Nonempty)
    (hconn : ∀ m, IsPreconnected (S m))
    (hinner : endpointFootprint (M n) S ⊆ i '' T)
    (hfoot : ∀ v : K, (v : Y) ∈ ⋂ m, closure (S m) →
      e v ∈ Imp endPoint)
    (hremaining : RealSlitComplementaryMissedSelection
      F D a d Imp mark endPoint i M S L n) :
    MissedContact i M S D n → ProperParentSelection F i M S L n := by
  classical
  intro hmiss
  by_cases hcase : RealSlitCentralMarkCase F a d Imp mark endPoint n
  · exact (native_real_slit_no_missed_contact F D T a d Imp mark endPoint n
      hD i K e M hM hproper hK hgraph S hcompact hnest hne hconn
      hinner hfoot hcase hmiss).elim
  · exact hremaining hcase hmiss

end RealSlit

end LoopsStationaryMissedContact
