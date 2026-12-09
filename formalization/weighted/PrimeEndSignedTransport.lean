import PrimeEndImpressionDecomposition
import QuadraticConnectedInverseDiameter

/-!
# Signed impression transport on the lifted Böttcher cylinder

Both closed angular sides include the positive-height radial line.
The only analytic inputs are positive-height continuity, compact
initial wedge closures, and the actual quadratic coordinate equation.
No continuity at ideal height zero and no ray landing are assumed.
-/

namespace PrimeEndSignedTransport

open Set Metric PrimeEndSectorFilters PrimeEndImpressionDecomposition

/-- false = left, true = right; both include the radial line. -/
def sideWedge : Bool → ℝ → ℝ → Set (ℝ × ℝ)
  | false, θ, ε => Ioc (θ - ε) θ ×ˢ Ioo 0 ε
  | true, θ, ε => Ico θ (θ + ε) ×ˢ Ioo 0 ε

def sideImpression (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ : ℝ) : Set ℂ :=
  {z | ∀ ε > 0, z ∈ closure (ψ '' sideWedge s θ ε)}

theorem side_wedge_union (θ ε : ℝ) :
    sideWedge false θ ε ∪ sideWedge true θ ε = wedge θ ε := by
  ext p
  simp only [sideWedge, mem_union, mem_prod, mem_Ioc, mem_Ico, mem_Ioo,
    wedge, mem_setOf_eq, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor
  · rintro (⟨⟨h₁,h₂⟩,h₃,h₄⟩ | ⟨⟨h₁,h₂⟩,h₃,h₄⟩) <;>
      exact ⟨⟨by linarith, by linarith⟩,h₃,h₄⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    rcases le_total p.1 θ with h | h
    · exact Or.inl ⟨⟨by linarith,h⟩,h₃,h₄⟩
    · exact Or.inr ⟨⟨h,by linarith⟩,h₃,h₄⟩

theorem side_wedge_subset (s : Bool) (θ ε : ℝ) :
    sideWedge s θ ε ⊆ wedge θ ε := by
  rw [← side_wedge_union]
  cases s
  · exact subset_union_left
  · exact subset_union_right

theorem side_wedge_mono (s : Bool) (θ : ℝ) {ε δ : ℝ} (h : ε ≤ δ) :
    sideWedge s θ ε ⊆ sideWedge s θ δ := by
  cases s
  · intro p hp
    change (θ-ε < p.1 ∧ p.1 ≤ θ) ∧ 0 < p.2 ∧ p.2 < ε at hp
    change (θ-δ < p.1 ∧ p.1 ≤ θ) ∧ 0 < p.2 ∧ p.2 < δ
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2.1,hp.2.2.trans_le h⟩
  · intro p hp
    change (θ ≤ p.1 ∧ p.1 < θ+ε) ∧ 0 < p.2 ∧ p.2 < ε at hp
    change (θ ≤ p.1 ∧ p.1 < θ+δ) ∧ 0 < p.2 ∧ p.2 < δ
    exact ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2.1,hp.2.2.trans_le h⟩

theorem radial_mem_side_wedge (s : Bool) (θ ε h : ℝ)
    (hp : 0 < h) (hh : h < ε) : (θ,h) ∈ sideWedge s θ ε := by
  cases s
  · change (θ-ε < θ ∧ θ ≤ θ) ∧ 0 < h ∧ h < ε
    exact ⟨⟨by linarith,le_rfl⟩,hp,hh⟩
  · change (θ ≤ θ ∧ θ < θ+ε) ∧ 0 < h ∧ h < ε
    exact ⟨⟨le_rfl,by linarith⟩,hp,hh⟩

theorem side_wedge_positive (s : Bool) (θ ε : ℝ) :
    sideWedge s θ ε ⊆ {p : ℝ × ℝ | 0 < p.2} := by
  intro p hp
  exact (side_wedge_subset s θ ε hp).2.1

theorem side_wedge_preconnected (s : Bool) (θ ε : ℝ) :
    IsPreconnected (sideWedge s θ ε) := by
  cases s
  · exact isPreconnected_Ioc.prod isPreconnected_Ioo
  · exact isPreconnected_Ico.prod isPreconnected_Ioo

/-- Any positive cofinal radius sequence computes the same side impression. -/
theorem side_impression_eq_iInter (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ : ℝ)
    (r : ℕ → ℝ) (hp : ∀ n, 0 < r n)
    (hsmall : ∀ ε > 0, ∃ n, r n < ε) :
    sideImpression ψ s θ = ⋂ n, closure (ψ '' sideWedge s θ (r n)) := by
  apply Subset.antisymm
  · intro z hz
    exact mem_iInter.mpr (fun n => hz (r n) (hp n))
  · intro z hz ε he
    obtain ⟨n,hn⟩ := hsmall ε he
    exact closure_mono (image_mono (side_wedge_mono s θ hn.le))
      (mem_iInter.mp hz n)

theorem side_trace_compact (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ : ℝ)
    (r : ℕ → ℝ) (hm : Antitone r)
    (hc : IsCompact (closure (ψ '' wedge θ (r 0)))) (n : ℕ) :
    IsCompact (closure (ψ '' sideWedge s θ (r n))) := by
  apply hc.of_isClosed_subset isClosed_closure
  exact closure_mono (image_mono ((side_wedge_mono s θ (hm (Nat.zero_le n))).trans
    (side_wedge_subset s θ (r 0))))

/-- Positive-height continuity suffices for connected side impressions. -/
theorem side_impression_connected (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ : ℝ)
    (r : ℕ → ℝ) (hp : ∀ n, 0 < r n) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ n, r n < ε)
    (hc : IsCompact (closure (ψ '' wedge θ (r 0))))
    (hψ : ContinuousOn ψ {p : ℝ × ℝ | 0 < p.2}) :
    (sideImpression ψ s θ).Nonempty ∧ IsPreconnected (sideImpression ψ s θ) := by
  rw [side_impression_eq_iInter ψ s θ r hp hsmall]
  let S : ℕ → Set ℂ := fun n => ψ '' sideWedge s θ (r n)
  change (⋂ n, closure (S n)).Nonempty ∧ IsPreconnected (⋂ n, closure (S n))
  apply nested_impression_connected S
  · intro i j hij
    exact image_mono (side_wedge_mono s θ (hm hij))
  · exact side_trace_compact ψ s θ r hm hc
  · intro n
    have h₁ : 0 < r n / 2 := by linarith [hp n]
    have h₂ : r n / 2 < r n := by linarith [hp n]
    exact ⟨ψ (θ,r n/2), (θ,r n/2), radial_mem_side_wedge s θ _ _ h₁ h₂, rfl⟩
  · intro n
    exact (side_wedge_preconnected s θ (r n)).image ψ
      (hψ.mono (side_wedge_positive s θ (r n)))

/-- The ordinary impression is the union of the two actual side
impressions. This does not require any boundary extension of ψ. -/
theorem full_impression_side_union (ψ : ℝ × ℝ → ℂ) (θ : ℝ) :
    fullImpression ψ θ = sideImpression ψ false θ ∪ sideImpression ψ true θ := by
  apply Subset.antisymm
  · intro z hz
    by_cases hL : z ∈ sideImpression ψ false θ
    · exact Or.inl hL
    · right
      intro ε he
      by_contra hR
      obtain ⟨δ,hd,hδ⟩ : ∃ δ > 0, z ∉ closure (ψ '' sideWedge false θ δ) := by
        by_contra hn
        apply hL
        intro t ht
        by_contra hnot
        exact hn ⟨t,ht,hnot⟩
      have h := hz (min δ ε) (lt_min hd he)
      rw [← side_wedge_union, image_union, closure_union] at h
      rcases h with h | h
      · exact hδ (closure_mono
          (image_mono (side_wedge_mono false θ (min_le_left _ _))) h)
      · exact hR (closure_mono
          (image_mono (side_wedge_mono true θ (min_le_right _ _))) h)
  · intro z hz ε he
    rcases hz with h | h
    · exact closure_mono (image_mono (side_wedge_subset false θ ε)) (h ε he)
    · exact closure_mono (image_mono (side_wedge_subset true θ ε)) (h ε he)

/-- A radial cluster point belongs to both side impressions; landing
of the ray is not an input. -/
theorem common_radial_cluster (ψ : ℝ × ℝ → ℂ) (θ : ℝ)
    (r : ℕ → ℝ) (hp : ∀ n, 0 < r n) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ n, r n < ε)
    (hc : IsCompact (closure (ψ '' wedge θ (r 0)))) :
    ∃ z, ∀ s, z ∈ sideImpression ψ s θ := by
  let R : ℕ → Set (ℝ × ℝ) := fun n =>
    {p | p.1 = θ ∧ 0 < p.2 ∧ p.2 < r n}
  let K : ℕ → Set ℂ := fun n => closure (ψ '' R n)
  have hR (n : ℕ) (s : Bool) : R n ⊆ sideWedge s θ (r n) := by
    rintro ⟨x,h⟩ ⟨hx,hh,hr⟩
    change x = θ at hx
    subst x
    exact radial_mem_side_wedge s θ (r n) h hh hr
  have hRm : Antitone R := by
    intro i j hij p h
    exact ⟨h.1,h.2.1,h.2.2.trans_le (hm hij)⟩
  have hKm : Antitone K := fun _ _ hij => closure_mono (image_mono (hRm hij))
  have hKc (n : ℕ) : IsCompact (K n) := by
    apply (side_trace_compact ψ false θ r hm hc n).of_isClosed_subset isClosed_closure
    exact closure_mono (image_mono (hR n false))
  have hKn (n : ℕ) : (K n).Nonempty := by
    have h₁ : 0 < r n / 2 := by linarith [hp n]
    have h₂ : r n / 2 < r n := by linarith [hp n]
    exact ⟨ψ (θ,r n/2),subset_closure ⟨(θ,r n/2),⟨rfl,h₁,h₂⟩,rfl⟩⟩
  have hd : Directed (· ⊇ ·) K := by
    intro i j
    exact ⟨max i j,hKm (le_max_left i j),hKm (le_max_right i j)⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hKn hKc (fun n => (hKc n).isClosed)
  refine ⟨z,?_⟩
  intro s
  rw [side_impression_eq_iInter ψ s θ r hp hsmall]
  exact mem_iInter.mpr (fun n => closure_mono (image_mono (hR n s))
    (mem_iInter.mp hz n))

/-- Orientation-preserving affine angular lifts rescale the entire side
wedge, with no loss of the radial line. -/
theorem affine_side_wedge_image (s : Bool) (θ ε d t : ℝ) (hd : 0 < d) :
    (fun p : ℝ × ℝ => (d*p.1+t,d*p.2)) '' sideWedge s θ ε =
      sideWedge s (d*θ+t) (d*ε) := by
  have hlt (x y : ℝ) : d*x+t < d*y+t ↔ x < y := by
    constructor
    · intro h
      exact (mul_lt_mul_iff_right₀ hd).mp (by linarith)
    · intro h
      have hh := mul_lt_mul_of_pos_left h hd
      linarith
  have hle (x y : ℝ) : d*x+t ≤ d*y+t ↔ x ≤ y := by
    constructor
    · intro h
      exact (mul_le_mul_iff_right₀ hd).mp (by linarith)
    · intro h
      have hh := mul_le_mul_of_nonneg_left h hd.le
      linarith
  have hpos (x : ℝ) : 0 < d*x ↔ 0 < x := by
    calc
      0 < d*x ↔ d*0 < d*x := by rw [mul_zero]
      _ ↔ 0 < x := mul_lt_mul_iff_right₀ hd
  have hmem (p : ℝ × ℝ) :
      (d*p.1+t,d*p.2) ∈ sideWedge s (d*θ+t) (d*ε) ↔
        p ∈ sideWedge s θ ε := by
    cases s
    · change ((d*θ+t-d*ε < d*p.1+t ∧ d*p.1+t ≤ d*θ+t) ∧
        0 < d*p.2 ∧ d*p.2 < d*ε) ↔ ((θ-ε < p.1 ∧ p.1 ≤ θ) ∧
        0 < p.2 ∧ p.2 < ε)
      rw [show d*θ+t-d*ε = d*(θ-ε)+t by ring, hlt, hle, hpos, mul_lt_mul_iff_right₀ hd]
    · change ((d*θ+t ≤ d*p.1+t ∧ d*p.1+t < d*θ+t+d*ε) ∧
        0 < d*p.2 ∧ d*p.2 < d*ε) ↔ ((θ ≤ p.1 ∧ p.1 < θ+ε) ∧
        0 < p.2 ∧ p.2 < ε)
      rw [show d*θ+t+d*ε = d*(θ+ε)+t by ring, hle, hlt, hpos, mul_lt_mul_iff_right₀ hd]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (hmem q).2 hq
  · intro hp
    let q : ℝ × ℝ := ((p.1-t)/d,p.2/d)
    have heq : (d*q.1+t,d*q.2) = p := by
      apply Prod.ext
      · change d*((p.1-t)/d)+t = p.1
        field_simp [ne_of_gt hd] <;> ring
      · change d*(p.2/d) = p.2
        field_simp [ne_of_gt hd] <;> ring
    refine ⟨q,(hmem q).1 ?_,heq⟩
    rw [heq]
    exact hp

/-- The physical image identity is derived, not assumed as cofinality. -/
theorem quadratic_affine_side_image (c : ℂ) (n : ℕ)
    (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ ε d t : ℝ) (hd : 0 < d)
    (hconj : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c n (ψ p) = ψ (d*p.1+t,d*p.2)) :
    QuadraticEscape.orbit c n '' (ψ '' sideWedge s θ ε) =
      ψ '' sideWedge s (d*θ+t) (d*ε) := by
  rw [← affine_side_wedge_image s θ ε d t hd]
  ext z
  constructor
  · rintro ⟨w,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨(d*p.1+t,d*p.2),⟨p,hp,rfl⟩,
      (hconj p (side_wedge_positive s θ ε hp)).symm⟩
  · rintro ⟨q,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨ψ p,⟨p,hp,rfl⟩,hconj p (side_wedge_positive s θ ε hp)⟩

/-- Exact covariance for the actual quadratic iterate, directly from
the positive-height equation. The target radius is rescaled. -/
theorem quadratic_side_impression_covariance (c : ℂ) (n : ℕ)
    (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ d t : ℝ) (hd : 0 < d)
    (r : ℕ → ℝ) (hp : ∀ i, 0 < r i) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ i, r i < ε)
    (hc : IsCompact (closure (ψ '' wedge θ (r 0))))
    (hconj : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c n (ψ p) = ψ (d*p.1+t,d*p.2)) :
    QuadraticEscape.orbit c n '' sideImpression ψ s θ =
      sideImpression ψ s (d*θ+t) := by
  have hs : ∀ ε > 0, ∃ i, d*r i < ε := by
    intro ε he
    obtain ⟨i,hi⟩ := hsmall (ε/d) (div_pos he hd)
    refine ⟨i,?_⟩
    calc
      d*r i < d*(ε/d) := mul_lt_mul_of_pos_left hi hd
      _ = ε := by field_simp [ne_of_gt hd] <;> ring
  rw [side_impression_eq_iInter ψ s θ r hp hsmall,
    side_impression_eq_iInter ψ s (d*θ+t) (fun i => d*r i)
      (fun i => mul_pos hd (hp i)) hs]
  apply quadratic_cofinal_impression_covariance c n
    (fun i => ψ '' sideWedge s θ (r i))
    (fun i => ψ '' sideWedge s (d*θ+t) (d*r i))
  · intro i j hij
    exact image_mono (side_wedge_mono s θ (hm hij))
  · exact side_trace_compact ψ s θ r hm hc
  · intro i
    exact ⟨i,(quadratic_affine_side_image c n ψ s θ (r i) d t hd hconj).le⟩
  · intro i
    exact ⟨i,(quadratic_affine_side_image c n ψ s θ (r i) d t hd hconj).ge⟩

/-- Singleton side impressions propagate in both directions through a
finite quadratic iterate. The backward implication needs connectedness
but no choice of inverse branch and no given landing point. -/
theorem side_singleton_iff_affine (c : ℂ) (n : ℕ)
    (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ d t : ℝ) (hd : 0 < d)
    (r : ℕ → ℝ) (hp : ∀ i, 0 < r i) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ i, r i < ε)
    (hc : IsCompact (closure (ψ '' wedge θ (r 0))))
    (hψ : ContinuousOn ψ {p : ℝ × ℝ | 0 < p.2})
    (hconj : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c n (ψ p) = ψ (d*p.1+t,d*p.2)) :
    (∃ z, sideImpression ψ s θ = {z}) ↔
      (∃ z, sideImpression ψ s (d*θ+t) = {z}) := by
  have hcov := quadratic_side_impression_covariance c n ψ s θ d t hd r hp hm hsmall hc hconj
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨QuadraticEscape.orbit c n z,?_⟩
    rw [← hcov,hz,Set.image_singleton]
  · rintro ⟨v,hv⟩
    obtain ⟨hne,hpre⟩ := side_impression_connected ψ s θ r hp hm hsmall hc hψ
    obtain ⟨z,hz⟩ := hne
    have hconst : ∀ w ∈ sideImpression ψ s θ, QuadraticEscape.orbit c n w = v := by
      intro w hw
      have hmem : QuadraticEscape.orbit c n w ∈
          QuadraticEscape.orbit c n '' sideImpression ψ s θ := ⟨w,hw,rfl⟩
      rw [hcov,hv] at hmem
      exact mem_singleton_iff.mp hmem
    refine ⟨z,Subset.antisymm ?_ ?_⟩
    · intro w hw
      exact mem_singleton_iff.mpr
        (quadratic_iterate_connected_fiber c n _ hpre v hconst hw hz)
    · intro w hw
      rwa [mem_singleton_iff.mp hw]

/-- Derive all finite lifted equations, including any integer angular
translation, from the one-step quadratic identity and periodicity. -/
theorem quadratic_lift_iterate (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (hstep : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c 1 (ψ p) = ψ (2*p.1,2*p.2))
    (hperiod : ∀ p : ℝ × ℝ, 0 < p.2 → ∀ k : ℤ,
      ψ (p.1+(k:ℝ),p.2) = ψ p)
    (n : ℕ) (k : ℤ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    QuadraticEscape.orbit c n (ψ p) =
      ψ ((2:ℝ)^n*p.1+(k:ℝ),(2:ℝ)^n*p.2) := by
  have hiter (j : ℕ) : QuadraticEscape.orbit c j (ψ p) =
      ψ ((2:ℝ)^j*p.1,(2:ℝ)^j*p.2) := by
    induction j with
    | zero =>
      simp [QuadraticEscape.orbit]
    | succ j ih =>
      calc
        QuadraticEscape.orbit c (j+1) (ψ p) =
            QuadraticEscape.orbit c 1 (QuadraticEscape.orbit c j (ψ p)) :=
          LoopsSaturatedTelescope.quadratic_orbit_add c j 1 (ψ p)
        _ = QuadraticEscape.orbit c 1 (ψ ((2:ℝ)^j*p.1,(2:ℝ)^j*p.2)) := by rw [ih]
        _ = ψ (2*((2:ℝ)^j*p.1),2*((2:ℝ)^j*p.2)) :=
          hstep _ (mul_pos (by positivity) hp)
        _ = ψ ((2:ℝ)^(j+1)*p.1,(2:ℝ)^(j+1)*p.2) := by
          apply congrArg ψ
          apply Prod.ext <;> simp only [Prod.fst,Prod.snd,pow_succ] <;> ring
  exact (hiter n).trans (hperiod ((2:ℝ)^n*p.1,(2:ℝ)^n*p.2)
    (mul_pos (by positivity) hp) k).symm

/-- The singleton property is invariant under the angular doubling
grand-orbit relation, separately for each orientation. -/
theorem side_singleton_grand_orbit_iff (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (r : ℕ → ℝ) (hp : ∀ i, 0 < r i) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ i, r i < ε)
    (hc : ∀ θ, IsCompact (closure (ψ '' wedge θ (r 0))))
    (hψ : ContinuousOn ψ {p : ℝ × ℝ | 0 < p.2})
    (hstep : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c 1 (ψ p) = ψ (2*p.1,2*p.2))
    (hperiod : ∀ p : ℝ × ℝ, 0 < p.2 → ∀ k : ℤ,
      ψ (p.1+(k:ℝ),p.2) = ψ p)
    (s : Bool) (θ η : ℝ) (m n : ℕ) (k : ℤ)
    (hangle : (2:ℝ)^m*θ = (2:ℝ)^n*η+(k:ℝ)) :
    (∃ z, sideImpression ψ s θ = {z}) ↔ (∃ z, sideImpression ψ s η = {z}) := by
  have hθ := side_singleton_iff_affine c m ψ s θ ((2:ℝ)^m) 0
    (by positivity) r hp hm hsmall (hc θ) hψ
    (fun p h => by simpa using quadratic_lift_iterate c ψ hstep hperiod m 0 p h)
  have hη := side_singleton_iff_affine c n ψ s η ((2:ℝ)^n) (k:ℝ)
    (by positivity) r hp hm hsmall (hc η) hψ
    (fun p h => quadratic_lift_iterate c ψ hstep hperiod n k p h)
  rw [add_zero,hangle] at hθ
  exact hθ.trans hη.symm

/-- The two signs may be certified at different angles, using different
forward clocks. Their values need not be matched in advance. -/
theorem full_impression_of_grand_orbit_seeds (c : ℂ) (ψ : ℝ × ℝ → ℂ)
    (r : ℕ → ℝ) (hp : ∀ i, 0 < r i) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ i, r i < ε)
    (hc : ∀ θ, IsCompact (closure (ψ '' wedge θ (r 0))))
    (hψ : ContinuousOn ψ {p : ℝ × ℝ | 0 < p.2})
    (hstep : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c 1 (ψ p) = ψ (2*p.1,2*p.2))
    (hperiod : ∀ p : ℝ × ℝ, 0 < p.2 → ∀ k : ℤ,
      ψ (p.1+(k:ℝ),p.2) = ψ p)
    (θ : ℝ)
    (hseed : ∀ s : Bool, ∃ (η : ℝ) (m n : ℕ) (k : ℤ),
      (2:ℝ)^m*θ = (2:ℝ)^n*η+(k:ℝ) ∧ ∃ z, sideImpression ψ s η = {z}) :
    ∃ z, fullImpression ψ θ = {z} ∧ ∀ s, sideImpression ψ s θ = {z} := by
  obtain ⟨z,hz⟩ := common_radial_cluster ψ θ r hp hm hsmall (hc θ)
  have hs (s : Bool) : sideImpression ψ s θ = {z} := by
    obtain ⟨η,m,n,k,ha,hη⟩ := hseed s
    obtain ⟨w,hw⟩ := (side_singleton_grand_orbit_iff c ψ r hp hm hsmall hc hψ
      hstep hperiod s θ η m n k ha).2 hη
    have hmem := hz s
    rw [hw] at hmem
    rw [hw,mem_singleton_iff.mp hmem]
  refine ⟨z,?_,hs⟩
  rw [full_impression_side_union,hs false,hs true,union_self]

/-- A cofinal retained side of a singleton physical puzzle end
supplies a seed for the preceding dynamical theorem. -/
theorem side_seed_of_singleton_trace (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ : ℝ)
    (A : ℕ → Set ℝ) (H : ℕ → ℝ) (z : ℂ)
    (hne : (sideImpression ψ s θ).Nonempty)
    (hretain : ∀ n, ∃ ε > 0, sideWedge s θ ε ⊆ trace (A n) (H n))
    (hend : (⋂ n, closure (ψ '' trace (A n) (H n))) = {z}) :
    sideImpression ψ s θ = {z} := by
  have hsub : sideImpression ψ s θ ⊆ {z} := by
    intro w hw
    rw [← hend]
    apply mem_iInter.mpr
    intro n
    obtain ⟨ε,he,hε⟩ := hretain n
    exact closure_mono (image_mono hε) (hw ε he)
  obtain ⟨w,hw⟩ := hne
  have heq : w = z := mem_singleton_iff.mp (hsub hw)
  apply Subset.antisymm hsub
  intro v hv
  rw [mem_singleton_iff.mp hv,← heq]
  exact hw


/-- Direct endpoint interface: retain one side of a singleton physical
end and find one opposite-side seed anywhere in its angular grand
orbit. The full impression is that physical point. -/
theorem endpoint_full_eq_singleton_trace_of_other_seed (c : ℂ)
    (ψ : ℝ × ℝ → ℂ) (r : ℕ → ℝ)
    (hp : ∀ i, 0 < r i) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ i, r i < ε)
    (hc : ∀ θ, IsCompact (closure (ψ '' wedge θ (r 0))))
    (hψ : ContinuousOn ψ {p : ℝ × ℝ | 0 < p.2})
    (hstep : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c 1 (ψ p) = ψ (2*p.1,2*p.2))
    (hperiod : ∀ p : ℝ × ℝ, 0 < p.2 → ∀ k : ℤ,
      ψ (p.1+(k:ℝ),p.2) = ψ p)
    (s : Bool) (θ : ℝ) (A : ℕ → Set ℝ) (H : ℕ → ℝ) (z : ℂ)
    (hretain : ∀ i, ∃ ε > 0, sideWedge s θ ε ⊆ trace (A i) (H i))
    (hend : (⋂ i, closure (ψ '' trace (A i) (H i))) = {z})
    (hother : ∃ (η : ℝ) (m n : ℕ) (k : ℤ),
      (2:ℝ)^m*θ = (2:ℝ)^n*η+(k:ℝ) ∧
      ∃ w, sideImpression ψ (!s) η = {w}) :
    fullImpression ψ θ = {z} := by
  have hne := (side_impression_connected ψ s θ r hp hm hsmall (hc θ) hψ).1
  have hlocal := side_seed_of_singleton_trace ψ s θ A H z hne hretain hend
  have hseed (t : Bool) : ∃ (η : ℝ) (m n : ℕ) (k : ℤ),
      (2:ℝ)^m*θ = (2:ℝ)^n*η+(k:ℝ) ∧
      ∃ w, sideImpression ψ t η = {w} := by
    by_cases he : t = s
    · subst t
      exact ⟨θ,0,0,0,by simp,⟨z,hlocal⟩⟩
    · have ht : t = !s := by cases s <;> cases t <;> simp_all
      rw [ht]
      exact hother
  obtain ⟨w,hw,hws⟩ := full_impression_of_grand_orbit_seeds c ψ r hp hm hsmall
    hc hψ hstep hperiod θ hseed
  have hz : z ∈ sideImpression ψ s θ := by rw [hlocal]; exact mem_singleton _
  rw [hws s] at hz
  rw [mem_singleton_iff.mp hz]
  exact hw

/-- Pointness of both sides implies actual uniform smallness of the
positive-height full wedges. In particular this supplies radial
landing instead of assuming it. -/
theorem singleton_sides_shrink_full_wedge (ψ : ℝ × ℝ → ℂ) (θ : ℝ) (z : ℂ)
    (r : ℕ → ℝ) (hp : ∀ i, 0 < r i) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ i, r i < ε)
    (hc : IsCompact (closure (ψ '' wedge θ (r 0))))
    (hs : ∀ s, sideImpression ψ s θ = {z}) (ε : ℝ) (he : 0 < ε) :
    ∃ i, ψ '' wedge θ (r i) ⊆ ball z ε := by
  have hside (s : Bool) : ∃ i, ψ '' sideWedge s θ (r i) ⊆ ball z ε := by
    let K : ℕ → Set ℂ := fun i => closure (ψ '' sideWedge s θ (r i))
    have hKm : Antitone K := fun _ _ hij =>
      closure_mono (image_mono (side_wedge_mono s θ (hm hij)))
    have hI : (⋂ i, K i) ⊆ ball z ε := by
      change (⋂ i, closure (ψ '' sideWedge s θ (r i))) ⊆ ball z ε
      rw [← side_impression_eq_iInter ψ s θ r hp hsmall,hs s]
      intro w hw
      rw [mem_singleton_iff.mp hw]
      exact mem_ball_self he
    obtain ⟨i,hi⟩ := compact_footprint_eventually_inside K
      (side_trace_compact ψ s θ r hm hc) hKm (ball z ε) isOpen_ball hI
    exact ⟨i,subset_closure.trans hi⟩
  obtain ⟨i,hi⟩ := hside false
  obtain ⟨j,hj⟩ := hside true
  refine ⟨max i j,?_⟩
  rw [← side_wedge_union,image_union]
  intro w hw
  rcases hw with hw | hw
  · exact hi (image_mono (side_wedge_mono false θ (hm (le_max_left i j))) hw)
  · exact hj (image_mono (side_wedge_mono true θ (hm (le_max_right i j))) hw)

/-- Quantitative endpoint transport in the exact power form. The
target side may have small positive diameter rather than be a point. -/
theorem quadratic_side_inverse_power_bound (c : ℂ) (n : ℕ)
    (ψ : ℝ × ℝ → ℂ) (s : Bool) (θ : ℝ) (k : ℤ)
    (r : ℕ → ℝ) (hp : ∀ i, 0 < r i) (hm : Antitone r)
    (hsmall : ∀ ε > 0, ∃ i, r i < ε)
    (hc : IsCompact (closure (ψ '' wedge θ (r 0))))
    (hψ : ContinuousOn ψ {p : ℝ × ℝ | 0 < p.2})
    (hstep : ∀ p : ℝ × ℝ, 0 < p.2 →
      QuadraticEscape.orbit c 1 (ψ p) = ψ (2*p.1,2*p.2))
    (hperiod : ∀ p : ℝ × ℝ, 0 < p.2 → ∀ k : ℤ,
      ψ (p.1+(k:ℝ),p.2) = ψ p)
    (δ : ℝ) (htarget :
      ∀ u ∈ sideImpression ψ s ((2:ℝ)^n*θ+(k:ℝ)),
      ∀ v ∈ sideImpression ψ s ((2:ℝ)^n*θ+(k:ℝ)), dist u v ≤ δ)
    (x y : ℂ) (hx : x ∈ sideImpression ψ s θ) (hy : y ∈ sideImpression ψ s θ) :
    (dist x y / 4)^(2^n) ≤ δ / 4 := by
  have hpre := (side_impression_connected ψ s θ r hp hm hsmall hc hψ).2
  have hcov := quadratic_side_impression_covariance c n ψ s θ ((2:ℝ)^n) (k:ℝ)
    (by positivity) r hp hm hsmall hc
    (fun p h => quadratic_lift_iterate c ψ hstep hperiod n k p h)
  apply QuadraticConnectedInverseDiameter.quadratic_iterate_connected_inverse_bound
    c (sideImpression ψ s θ) hpre n δ _ x y hx hy
  intro a ha b hb
  have ha' : QuadraticEscape.orbit c n a ∈ sideImpression ψ s ((2:ℝ)^n*θ+(k:ℝ)) := by
    rw [← hcov]
    exact ⟨a,ha,rfl⟩
  have hb' : QuadraticEscape.orbit c n b ∈ sideImpression ψ s ((2:ℝ)^n*θ+(k:ℝ)) := by
    rw [← hcov]
    exact ⟨b,hb,rfl⟩
  exact htarget _ ha' _ hb'

end PrimeEndSignedTransport
