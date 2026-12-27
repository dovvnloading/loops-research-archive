import PortraitRigidity
import QuadraticMixedSusceptibility

/-!
# The fibers of the Mandelbrot set are connected, and mixed susceptibility needs no quotient

The fiber of a point `c` of a compact connected Hausdorff space consists of the points that no
finite set cuts from `c`.

1. `finiteFiber_isPreconnected`: fibers are connected.  A fiber is the intersection of the
   closures of the open sets around `c` with finite boundary, and those with connected closure
   suffice.
2. So a fiber of the Mandelbrot set is a point as soon as its base point is isolated in it
   (`fiber_eq_singleton_of_isolated`), and then there are small connected neighborhoods
   (`shrinking_connected_nhds_of_fiber`).
3. `QuadraticMixedSusceptibility` isolates `c` in any set of parameters on which its series
   converges uniformly with a nonzero value at `c`.  Its application to local connectivity needed
   a given monotone quotient of the Mandelbrot set.  Here the fibers take its place
   (`shrinking_connected_nhds_of_mixed_susceptibility`), and the series is only looked at close
   to `c`, on parameters that no periodic rays tell apart from `c`.

4. The full series cannot converge where the products come back to a bounded range again and again
   (`not_converges_of_bounded_products`).  There the criterion still works along a sequence of
   times: it is enough that the product times the sum is unbounded
   (`shrinking_connected_nhds_of_mixed_unbounded`).

What is assumed about the products and sums is not proved here at any parameter.
-/

open Set Filter Topology QuadraticEscape
namespace PortraitRigidity
open RayLanding JuliaExterior

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- An open set around `c` with finite boundary. -/
def IsPiece (c : X) (U : Set X) : Prop := IsOpen U ∧ c ∈ U ∧ (closure U \ U).Finite

theorem finiteCut_iff {c x : X} : FiniteCut c x ↔ ∃ U, IsPiece c U ∧ x ∉ closure U := by
  constructor
  · rintro ⟨A, hA, -, U, V, hU, hV, hUV, hAUV, hc, hx⟩
    have h1 : ∀ y ∈ closure U, y ∉ V := fun y hy hyV => by
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hy V hV hyV
      exact disjoint_left.1 hUV hw' hw
    refine ⟨U, ⟨hU, hc, hA.subset ?_⟩, fun h => h1 x h hx⟩
    rintro y ⟨hy, hyU⟩
    by_contra hyA
    have h2 : y ∈ Aᶜ := hyA
    rw [hAUV] at h2
    exact h2.elim hyU (h1 y hy)
  · rintro ⟨U, ⟨hU, hc, hfin⟩, hx⟩
    refine ⟨closure U \ U, hfin, fun h => h.2 hc, U, (closure U)ᶜ, hU,
      isClosed_closure.isOpen_compl, ?_, ?_, hc, hx⟩
    · exact disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)
    · ext y
      have := @subset_closure _ _ U y
      simp only [mem_compl_iff, Set.mem_sdiff, mem_union]
      tauto

theorem isPiece_univ (c : X) : IsPiece c univ :=
  ⟨isOpen_univ, mem_univ _, by simp⟩

theorem IsPiece.inter {c : X} {U V : Set X} (hU : IsPiece c U) (hV : IsPiece c V) :
    IsPiece c (U ∩ V) := by
  refine ⟨hU.1.inter hV.1, ⟨hU.2.1, hV.2.1⟩, (hU.2.2.union hV.2.2).subset ?_⟩
  rintro y ⟨hy, hy'⟩
  have h1 := closure_mono inter_subset_left hy
  have h2 := closure_mono inter_subset_right hy
  by_cases h : y ∈ U
  · exact Or.inr ⟨h2, fun h' => hy' ⟨h, h'⟩⟩
  · exact Or.inl ⟨h1, h⟩

/-- Every piece contains one with connected closure, whose boundary lies in the old boundary. -/
theorem IsPiece.exists_connected_boundary [T2Space X] [CompactSpace X] [PreconnectedSpace X] {c : X}
    {W : Set X} (hW : IsPiece c W) :
    ∃ U ⊆ W, IsPiece c U ∧ IsPreconnected (closure U) ∧ closure U \ U ⊆ closure W \ W := by
  obtain ⟨hWo, hcW, hfin⟩ := hW
  rcases (closure W \ W).eq_empty_or_nonempty with he | hne
  · have hcl : IsClosed W := isClosed_of_closure_subset (sdiff_eq_empty.1 he)
    have huniv : W = univ := IsClopen.eq_univ ⟨hcl, hWo⟩ ⟨c, hcW⟩
    refine ⟨W, subset_rfl, ⟨hWo, hcW, hfin⟩, ?_, subset_rfl⟩
    rw [huniv, closure_univ]; exact isPreconnected_univ
  · set c' : closure W := ⟨c, subset_closure hcW⟩ with hc'
    have hB : {b : closure W | (b : X) ∉ W}.Finite :=
      Finite.of_finite_image (hfin.subset (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩))
        Subtype.val_injective.injOn
    set K := connectedComponent c' with hK
    have hKo : IsOpen K := by
      have h1 : K = (⋃ b ∈ {b : closure W | (b : X) ∉ W} \ K, connectedComponent b)ᶜ := by
        ext z
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        constructor
        · intro hz b hb hbz
          refine hb.2 ?_
          have h2 := connectedComponent_eq hbz
          have h3 := connectedComponent_eq hz
          rw [hK, h3, ← h2]; exact mem_connectedComponent
        · intro hz
          obtain ⟨b, hb, hbz⟩ := component_meets_boundary hWo hfin hne z
          have h2 := connectedComponent_eq hbz
          by_cases h1 : b ∈ K
          · have h3 := connectedComponent_eq h1
            rw [hK, h3, ← h2]; exact mem_connectedComponent
          · exact absurd (by rw [← h2]; exact mem_connectedComponent) (hz b ⟨hb, h1⟩)
      rw [h1]
      exact ((hB.subset sdiff_subset).isClosed_biUnion
        fun b _ => isClosed_connectedComponent).isOpen_compl
    obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1 hKo
    have hKO : ∀ y (hy : y ∈ closure W), y ∈ O ↔ (⟨y, hy⟩ : closure W) ∈ K := by
      intro y hy; rw [← hOK]; rfl
    have hcO : c ∈ O := (hKO c c'.2).2 mem_connectedComponent
    have hNc : IsClosed (Subtype.val '' K) :=
      isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    have hcl : closure (W ∩ O) = Subtype.val '' K := by
      apply subset_antisymm
      · refine closure_minimal ?_ hNc
        rintro y ⟨hy, hyO⟩
        exact ⟨⟨y, subset_closure hy⟩, (hKO _ _).1 hyO, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hyO : (y : X) ∈ O := (hKO y y.2).2 hy
        rw [mem_closure_iff]
        intro G hG hyG
        obtain ⟨w, ⟨hwG, hwO⟩, hwW⟩ := mem_closure_iff.1 y.2 (G ∩ O) (hG.inter hO) ⟨hyG, hyO⟩
        exact ⟨w, hwG, hwW, hwO⟩
    have hsub : closure (W ∩ O) \ (W ∩ O) ⊆ closure W \ W := by
      rintro y ⟨hy, hy'⟩
      rw [hcl] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z.2, fun h => hy' ⟨h, (hKO z z.2).2 hz⟩⟩
    refine ⟨W ∩ O, inter_subset_left, ⟨hWo.inter hO, ⟨hcW, hcO⟩, hfin.subset hsub⟩, ?_, hsub⟩
    rw [hcl]
    exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- Every piece contains one with connected closure. -/
theorem IsPiece.exists_connected [T2Space X] [CompactSpace X] [PreconnectedSpace X] {c : X}
    {W : Set X} (hW : IsPiece c W) :
    ∃ U ⊆ W, IsPiece c U ∧ IsPreconnected (closure U) := by
  obtain ⟨U, h1, h2, h3, -⟩ := hW.exists_connected_boundary
  exact ⟨U, h1, h2, h3⟩

/-- The points that no finite set cuts from `c`. -/
def finiteFiber (c : X) : Set X := {x | ¬FiniteCut c x}

/-- **The fiber of a point is connected.** -/
theorem finiteFiber_isPreconnected [T2Space X] [CompactSpace X] [PreconnectedSpace X] (c : X) :
    IsPreconnected (finiteFiber c) := by
  let ι := {U : Set X // IsPiece c U ∧ IsPreconnected (closure U)}
  haveI : Nonempty ι := ⟨⟨univ, isPiece_univ c, by rw [closure_univ]; exact isPreconnected_univ⟩⟩
  have hF : finiteFiber c = ⋂ i : ι, closure i.1 := by
    ext x
    simp only [finiteFiber, mem_setOf_eq, finiteCut_iff, not_exists, not_and, not_not, mem_iInter]
    constructor
    · exact fun h i => h i.1 i.2.1
    · intro h U hU
      obtain ⟨U', h1, h2, h3⟩ := hU.exists_connected
      exact closure_mono h1 (h ⟨U', h2, h3⟩)
  have hdir : Directed (· ⊇ ·) fun i : ι => closure i.1 := by
    intro i j
    obtain ⟨U, h1, h2, h3⟩ := (i.2.1.inter j.2.1).exists_connected
    exact ⟨⟨U, h2, h3⟩, closure_mono (h1.trans inter_subset_left),
      closure_mono (h1.trans inter_subset_right)⟩
  have hFc : IsClosed (finiteFiber c) := by rw [hF]; exact isClosed_iInter fun _ => isClosed_closure
  intro u v hu hv huv hxu hxv
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hno : ∀ x ∈ finiteFiber c, x ∈ u → x ∉ v := fun x hx h1 h2 => by
    have : x ∈ finiteFiber c ∩ (u ∩ v) := ⟨hx, h1, h2⟩
    rw [hcon] at this; exact this
  obtain ⟨G, H, hG, hH, hGF, hHF, hGH⟩ : SeparatedNhds (finiteFiber c \ v) (finiteFiber c \ u) :=
    SeparatedNhds.of_isCompact_isCompact (IsCompact.diff hFc.isCompact hv)
      (IsCompact.diff hFc.isCompact hu) <|
      disjoint_left.2 fun x hx hx' => (huv hx.1).elim hx'.2 hx.2
  have hsub : ∀ x ∈ ⋂ i : ι, closure i.1, G ∪ H ∈ 𝓝 x := by
    intro x hx
    rw [← hF] at hx
    refine (hG.union hH).mem_nhds ?_
    rcases huv hx with h | h
    · exact Or.inl (hGF ⟨hx, hno x hx h⟩)
    · exact Or.inr (hHF ⟨hx, fun h' => hno x hx h' h⟩)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hdir
    (fun i => isClosed_closure.isCompact) hsub
  have hle : finiteFiber c ⊆ closure i.1 := by rw [hF]; exact iInter_subset _ i
  obtain ⟨a, ha, hau⟩ := hxu
  obtain ⟨b, hb, hbv⟩ := hxv
  obtain ⟨y, -, hyG, hyH⟩ := i.2.2 G H hG hH hi ⟨a, hle ha, hGF ⟨ha, hno a ha hau⟩⟩
    ⟨b, hle hb, hHF ⟨hb, fun h => hno b hb h hbv⟩⟩
  exact disjoint_left.1 hGH hyG hyH

end Topology

theorem self_mem_finiteFiber (c : QuadraticTwinMLC.mandelbrot) : c ∈ finiteFiber c := by
  rintro ⟨A, -, -, U, V, -, -, hUV, -, hc, hc'⟩
  exact disjoint_left.1 hUV hc hc'

/-- The fiber as a set of complex parameters. -/
def fiber (c : QuadraticTwinMLC.mandelbrot) : Set ℂ := Subtype.val '' finiteFiber c

theorem mem_fiber_self (c : QuadraticTwinMLC.mandelbrot) : (c : ℂ) ∈ fiber c :=
  ⟨c, self_mem_finiteFiber c, rfl⟩

/-- Periodic rays do not tell the parameters of a fiber apart from its base point. -/
theorem fiber_subset_portraitClass (c : QuadraticTwinMLC.mandelbrot) :
    fiber c ⊆ portraitClass c := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨mem_bounded x, fun h => hx (finiteCut_of_toldApart h)⟩

/-- **The fibers of the Mandelbrot set are connected.** -/
theorem fiber_isPreconnected (c : QuadraticTwinMLC.mandelbrot) : IsPreconnected (fiber c) := by
  haveI : PreconnectedSpace QuadraticTwinMLC.mandelbrot :=
    Subtype.preconnectedSpace MandelbrotConnected.mandelbrot_isConnected.isPreconnected
  exact (finiteFiber_isPreconnected c).image _ continuous_subtype_val.continuousOn

/-- So a fiber is a point as soon as `c` is isolated in it. -/
theorem fiber_eq_singleton_of_isolated (c : QuadraticTwinMLC.mandelbrot) {r : ℝ} (hr : 0 < r)
    (h : ∀ d ∈ fiber c, ‖d - c‖ < r → d = c) : fiber c = {(c : ℂ)} := by
  ext d
  constructor
  · intro hd
    by_contra hne
    obtain ⟨z, hz, hz1, hz2⟩ := fiber_isPreconnected c (Metric.ball (c : ℂ) r) {(c : ℂ)}ᶜ
      Metric.isOpen_ball isClosed_singleton.isOpen_compl
      (fun z _ => by
        by_cases hzc : z = c
        · exact Or.inl (by rw [hzc]; exact Metric.mem_ball_self hr)
        · exact Or.inr hzc)
      ⟨c, mem_fiber_self c, Metric.mem_ball_self hr⟩ ⟨d, hd, hne⟩
    exact hz2 (h z hz (mem_ball_iff_norm.1 hz1))
  · rintro rfl; exact mem_fiber_self c

/-- A parameter whose fiber is a point has small connected neighborhoods. -/
theorem shrinking_connected_nhds_of_fiber (c : QuadraticTwinMLC.mandelbrot)
    (h : fiber c = {(c : ℂ)}) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  haveI : PreconnectedSpace QuadraticTwinMLC.mandelbrot :=
    Subtype.preconnectedSpace MandelbrotConnected.mandelbrot_isConnected.isPreconnected
  refine CutpointSeparation.exists_shrinking_connected_nhds
    (exists_connected_nhds_of_finiteCut fun x hx => ?_)
  by_contra hcon
  have h1 : (x : ℂ) ∈ fiber c := ⟨x, hcon, rfl⟩
  rw [h] at h1
  exact hx (Subtype.ext h1)

/-- **Mixed susceptibility without a quotient.**  Let the mixed susceptibility series of `c`
converge uniformly over the parameters close to `c` that no periodic rays tell apart from it, and
let its value at `c` not vanish.  Then `c` has small connected neighborhoods. -/
theorem shrinking_connected_nhds_of_mixed_susceptibility (c : QuadraticTwinMLC.mandelbrot)
    {r : ℝ} (hr : 0 < r) (L : ℂ → ℂ)
    (hnon : ∀ d ∈ portraitClass c ∩ Metric.ball (c : ℂ) r,
      QuadraticMixedSusceptibility.Nonvanishing c d)
    (hconv : TendstoUniformlyOn (fun n d => QuadraticMixedSusceptibility.partialSum c d n) L atTop
      (portraitClass c ∩ Metric.ball (c : ℂ) r))
    (hLc : L c ≠ 0) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  have hM : portraitClass c ∩ Metric.ball (c : ℂ) r ⊆ QuadraticMixedSusceptibility.mandelbrot :=
    fun d hd => (parameterEscape_zero_iff d).1 hd.1.1
  obtain ⟨s, hs, h⟩ := QuadraticMixedSusceptibility.isolated_of_uniform_limit _ (c : ℂ) L hM
    ⟨fiber_subset_portraitClass c (mem_fiber_self c), Metric.mem_ball_self hr⟩ hnon hconv hLc
  refine shrinking_connected_nhds_of_fiber c
    (fiber_eq_singleton_of_isolated c (lt_min hr hs) fun d hd hdr => ?_)
  refine h d ⟨fiber_subset_portraitClass c hd, mem_ball_iff_norm.2 (hdr.trans_le (min_le_left _ _))⟩
    ?_
  rw [dist_eq_norm]; exact hdr.trans_le (min_le_right _ _)

/-- The same from exponential growth of the mixed products. -/
theorem shrinking_connected_nhds_of_mixed_growth (c : QuadraticTwinMLC.mandelbrot)
    {r C κ : ℝ} (hr : 0 < r) (hC : 0 < C) (hκ : 1 < κ)
    (hgrow : ∀ d ∈ portraitClass c ∩ Metric.ball (c : ℂ) r, ∀ n,
      C * κ ^ n ≤ ‖QuadraticMixedSusceptibility.product c d n‖)
    (hLc : ∀ ℓ : ℂ, Tendsto (QuadraticMixedSusceptibility.partialSum (c : ℂ) c) atTop (𝓝 ℓ) →
      ℓ ≠ 0) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  set S := portraitClass c ∩ Metric.ball (c : ℂ) r with hS
  have hκ0 : 0 < κ := one_pos.trans hκ
  have hbd : ∀ n, ∀ d ∈ S, ‖(QuadraticMixedSusceptibility.product c d (n + 1))⁻¹‖ ≤
      C⁻¹ * (κ⁻¹) ^ (n + 1) := by
    intro n d hd
    rw [norm_inv, inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) (hgrow d hd (n + 1))
  have hsum : Summable fun n : ℕ => C⁻¹ * (κ⁻¹) ^ (n + 1) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (inv_nonneg.2 hκ0.le)
      (inv_lt_one_of_one_lt₀ hκ))).mul_left _
  have hu := tendstoUniformlyOn_tsum_nat hsum hbd
  have hconv : TendstoUniformlyOn
      (fun n d => QuadraticMixedSusceptibility.partialSum c d n)
      (fun d => 1 + ∑' n, (QuadraticMixedSusceptibility.product c d (n + 1))⁻¹) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn d hd
    rw [QuadraticMixedSusceptibility.partialSum_eq_sum, dist_add_left]
    exact hn d hd
  have hcS : (c : ℂ) ∈ S :=
    ⟨fiber_subset_portraitClass c (mem_fiber_self c), Metric.mem_ball_self hr⟩
  refine shrinking_connected_nhds_of_mixed_susceptibility c hr _ (fun d hd n h0 => ?_) hconv
    (hLc _ (hconv.tendsto_at hcS))
  have h1 := hgrow d hd (n + 1)
  rw [QuadraticMixedSusceptibility.product, h0, mul_zero, norm_zero] at h1
  have : 0 < C * κ ^ (n + 1) := by positivity
  linarith

/-- **The criterion along a sequence of times.**  If the mixed product times the mixed sum is
unbounded, the two parameters agree.  Convergence of the series is not needed. -/
theorem eq_of_mixed_unbounded {c d : ℂ} (hc : c ∈ bounded) (hd : d ∈ bounded)
    (hnon : QuadraticMixedSusceptibility.Nonvanishing c d)
    (hDQ : ∀ B : ℝ, ∃ n, B < ‖QuadraticMixedSusceptibility.product c d n *
      QuadraticMixedSusceptibility.partialSum c d n‖) : d = c := by
  obtain ⟨Bc, hBc⟩ := (parameterEscape_zero_iff c).1 hc
  obtain ⟨Bd, hBd⟩ := (parameterEscape_zero_iff d).1 hd
  by_contra hne
  have h0 : 0 < ‖c - d‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨n, hn⟩ := hDQ ((Bc + Bd) / ‖c - d‖)
  have h3 := congrArg norm (QuadraticMixedSusceptibility.orbit_difference_eq c d hnon n)
  rw [mul_assoc, norm_mul] at h3
  have h4 := (norm_sub_le _ _).trans (add_le_add (hBc (n + 1)) (hBd (n + 1)))
  rw [h3] at h4
  rw [div_lt_iff₀ h0] at hn
  linarith

/-- The criterion along a sequence of times gives small connected neighborhoods. -/
theorem shrinking_connected_nhds_of_mixed_unbounded (c : QuadraticTwinMLC.mandelbrot)
    {r : ℝ} (hr : 0 < r)
    (hnon : ∀ d ∈ portraitClass c ∩ Metric.ball (c : ℂ) r,
      QuadraticMixedSusceptibility.Nonvanishing c d)
    (hDQ : ∀ d ∈ portraitClass c ∩ Metric.ball (c : ℂ) r, ∀ B : ℝ, ∃ n,
      B < ‖QuadraticMixedSusceptibility.product c d n *
        QuadraticMixedSusceptibility.partialSum c d n‖) :
    ∃ N : ℕ → Set QuadraticTwinMLC.mandelbrot,
      (∀ n, N n ∈ 𝓝 c ∧ IsConnected (N n)) ∧
      (𝓝 c).HasAntitoneBasis N ∧
      Tendsto (fun n => Metric.diam (N n)) atTop (𝓝 0) := by
  refine shrinking_connected_nhds_of_fiber c
    (fiber_eq_singleton_of_isolated c hr fun d hd hdr => ?_)
  have hd' : d ∈ portraitClass c ∩ Metric.ball (c : ℂ) r :=
    ⟨fiber_subset_portraitClass c hd, mem_ball_iff_norm.2 hdr⟩
  exact eq_of_mixed_unbounded (mem_bounded c) hd'.1.1 (hnon d hd') (hDQ d hd')

/-- Where the products come back to a bounded range again and again, the full series does not
converge, so the criterion for the full series does not apply. -/
theorem not_converges_of_bounded_products {c d : ℂ} {B : ℝ}
    (hnon : QuadraticMixedSusceptibility.Nonvanishing c d)
    (hB : ∃ᶠ n in atTop, ‖QuadraticMixedSusceptibility.product c d n‖ ≤ B) (L : ℂ) :
    ¬Tendsto (QuadraticMixedSusceptibility.partialSum c d) atTop (𝓝 L) := by
  intro h
  have h1 := (QuadraticMixedSusceptibility.reciprocal_tendsto_zero c d L h).norm
  rw [norm_zero] at h1
  have hB' : 0 < |B| + 1 := by positivity
  obtain ⟨n, h2, h3⟩ := (hB.and_eventually
    (h1.eventually (gt_mem_nhds (inv_pos.2 hB')))).exists
  have h4 : 0 < ‖QuadraticMixedSusceptibility.product c d n‖ :=
    norm_pos_iff.2 (QuadraticMixedSusceptibility.product_ne_zero c d hnon n)
  rw [norm_inv, inv_lt_inv₀ h4 hB'] at h3
  linarith [le_abs_self B]

end PortraitRigidity
