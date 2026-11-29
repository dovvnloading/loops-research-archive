import H3NormalizedReturnAtlas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # Nondegenerate holomorphic limits of actual normalized selected graphs

From the power-coordinate inverse obtained by H3NormalizedReturnAtlas,
construct an open source and its analytic proper return, including the
branch point for degree two. No identification of the remaining global
marked geometry is made by this local construction.
-/

namespace H3NormalizedReturnReconstruction

open Set Function Filter
open scoped Topology
open H3NormalizedReturnAtlas
open LoopsQuadraticCylinderCensus LoopsQuadraticInverseHistoryCompactness

noncomputable section

def openDisk : Set ℂ := Metric.ball 0 1

theorem disk_deriv_lower (f : DiskFunction) (M m : ℝ)
    (hb : f ∈ diskBounds M m) (ha : AnalyticOnNhd ℂ (diskExtend f) openDisk)
    (z : ℂ) (hz : z ∈ openDisk) :
    m ≤ ‖deriv (diskExtend f) z‖ := by
  have hd := (ha z hz).differentiableAt.hasDerivAt
  have ht := hd.tendsto_slope.norm
  have hb₀ : ∀ᶠ w in 𝓝[≠] z, w ∈ openDisk :=
    Filter.Eventually.filter_mono
      nhdsWithin_le_nhds
      (show ∀ᶠ w in 𝓝 z, w ∈ openDisk from Metric.isOpen_ball.mem_nhds hz)
  have hn : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
  apply ge_of_tendsto ht
  filter_upwards [hb₀,hn] with w hw hne
  let u : ClosedDisk := ⟨w,Metric.ball_subset_closedBall hw⟩
  let v : ClosedDisk := ⟨z,Metric.ball_subset_closedBall hz⟩
  have hle : m * ‖w-z‖ ≤ ‖diskExtend f w-diskExtend f z‖ := by
    have h := (hb.2 u v).2
    rw [← diskExtend_coe f u,← diskExtend_coe f v] at h
    simpa only [Subtype.dist_eq,dist_eq_norm] using h
  have hpos : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [slope,smul_eq_mul,norm_mul,norm_inv]
  calc
    m ≤ ‖diskExtend f w-diskExtend f z‖/‖w-z‖ := (le_div_iff₀ hpos).mpr hle
    _ = ‖w-z‖⁻¹*‖diskExtend f w-diskExtend f z‖ := by rw [div_eq_mul_inv,mul_comm]

theorem disk_analytic_inverse (f : DiskFunction) (M m : ℝ) (hm : 0 < m)
    (hb : f ∈ diskBounds M m) (ha : AnalyticOnNhd ℂ (diskExtend f) openDisk) :
    IsOpen (diskExtend f '' openDisk) ∧
    AnalyticOnNhd ℂ (Function.invFunOn (diskExtend f) openDisk)
      (diskExtend f '' openDisk) := by
  let h := diskExtend f
  let g := Function.invFunOn h openDisk
  have hinj : InjOn h openDisk := diskBounds_injOn M m hm f hb
  have hne (z : ℂ) (hz : z ∈ openDisk) : deriv h z ≠ 0 := by
    have hl := disk_deriv_lower f M m hb ha z hz
    exact norm_pos_iff.mp (hm.trans_le hl)
  have hopen : IsOpen (h '' openDisk) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [← (ha z hz).hasStrictDerivAt.map_nhds_eq (hne z hz)]
    exact Filter.mem_map.mpr
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) fun w hw => ⟨w,hw,rfl⟩)
  have hdiff : DifferentiableOn ℂ g (h '' openDisk) := by
    rintro _ ⟨z,hz,rfl⟩
    have hleft : LeftInvOn g h openDisk := hinj.leftInvOn_invFunOn
    have hloc : ∀ᶠ w in 𝓝 z, g (h w) = w :=
      Filter.Eventually.mono
        (show ∀ᶠ w in 𝓝 z, w ∈ openDisk from Metric.isOpen_ball.mem_nhds hz)
        (fun _ hw => hleft hw)
    have hd := ((ha z hz).hasStrictDerivAt.to_local_left_inverse (hne z hz) hloc).hasDerivAt
    exact hd.differentiableAt.differentiableWithinAt
  exact ⟨hopen,hdiff.analyticOnNhd hopen⟩

/-- The limiting source is reconstructed from the actual inverse
power-coordinate graph, not assumed to be supplied by an ambient limit. -/
def powerSource (d : ℕ) (f : DiskFunction) : Set ℂ :=
  (fun z : ℂ => z^d) ⁻¹' (diskExtend f '' openDisk)

def powerReturn (d : ℕ) (f : DiskFunction) (z : ℂ) : ℂ :=
  Function.invFunOn (diskExtend f) openDisk (z^d)

theorem power_proper (d : ℕ) (hd : d = 1 ∨ d = 2) :
    IsProperMap (fun z : ℂ => z^d) := by
  rcases hd with rfl | rfl
  · rw [show (fun z : ℂ => z^1) = id by funext z; simp]
    exact isProperMap_id
  · simpa only [add_zero] using quadratic_proper (0 : ℂ)

theorem power_return_reconstruction (d : ℕ) (hd : d = 1 ∨ d = 2)
    (f : DiskFunction) (M m : ℝ) (hm : 0 < m) (hb : f ∈ diskBounds M m)
    (ha : AnalyticOnNhd ℂ (diskExtend f) openDisk) :
    IsOpen (powerSource d f) ∧ (0 : ℂ) ∈ powerSource d f ∧
    AnalyticOnNhd ℂ (powerReturn d f) (powerSource d f) ∧
    MapsTo (powerReturn d f) (powerSource d f) openDisk ∧
    (∀ w ∈ openDisk, ∀ z : ℂ,
      (z ∈ powerSource d f ∧ powerReturn d f z = w) ↔ z^d = diskExtend f w) ∧
    (∀ B : Set ℂ, IsCompact B → B ⊆ openDisk →
      IsCompact (powerSource d f ∩ (powerReturn d f) ⁻¹' B)) := by
  let h := diskExtend f
  let g := Function.invFunOn h openDisk
  have hinj : InjOn h openDisk := diskBounds_injOn M m hm f hb
  have honto : SurjOn h openDisk (h '' openDisk) := fun _ hw => hw
  have hgmap : MapsTo g (h '' openDisk) openDisk := honto.mapsTo_invFunOn
  have hgleft : LeftInvOn g h openDisk := hinj.leftInvOn_invFunOn
  have hgright : RightInvOn g h (h '' openDisk) := honto.rightInvOn_invFunOn
  obtain ⟨ho,hga⟩ := disk_analytic_inverse f M m hm hb ha
  have h0 : h 0 = 0 := (diskExtend_zero f).trans hb.1
  have h0S : (0:ℂ) ∈ powerSource d f := by
    have hd' : d ≠ 0 := by rcases hd with rfl | rfl <;> decide
    change (0:ℂ)^d ∈ h '' openDisk
    rw [zero_pow hd',← h0]
    exact ⟨0,by simp [openDisk],rfl⟩
  have hmap : MapsTo (powerReturn d f) (powerSource d f) openDisk :=
    fun _ hz => hgmap hz
  have hfiber : ∀ w ∈ openDisk, ∀ z : ℂ,
      (z ∈ powerSource d f ∧ powerReturn d f z = w) ↔ z^d = h w := by
    intro w hw z
    constructor
    · rintro ⟨hz,he⟩
      change g (z^d) = w at he
      exact ((hgright hz).symm).trans (congrArg h he)
    · intro he
      exact ⟨⟨w,hw,he.symm⟩,by change g (z^d) = w; rw [he,hgleft hw]⟩
  refine ⟨ho.preimage (continuous_id.pow d),h0S,?_,hmap,hfiber,?_⟩
  · intro z hz
    have h_id : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    have hpow : AnalyticAt ℂ (fun w : ℂ => w^d) z := h_id.pow d
    have hc : AnalyticAt ℂ g ((fun w : ℂ => w^d) z) := hga (z^d) hz
    exact AnalyticAt.comp (g := g) (f := fun w : ℂ => w^d) (x := z) hc hpow
  · intro B hB hBV
    have hC : IsCompact (h '' B) := hB.image_of_continuousOn
      (fun w hw => (ha w (hBV hw)).continuousAt.continuousWithinAt)
    have hp := (power_proper d hd).isCompact_preimage hC
    have he : powerSource d f ∩ (powerReturn d f) ⁻¹' B =
        (fun z : ℂ => z^d) ⁻¹' (h '' B) := by
      ext z
      constructor
      · rintro ⟨hz,hzb⟩
        exact ⟨powerReturn d f z,hzb,
          ((hfiber _ (hBV hzb) z).mp ⟨hz,rfl⟩).symm⟩
      · rintro ⟨w,hw,he⟩
        obtain ⟨hz,hr⟩ := (hfiber w (hBV hw) z).mpr he.symm
        exact ⟨hz,by simpa only [Set.mem_preimage,hr] using hw⟩
    rw [he]
    exact hp

/-- The selected source is exactly the power source at every finite
checkpoint. This identification uses both directions of the physical
fiber relation and the actual normalized return's image inclusion. -/
theorem selected_source_eq_power (R : SelectedReturn) (f : DiskFunction)
    (h : R.realizes f) : R.source = powerSource R.degree f := by
  rcases h with ⟨_,_,_,_,_,_,hmap,_,_,hfiber⟩
  ext z
  constructor
  · intro hz
    exact ⟨R.map z,hmap hz,((hfiber _ (hmap hz) z).mp ⟨hz,rfl⟩).symm⟩
  · rintro ⟨w,hw,he⟩
    exact ((hfiber w hw z).mpr he.symm).1

theorem selected_map_eq_power (R : SelectedReturn) (f : DiskFunction)
    (h : R.realizes f) (M m : ℝ) (hm : 0 < m) (hb : f ∈ diskBounds M m) :
    EqOn R.map (powerReturn R.degree f) R.source := by
  have hinj := diskBounds_injOn M m hm f hb
  rcases h with ⟨_,_,_,_,_,_,hmap,_,_,hfiber⟩
  intro z hz
  have he := (hfiber _ (hmap hz) z).mp ⟨hz,rfl⟩
  change R.map z = Function.invFunOn (diskExtend f) (Metric.ball 0 1) (z^R.degree)
  rw [he,hinj.leftInvOn_invFunOn (hmap hz)]

/-- Each labeled limiting graph yields an actual open analytic return
with the same chosen local degree. In particular the limit need not be
a polynomial of a fixed finite depth. -/
theorem normalized_graph_limits_are_proper
    (R : ℕ → ℕ → SelectedReturn)
    (d : ℕ → ℕ) (hd : ∀ k, d k = 1 ∨ d k = 2)
    (hdegree : ∀ j k, (R j k).degree = d k)
    (h : H3_UNIFORM_MARKED_ANALYTIC_ADMISSIBILITY R) :
    ∃ (f : ℕ → ℕ → DiskFunction) (g : ℕ → DiskFunction) (φ : ℕ → ℕ),
      StrictMono φ ∧ (∀ j k, (R j k).realizes (f j k)) ∧
      Tendsto (fun j => f (φ j)) atTop (𝓝 g) ∧
      (∀ j k, (R j k).source = powerSource (d k) (f j k)) ∧
      ∀ k, IsOpen (powerSource (d k) (g k)) ∧
        (0:ℂ) ∈ powerSource (d k) (g k) ∧
        AnalyticOnNhd ℂ (powerReturn (d k) (g k)) (powerSource (d k) (g k)) ∧
        MapsTo (powerReturn (d k) (g k)) (powerSource (d k) (g k)) openDisk ∧
        (∀ w ∈ openDisk, ∀ z : ℂ,
          (z ∈ powerSource (d k) (g k) ∧ powerReturn (d k) (g k) z = w) ↔
            z^(d k) = diskExtend (g k) w) ∧
        (∀ B : Set ℂ, IsCompact B → B ⊆ openDisk →
          IsCompact (powerSource (d k) (g k) ∩ (powerReturn (d k) (g k)) ⁻¹' B)) := by
  obtain ⟨f,g,φ,hφ,hf,hl,hg⟩ := normalized_graph_compactness_of_uniform R h
  refine ⟨f,g,φ,hφ,hf,hl,?_,?_⟩
  · intro j k
    rw [← hdegree j k]
    exact selected_source_eq_power _ _ (hf j k)
  · intro k
    obtain ⟨ha,_,_,M,m,hm,_,hb⟩ := hg k
    exact power_return_reconstruction _ (hd k) _ M m hm hb ha

end
end H3NormalizedReturnReconstruction
