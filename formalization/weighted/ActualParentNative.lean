import ParentWaveNativeWaveIn
import ActualParentExponential

/-!
# The exact optimum and geometric rate for literal physical ideal waves

The independent ideal completion, actual every-collar definition, full
Borel wave class, and within-disk homotopies are instantiated on the
original quadratic target of radius `2⁻ᵖ`. Their complete supremum is
proved equal to the unchanged physical parent optimum before importing
the evaluated limit or its quantitative rate.
-/

namespace ActualParentNative

open Set Filter Metric MarkedSlitTransport SlitWaveModulus
open ParentWaveIdealBanks ParentWaveNativeWave ParentWaveNativeWaveIn
open ParentWaveNativeClassIn ParentWaveThinReference
open ActualParentSupremum ActualParentMarks ActualParentRate ActualParentExact ActualParentExponential
open NearTwoTip NearTwoShooting LoopsLimitingCrestParameter LimitingCrestQuadraticReturn
open scoped Topology ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The entire actual ideal base lies in the original physical target
at every constructed period. All bounds use the literal critical orbit. -/
theorem physical_leftBase_in_disk {p : ℕ} (hp : 17 ≤ p) {c k : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    ∀ q ∈ leftBase (physicalMarking hp hc hk hroot),
      q.1 ∈ ball (0:ℂ) ((1/2:ℝ)^p) := by
  have hleft : |actualCuts c p 0| ≤ 1 := by
    have he := abs_lt.mp (actualCuts_error_lt hp hc hk hroot 0)
    obtain ⟨h2l,h2u,-,-,-,-⟩ := limit_cut_boxes hk
    change -(1/100:ℝ) < actualCuts c p 0-criticalOrbit k 2 ∧
      actualCuts c p 0-criticalOrbit k 2 < 1/100 at he
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : |(physicalMarking hp hc hk hroot).left| ≤ criticalValue c p := by
    change |physicalCuts c p 0| ≤ criticalValue c p
    rw [← physicalCuts_scale hc.2.1.ne' 0,abs_mul,abs_of_pos hc.2.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hleft hc.2.1.le
  have hr : |(physicalMarking hp hc hk hroot).right| ≤ criticalValue c p := by
    change |criticalValue c p| ≤ criticalValue c p
    rw [abs_of_pos hc.2.1]
  have hR : criticalValue c p < (1/2:ℝ)^p := by
    have hpow : (2:ℝ)^17 ≤ 2^p := pow_le_pow_right₀ (by norm_num) hp
    have hrad := targetRadius_lower hc
    have hn : 1 < targetRadius c p := by norm_num at hpow; linarith
    simpa only [one_mul] using (lt_div_iff₀ hc.2.1).mp hn
  exact leftBase_project_mem_ball _ hl hr hR

/-- The complete independent native-wave optimum on the original small
physical disk, with every homotopy required to stay inside that disk. -/
def physicalNativeWidth {p : ℕ} (hp : 17 ≤ p) {c k : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hroot : relation k = 0) : ENNReal :=
  nativeWidthIn (physicalMarking hp hc hk hroot) (ball (0:ℂ) ((1/2:ℝ)^p))

/-- Equality is proved for the literal full wave classes, before taking
their moduli or suprema. -/
theorem physical_parentWave_iff_exists_nativeWave {p : ℕ} (hp : 17 ≤ p) {c k : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hroot : relation k = 0)
    (Γ : Set Curve) :
    ParentWave (physicalMarking hp hc hk hroot) (ball (0:ℂ) ((1/2:ℝ)^p)) Γ ↔
      ∃ Ξ : Set IdealCurve,
        NativeWaveIn (physicalMarking hp hc hk hroot) (ball (0:ℂ) ((1/2:ℝ)^p)) Ξ ∧
          projectFamily Ξ = Γ := by
  constructor
  · intro hΓ
    exact exists_nativeWaveIn hΓ isOpen_ball (convex_ball _ _)
      (physical_leftBase_in_disk hp hc hk hroot)
      (fun _ hγ => physical_parent_disk_class hp hc hk hroot hγ)
  · rintro ⟨Ξ,hΞ,rfl⟩
    exact hΞ.project_parentWave

/-- The independently specified native physical optimum equals the
repository's unchanged canonical physical object at every period. -/
theorem physicalNativeWidth_eq_physical {p : ℕ} (hp : 17 ≤ p) {c k : ℝ}
    (hc : ActualTip p c) (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    physicalNativeWidth hp hc hk hroot = physicalParentWidth hp hc hk hroot := by
  exact nativeWidthIn_eq_parent_width _ _ isOpen_ball (convex_ball _ _)
    (physical_leftBase_in_disk hp hc hk hroot)
    (fun _ hγ => physical_parent_disk_class hp hc hk hroot hγ)

/-- Exact elliptic value of the limiting full ideal-wave optimum. -/
theorem limiting_nativeWidth_eq_coefficient (k : ℝ) (hk : k ∈ parameterInterval) :
    nativeWidth (limitMarking k hk) = ENNReal.ofReal (limitCoefficient k) := by
  rw [nativeWidth_eq_parent_width]
  exact limitingParentWidth_eq_coefficient k hk

/-- The maximum is realized by a complete Borel ideal wave in the actual
every-collar class, not merely approached by selected finite families. -/
theorem limiting_nativeWidth_attained (k : ℝ) (hk : k ∈ parameterInterval) :
    ∃ Ξ : Set IdealCurve,NativeWave (limitMarking k hk) Ξ ∧
      modulus (nativeTraces Ξ) = ENNReal.ofReal (limitCoefficient k) := by
  obtain ⟨Γ,hΓ,hmod⟩ := limitingParentWidth_attained k hk
  refine ⟨liftFamily hΓ,liftFamily_nativeWave hΓ,?_⟩
  rw [nativeTraces_eq,projectFamily_liftFamily,hmod,limitingParentWidth_eq_coefficient]

/-- The literal native physical widths converge to the explicitly
evaluated optimum along every actual parameter sequence. -/
theorem physical_native_optimum_converges {k : ℝ}
    (hk : k ∈ parameterInterval) (hroot : relation k = 0) (c : ℕ → ℝ)
    (hc : ∀ n,ActualTip (n+17) (c n)) :
    Tendsto (fun n => (physicalNativeWidth (by omega : 17 ≤ n+17) (hc n) hk hroot).toReal)
      atTop (𝓝 (limitCoefficient k)) := by
  simpa only [physicalNativeWidth_eq_physical] using
    physical_parent_optimum_converges_to_explicit hk hroot c hc

/-- The same exact native limit for the uniquely named canonical F16
signed-chart sequence. -/
theorem canonical_physical_native_optimum_converges {k : ℝ}
    (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    Tendsto (fun n => (physicalNativeWidth (by omega : 17 ≤ n+17)
      (ActualParentSelection.canonicalSequence_actual n) hk hroot).toReal)
        atTop (𝓝 (limitCoefficient k)) := by
  simpa only [physicalNativeWidth_eq_physical] using
    canonical_physical_parent_optimum_converges_to_explicit hk hroot

/-- The independent full native physical optima have the proved geometric
error in the literal period, uniformly over all actual parameters. -/
theorem physical_native_exponential_error {k : ℝ}
    (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    ∃ C : ℝ,0 < C ∧ ∃ (N : ℕ) (_hN : 30 ≤ N),
      ∀ (p : ℕ) (hp : N ≤ p) (c : ℝ) (hc : ActualTip p c),
        |(physicalNativeWidth (by omega : 17 ≤ p) hc hk hroot).toReal-limitCoefficient k| ≤
          C*((Real.sqrt (2:ℝ))⁻¹)^p := by
  simpa only [physicalNativeWidth_eq_physical] using physical_parent_exponential_error hk hroot

/-- The quantitative native theorem for the archive's named canonical
parameter, with its proved selection link retained in the statement. -/
theorem canonical_native_exponential_error {k : ℝ}
    (hk : k ∈ parameterInterval) (hroot : relation k = 0) :
    ∃ C : ℝ,0 < C ∧ ∃ (N : ℕ) (_hN : 30 ≤ N),
      ∀ (p : ℕ) (hp : N ≤ p),
        |(physicalNativeWidth (by omega : 17 ≤ p)
          (ActualParentSelection.canonicalParameter_actual p (by omega)) hk hroot).toReal-
            limitCoefficient k| ≤ C*((Real.sqrt (2:ℝ))⁻¹)^p := by
  simpa only [physicalNativeWidth_eq_physical] using canonical_parent_exponential_error hk hroot

end
end ActualParentNative
