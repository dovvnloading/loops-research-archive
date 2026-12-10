import QuadraticExteriorGauss
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Complex-coefficient nonrelation for the stabilized exterior series

A rational linear functional on complex coefficients extracts a nonzero
rational relation from any alleged finite complex relation. This is a
formal base-change proof, not an analytic uniformization assertion.
-/

namespace QuadraticExteriorComplex

open PowerSeries QuadraticExteriorGauss
noncomputable section

abbrev CSeries := PowerSeries ℂ

def embed (f : QSeries) : CSeries := PowerSeries.map (algebraMap ℚ ℂ) f

def complexExterior : CSeries := embed exterior

def project (L : ℂ →ₗ[ℚ] ℚ) (f : CSeries) : QSeries :=
  PowerSeries.mk fun k => L (coeff k f)

@[simp] theorem project_coeff (L : ℂ →ₗ[ℚ] ℚ) (f : CSeries) (k : ℕ) :
    coeff k (project L f) = L (coeff k f) := by simp [project]

@[simp] theorem project_zero (L : ℂ →ₗ[ℚ] ℚ) : project L 0 = 0 := by
  ext k
  simp

theorem project_sum {ι : Type*} (L : ℂ →ₗ[ℚ] ℚ) (s : Finset ι) (f : ι → CSeries) :
    project L (∑ j ∈ s, f j) = ∑ j ∈ s, project L (f j) := by
  ext k
  simp only [project_coeff, map_sum]

theorem project_mul_embed (L : ℂ →ₗ[ℚ] ℚ) (f : CSeries) (g : QSeries) :
    project L (f * embed g) = project L f * g := by
  ext k
  rw [project_coeff, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [project_coeff]
  change L (coeff p.1 f * coeff p.2 (PowerSeries.map (algebraMap ℚ ℂ) g)) =
    L (coeff p.1 f) * coeff p.2 g
  rw [PowerSeries.coeff_map]
  simpa [Algebra.smul_def, mul_comm] using (L.map_smul (coeff p.2 g) (coeff p.1 f))

def projectPoly (L : ℂ →ₗ[ℚ] ℚ) (p : Polynomial ℂ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (p.natDegree+1), Polynomial.monomial k (L (p.coeff k))

theorem projectPoly_coeff (L : ℂ →ₗ[ℚ] ℚ) (p : Polynomial ℂ) (k : ℕ) :
    (projectPoly L p).coeff k = L (p.coeff k) := by
  classical
  unfold projectPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      simp [Polynomial.coeff_monomial, hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k), map_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hne : j ≠ k := by omega
    simp [Polynomial.coeff_monomial, hne]

theorem project_poly (L : ℂ →ₗ[ℚ] ℚ) (p : Polynomial ℂ) :
    project L (p:CSeries) = (projectPoly L p:QSeries) := by
  ext k
  simp only [project_coeff, Polynomial.coeff_coe, projectPoly_coeff]

theorem embed_pow (f : QSeries) (n : ℕ) : embed (f^n) = embed f^n := by
  unfold embed
  exact map_pow _ _ _

/-- The actual stabilized series has no finite nonzero polynomial relation
with complex polynomial coefficients. The rational linear functional is
chosen to preserve a specified nonzero top coefficient. -/
theorem no_complex_polynomial_relation (b : ℕ → Polynomial ℂ) (N : ℕ)
    (hb : b (N+1) ≠ 0) :
    (∑ j ∈ Finset.range (N+2), (b j:CSeries)*complexExterior^j) ≠ 0 := by
  classical
  let k := (b (N+1)).natDegree
  have hcoeff : (b (N+1)).coeff k ≠ 0 := by
    change (b (N+1)).leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hb
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ hcoeff
  let a : ℕ → Polynomial ℚ := fun j => projectPoly L (b j)
  have ha : a (N+1) ≠ 0 := by
    intro hz
    have hh : (a (N+1)).coeff k = 1 := (projectPoly_coeff L (b (N+1)) k).trans hL
    rw [hz,Polynomial.coeff_zero] at hh
    exact zero_ne_one hh
  intro hz
  have hs := congrArg (project L) hz
  rw [project_sum,project_zero] at hs
  have ht : ∀ j, project L ((b j:CSeries)*complexExterior^j) =
      (a j:QSeries)*exterior^j := by
    intro j
    rw [complexExterior,← embed_pow,project_mul_embed,project_poly]
  simp only [ht] at hs
  exact no_polynomial_relation a N ha hs

end
end QuadraticExteriorComplex
