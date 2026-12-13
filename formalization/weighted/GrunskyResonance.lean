import DyadicFaberOperator
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Actual Faber pullback algebra and strong operator saturation

The exact formal quadratic germ and its normalized Faber polynomial
evaluation are used here. The Hilbert statements are formulated separately
from the analytic identification with the Mandelbrot harmonic measure.
-/
namespace GrunskyResonance

open Finset Filter DyadicFaberOperator
open scoped BigOperators Topology ENNReal Classical

noncomputable section

def orbitQ (n : ℕ) : CP :=
  (LoopsQuadraticTransversality.orbitPoly (n+1)).map (Int.castRingHom ℚ)

theorem orbitQ_monic (n : ℕ) : (orbitQ n).Monic :=
  (LoopsQuadraticTransversality.orbitPoly_monic_degree n).1.map _

theorem orbitQ_degree (n : ℕ) : (orbitQ n).natDegree=2^n := by
  unfold orbitQ
  rw [(LoopsQuadraticTransversality.orbitPoly_monic_degree n).1.natDegree_map,
    (LoopsQuadraticTransversality.orbitPoly_monic_degree n).2]

theorem orbitQ_actual (c : ℂ) (n : ℕ) :
    Polynomial.aeval c (orbitQ n)=LoopsQuadraticTransversality.orbit c (n+1) := by
  unfold orbitQ
  rw [Polynomial.aeval_def,Polynomial.eval₂_map]
  have he : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)=Int.castRingHom ℂ := by
    ext z
    simp
  rw [he]
  exact LoopsQuadraticTransversality.orbitPoly_aeval c (n+1)

/-- This is a single rational polynomial in the actual parameter. -/
def liftPoly (q n : ℕ) : CP := (faber q).eval (orbitQ n)

theorem liftPoly_actual (c : ℂ) (q n : ℕ) :
    Polynomial.aeval c (liftPoly q n) =
      (faber q).eval₂ (Polynomial.aeval c).toRingHom
        (LoopsQuadraticTransversality.orbit c (n+1)) := by
  rw [← orbitQ_actual c n,liftPoly]
  exact (Polynomial.eval₂_at_apply (Polynomial.aeval c).toRingHom (orbitQ n)).symm

theorem liftPoly_expansion (q n : ℕ) :
    liftPoly q n = (orbitQ n)^q +
      ∑ i ∈ range q, (faber q).coeff i*(orbitQ n)^i := by
  unfold liftPoly
  rw [Polynomial.eval_eq_sum_range' (show (faber q).natDegree<q+1 by
    have h := faber_degree_bound q; omega),sum_range_succ,faber_top,one_mul,add_comm]

theorem liftPoly_monic_degree (q n : ℕ) :
    (liftPoly q n).Monic ∧ (liftPoly q n).natDegree=q*2^n := by
  cases q with
  | zero => simp [liftPoly,faber_zero]
  | succ q =>
    rw [liftPoly_expansion]
    have hmon := (orbitQ_monic n).pow (q+1)
    have hd : ((orbitQ n)^(q+1)).natDegree=(q+1)*2^n := by
      rw [(orbitQ_monic n).natDegree_pow,orbitQ_degree]
    have hpos : 0<(2:ℕ)^n := by positivity
    have hs : (∑ i ∈ range (q+1),
        (faber (q+1)).coeff i*(orbitQ n)^i).natDegree < (q+1)*2^n := by
      have h := Polynomial.natDegree_sum_le_of_forall_le (range (q+1))
        (fun i => (faber (q+1)).coeff i*(orbitQ n)^i)
        (n := (q+1)*2^n-1) (fun i hi => by
          have hri := mem_range.mp hi
          have hweight := faber_weighted (q+1) i hri.le
          have hm := Polynomial.natDegree_mul_le
            (p := (faber (q+1)).coeff i) (q := (orbitQ n)^i)
          have hp := Polynomial.natDegree_pow_le (p := orbitQ n) (n := i)
          rw [orbitQ_degree] at hp
          have he : ((faber (q+1)).coeff i).natDegree + i*2^n < (q+1)*2^n := by
            have hgap : q+1-i ≤ (q+1-i)*2^n := by
              simpa using Nat.mul_le_mul_left (q+1-i) (show 1≤(2:ℕ)^n by omega)
            have hlt : ((faber (q+1)).coeff i).natDegree < q+1-i := by omega
            have hsum : i*2^n+(q+1-i)*2^n=(q+1)*2^n := by
              rw [← Nat.add_mul,Nat.add_sub_of_le hri.le]
            omega
          omega)
      have hh : 0<(q+1)*2^n := by positivity
      omega
    exact ⟨hmon.add_of_left (Polynomial.degree_lt_degree (by rwa [hd])),
      (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [hd])).trans hd⟩

/-! ## The exact formal quadratic functional equation. -/

def smallB : PS := PowerSeries.mk DyadicGrunskySidebands.dyn

def dilate : PS →ₐ[CP] PS :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (by decide : (2:ℕ)≠0))

theorem dilate_coeff (f : PS) (n : ℕ) :
    PowerSeries.coeff n (dilate f)=if n%2=0 then PowerSeries.coeff (n/2) f else 0 := by
  unfold dilate
  rw [PowerSeries.coe_substAlgHom,PowerSeries.coeff_subst_X_pow (by decide : (2:ℕ)≠0)]
  by_cases h : n%2=0
  · have hd : 2∣n := Nat.dvd_of_mod_eq_zero h
    simp [h,hd]
  · have hd : ¬2∣n := fun hh => h (Nat.mod_eq_zero_of_dvd hh)
    simp [h,hd]

theorem B_is_dilate : B=dilate smallB := by
  apply PowerSeries.ext
  intro n
  rw [dilate_coeff]
  simp only [B,smallB,PowerSeries.coeff_mk]

theorem smallB_square :
    smallB^2+PowerSeries.C (Polynomial.X:CP)*PowerSeries.X=dilate smallB := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    simp [smallB,pow_two,PowerSeries.coeff_mul,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X,dilate_coeff,DyadicGrunskySidebands.dyn_zero]
  | succ n =>
    rw [map_add,pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_X,dilate_coeff]
    simp only [smallB,PowerSeries.coeff_mk]
    rw [sum_range_succ,sum_range_succ']
    simp only [Nat.sub_self,DyadicGrunskySidebands.dyn_zero,one_mul,mul_one,Nat.sub_zero]
    have hsum : (∑ i ∈ range n, DyadicGrunskySidebands.dyn (i+1)*
        DyadicGrunskySidebands.dyn (n+1-(i+1))) =
        ∑ i ∈ range n, DyadicGrunskySidebands.dyn (i+1)*DyadicGrunskySidebands.dyn (n-i) := by
      apply sum_congr rfl
      intro i hi
      rw [show n+1-(i+1)=n-i by omega]
    rw [hsum]
    have h := DyadicGrunskySidebands.dyn_succ n
    have hC : (Polynomial.C (1/2:ℚ):CP)*2=1 := by norm_num
    have he : 2*DyadicGrunskySidebands.dyn (n+1) =
        (if (n+1)%2=0 then DyadicGrunskySidebands.dyn ((n+1)/2) else 0) -
        (∑ i ∈ range n, DyadicGrunskySidebands.dyn (i+1)*DyadicGrunskySidebands.dyn (n-i)) -
        (if n=0 then Polynomial.X else 0) := by
      calc
        _ = (Polynomial.C (1/2:ℚ)*2)*
            ((if (n+1)%2=0 then DyadicGrunskySidebands.dyn ((n+1)/2) else 0) -
            (∑ i ∈ range n, DyadicGrunskySidebands.dyn (i+1)*DyadicGrunskySidebands.dyn (n-i)) -
            (if n=0 then Polynomial.X else 0)) := by rw [h]; ring
        _ = _ := by rw [hC,one_mul]
    by_cases hn : n=0
    · subst n; simp at he ⊢; linear_combination he
    · have hn' : n+1≠1 := by omega
      simp [hn,hn',Ne.symm hn'] at he ⊢
      linear_combination he

theorem B_functional : B^2+PowerSeries.C (Polynomial.X:CP)*PowerSeries.X^2=dilate B := by
  have h := congrArg dilate smallB_square
  simp only [map_add,map_pow,map_mul,← B_is_dilate] at h
  have hC (a : CP) : dilate (PowerSeries.C a)=PowerSeries.C a := by
    exact (dilate.commutes a)
  have hX : dilate PowerSeries.X=PowerSeries.X^2 := by
    unfold dilate
    rw [PowerSeries.coe_substAlgHom,PowerSeries.subst_X (.X_pow (by decide : (2:ℕ) ≠ 0))]
  rw [hC,hX] at h
  exact h

/-! ## Hilbert saturation: coefficientwise limits become strong limits. -/

abbrev L2 (I : Type*) := lp (fun _ : I => ℂ) 2

def head {I : Type*} (s : Finset I) (x : L2 I) : L2 I :=
  ∑ i ∈ s, lp.single 2 i (x i)

theorem head_energy {I : Type*} (s : Finset I) (x : L2 I) :
    ‖x-head s x‖^2=‖x‖^2-∑ i ∈ s, ‖x i‖^2 := by
  have h := lp.norm_compl_sum_single (p := (2:ℝ≥0∞)) (by norm_num) x s
  simpa [head,Real.rpow_two] using h

theorem head_tendsto {I : Type*} (s : Finset I) (u : ℕ → L2 I) (v : L2 I)
    (hc : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => head s (u n)) atTop (𝓝 (head s v)) := by
  unfold head
  apply tendsto_finsetSum
  intro i hi
  exact ((lp.isometry_single (p := (2:ℝ≥0∞)) (E := fun _ : I => ℂ) i).continuous.tendsto _).comp
    (hc i)

theorem energy_tendsto {I : Type*} (s : Finset I) (u : ℕ → I → ℂ) (v : I → ℂ)
    (hc : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => ∑ i ∈ s, ‖u n i‖^2) atTop (𝓝 (∑ i ∈ s, ‖v i‖^2)) :=
  tendsto_finsetSum s (fun i _ => (hc i).norm.pow 2)

theorem head_approx {I : Type*} (v : L2 I) {ε : ℝ} (he : 0<ε) :
    ∃ s : Finset I, ‖v-head s v‖<ε := by
  have h := lp.hasSum_single (p := (2:ℝ≥0∞)) (by norm_num) v
  have hevent := (Metric.tendsto_nhds.mp h) ε he
  obtain ⟨s,hs⟩ := hevent.exists
  exact ⟨s,by simpa [dist_eq_norm,head,norm_sub_rev] using hs⟩

/-- A square-summable limit whose full norm exhausts the asymptotic
norm budget cannot lose energy at moving indices. -/
theorem strong_of_coordinate_saturation {I : Type*} (u : ℕ → L2 I) (v : L2 I)
    (hc : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)))
    (hb : ∀ η : ℝ, 0<η → ∀ᶠ n in atTop, ‖u n‖^2≤‖v‖^2+η) :
    Tendsto u atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  let δ : ℝ := ε/4
  have hd : 0<δ := by dsimp [δ]; linarith
  obtain ⟨s,hsv⟩ := head_approx v hd
  have hvsq : ‖v-head s v‖^2<δ^2 := by
    exact pow_lt_pow_left₀ hsv (norm_nonneg _) (by decide)
  rw [head_energy] at hvsq
  have hmass := energy_tendsto s (fun n i => u n i) (fun i => v i) hc
  have hmassE : ∀ᶠ n in atTop,
      ∑ i ∈ s, ‖v i‖^2 - δ^2 < ∑ i ∈ s, ‖u n i‖^2 := by
    exact hmass.eventually (Ioi_mem_nhds (by nlinarith [sq_pos_of_pos hd]))
  have hhead := (Metric.tendsto_nhds.mp (head_tendsto s u v hc)) δ hd
  filter_upwards [hmassE,hb (δ^2) (sq_pos_of_pos hd),hhead] with n hmassN hbudget hheadN
  have htail : ‖u n-head s (u n)‖^2<3*δ^2 := by
    rw [head_energy]
    linarith
  have ht : ‖u n-head s (u n)‖<2*δ := by
    by_contra! hh
    have hsq := pow_le_pow_left₀ (by positivity : 0≤2*δ) hh 2
    nlinarith [sq_pos_of_pos hd]
  have hhd : ‖head s (u n)-head s v‖<δ := by simpa [dist_eq_norm] using hheadN
  rw [dist_eq_norm]
  calc
    ‖u n-v‖ = ‖(u n-head s (u n))+(head s (u n)-head s v)+(head s v-v)‖ := by congr 1; abel
    _ ≤ ‖u n-head s (u n)‖+‖head s (u n)-head s v‖+‖head s v-v‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by rw [norm_sub_rev (head s v) v]; dsimp [δ] at *; linarith

theorem l2_norm_lower_from_packets {I : Type*} (v : L2 I) (B : ℝ) (hB : 0≤B)
    (h : ∀ s : Finset I, ∑ i ∈ s, ‖v i‖^2≤B^2) : ‖v‖≤B := by
  have hs : HasSum (fun i : I => ‖v i‖^2) (‖v‖^2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (p := (2:ℝ≥0∞)) (by norm_num) v
  have he : ‖v‖^2≤B^2 := le_of_tendsto' hs h
  nlinarith [norm_nonneg v]

/-- For a bounded operator it suffices to identify finite limiting
packets of the output on normalized escaping test vectors. -/
theorem operator_lower_from_packets {I J : Type*}
    (T : L2 I →L[ℂ] L2 J) (x : ℕ → L2 I) (a : ℝ) (ha : 0≤a)
    (hx : Tendsto (fun n => ‖x n‖) atTop (𝓝 a))
    (v : L2 J) (e : ℕ → J → ℂ)
    (hc : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (v j)))
    (he : ∀ n (s : Finset J), ∑ j ∈ s, ‖e n j‖^2≤‖T (x n)‖^2) :
    ‖v‖≤‖T‖*a := by
  apply l2_norm_lower_from_packets v _ (mul_nonneg (norm_nonneg _) ha)
  intro s
  have hr : Tendsto (fun n => (‖T‖*‖x n‖)^2) atTop (𝓝 ((‖T‖*a)^2)) :=
    (hx.const_mul ‖T‖).pow 2
  exact le_of_tendsto_of_tendsto' (energy_tendsto s e v hc) hr (fun n =>
    (he n s).trans (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x n)) 2))

/-- Finite phase masks: if the mask tends to one on a retained
frequency packet, it cannot change any identified packet limit. -/
theorem finite_mask_preserves_limit {I : Type*} (s : Finset I)
    (mask value : ℕ → I → ℂ) (v : I → ℂ)
    (hm : ∀ i∈s, Tendsto (fun n => mask n i) atTop (𝓝 1))
    (hv : ∀ i∈s, Tendsto (fun n => value n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => ∑ i ∈ s, mask n i*value n i) atTop (𝓝 (∑ i ∈ s, v i)) := by
  have h := tendsto_finsetSum s (fun i hi => (hm i hi).mul (hv i hi))
  simpa using h

/-! ## Quantitative concentration of polynomial peaking weights. -/

open MeasureTheory Set

theorem peak_measure_upper {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (s : Set X) (hs : MeasurableSet s) (hf : Integrable f μ)
    (a : ℝ) (ha : ∀ x∈s, f x≤a) :
    ∫ x in s, f x ∂μ ≤ μ.real s*a := by
  have h := setIntegral_mono_on hf.integrableOn (integrable_const a).integrableOn hs ha
  simpa [setIntegral_const,smul_eq_mul] using h

theorem peak_measure_lower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (s : Set X) (hs : MeasurableSet s) (hf : Integrable f μ)
    (a : ℝ) (ha : ∀ x∈s, a≤f x) :
    μ.real s*a ≤ ∫ x in s, f x ∂μ := by
  have h := setIntegral_mono_on (integrable_const a).integrableOn hf.integrableOn hs ha
  simpa [setIntegral_const,smul_eq_mul] using h

/-- Quantitative peaking bound after normalization; the ratio tends
to zero exponentially when 0≤r<s. -/
theorem peak_ratio_bound {A B C D r s : ℝ} (hA : 0≤A) (hB : 0<B)
    (hC : 0≤C) (hD : 0<D) (hr : 0≤r) (hs : 0<s) (L : ℕ)
    (hupper : A≤C*r^L) (hlower : D*s^L≤B) :
    A/B≤(C/D)*(r/s)^L := by
  have hpos : 0<D*s^L := by positivity
  calc
    A/B ≤ (C*r^L)/B := div_le_div_of_nonneg_right hupper hB.le
    _ ≤ (C*r^L)/(D*s^L) := div_le_div_of_nonneg_left (by positivity) hpos hlower
    _ = _ := by
      rw [div_pow]
      field_simp
      <;> ring

/-- The exact strong defect when a norm-preserving sequence has a weak limit
of smaller norm. The analytic application identifies the lost norm with the
filled Julia Dirichlet form. -/
theorem weak_norm_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : ℕ → E) (v : E) (N : ℝ) (hn : ∀ n, ‖u n‖^2=N)
    (hi : Tendsto (fun n => (inner ℂ (u n) v).re) atTop (𝓝 (‖v‖^2))) :
    Tendsto (fun n => ‖u n-v‖^2) atTop (𝓝 (N-‖v‖^2)) := by
  have hc : Tendsto (fun _ : ℕ => N) atTop (𝓝 N) := tendsto_const_nhds
  have hv : Tendsto (fun _ : ℕ => ‖v‖^2) atTop (𝓝 (‖v‖^2)) := tendsto_const_nhds
  have h := (hc.sub (hi.const_mul 2)).add hv
  have he : (fun n => ‖u n-v‖^2) =
      fun n => N-2*(inner ℂ (u n) v).re+‖v‖^2 := by
    funext n
    rw [norm_sub_sq (𝕜:=ℂ),hn]
  rw [he]
  convert h using 1
  ring

/-- Every fixed finite frequency window misses precisely the limiting
complement mass. This does not interchange the frequency and parameter limits. -/
theorem tail_defect_limit {I : Type*} (u : ℕ → L2 I) (v : L2 I) (N : ℝ)
    (hn : ∀ n, ‖u n‖^2=N)
    (hc : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) (s : Finset I) :
    Tendsto (fun n => ‖u n-head s (u n)‖^2)
      atTop (𝓝 (N-∑ i ∈ s, ‖v i‖^2)) := by
  have hN : Tendsto (fun _ : ℕ => N) atTop (𝓝 N) := tendsto_const_nhds
  have h := hN.sub (energy_tendsto s (fun n i => u n i) (fun i => v i) hc)
  simpa only [head_energy,hn] using h

end
end GrunskyResonance
