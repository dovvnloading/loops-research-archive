import NecklaceCollarAction

/-!
# Algebraic genealogy and the entropy barrier

The secants and the three-visit band are about actual critical polynomials.
The finite flow theorem bounds the fraction of bad descendants, independently
of any asserted conformal realization of the genealogy (GENEALOGY.md).
-/
namespace NecklaceGenealogy

open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators
open LoopsQuadraticTransversality AlgebraicNecklaces NecklaceCollarAction
noncomputable section
set_option maxHeartbeats 1500000

def transportPoly (n : ℕ) : ℤ[X] := orbitPoly (n+1) - C 16

theorem transport_root_iff (c : ℂ) (n : ℕ) :
    aeval c (transportPoly n) = 0 ↔ orbit c (n+1) = 16 := by
  simp only [transportPoly,map_sub,orbitPoly_aeval,aeval_C,map_ofNat,sub_eq_zero]

theorem transport_monic_degree (n : ℕ) :
    (transportPoly n).Monic ∧ (transportPoly n).natDegree = 2^n := by
  obtain ⟨hm,hd⟩ := orbitPoly_monic_degree n
  have hlt : (C (16:ℤ)).natDegree < (orbitPoly (n+1)).natDegree := by
    rw [natDegree_C,hd]
    positivity
  unfold transportPoly
  exact ⟨hm.sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- The genuine divided difference, computed without division even on the diagonal. -/
def secant (c q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (orbit c n + orbit q n)*secant c q n+1

theorem secant_identity (c q : ℂ) (n : ℕ) :
    orbit c n-orbit q n = (c-q)*secant c q n := by
  induction n with
  | zero => simp [orbit,secant]
  | succ n ih =>
    change orbit c n^2+c-(orbit q n^2+q) =
      (c-q)*((orbit c n+orbit q n)*secant c q n+1)
    calc
      _ = (orbit c n-orbit q n)*(orbit c n+orbit q n)+(c-q) := by ring
      _ = _ := by rw [ih]; ring

theorem parent_child_secant (p q : ℂ) (n : ℕ)
    (hp : orbit p (n+1)=16) (hq : orbit q (n+2)=16) :
    (p-q)*secant p q (n+2)=240+p := by
  calc
    _ = orbit p (n+2)-orbit q (n+2) := (secant_identity p q _).symm
    _ = _ := by rw [hq]; change orbit p (n+1)^2+p-16=240+p; rw [hp]; ring

theorem root_sixteen_bound (p : ℂ) (n : ℕ) (hp : orbit p (n+1)=16) :
    ‖p‖ ≤ 16 := by
  have h := parameter_le_escaped p n (by rw [hp]; norm_num)
  simpa [hp] using h

theorem parent_child_product_bounds (p q : ℂ) (n : ℕ)
    (hp : orbit p (n+1)=16) (hq : orbit q (n+2)=16) :
    224 ≤ ‖p-q‖*‖secant p q (n+2)‖ ∧
      ‖p-q‖*‖secant p q (n+2)‖ ≤ 256 := by
  have he := congrArg (fun z : ℂ => ‖z‖) (parent_child_secant p q n hp hq)
  rw [norm_mul] at he
  have hb := root_sixteen_bound p n hp
  have hu := norm_add_le (240:ℂ) p
  have hl := norm_sub_le ((240:ℂ)+p) p
  rw [add_sub_cancel_right] at hl
  norm_num at hu hl
  constructor <;> linarith only [he,hb,hu,hl]

theorem parent_child_secant_ne_zero (p q : ℂ) (n : ℕ)
    (hp : orbit p (n+1)=16) (hq : orbit q (n+2)=16) :
    secant p q (n+2) ≠ 0 := by
  intro h
  have hb := (parent_child_product_bounds p q n hp hq).1
  rw [h,norm_zero,mul_zero] at hb
  norm_num at hb

theorem reciprocal_secant_charge (p q : ℂ) (n : ℕ)
    (hp : orbit p (n+1)=16) (hq : orbit q (n+2)=16) :
    (224/‖secant p q (n+2)‖)^2 ≤ dist p q ^2 := by
  have hpos := norm_pos_iff.mpr (parent_child_secant_ne_zero p q n hp hq)
  have hlo := (div_le_iff₀ hpos).mpr (parent_child_product_bounds p q n hp hq).1
  rw [dist_eq_norm]
  exact pow_le_pow_left₀ (by positivity) hlo 2

/-- The child's whole exterior belongs to the parent's escape chart. -/
theorem child_predecessor_gt_three (c : ℂ) (n : ℕ)
    (h : 16 ≤ ‖orbit c (n+2)‖) : 3 < ‖orbit c (n+1)‖ := by
  by_contra! hle
  have hc : ‖c‖ ≤ 3 := by
    by_cases hc : 2 ≤ ‖c‖
    · exact (parameter_le_orbit c hc n).trans hle
    · linarith
  have hu := norm_add_le (orbit c (n+1)^2) c
  rw [norm_pow] at hu
  change 16 ≤ ‖orbit c (n+1)^2+c‖ at h
  have hsq := pow_le_pow_left₀ (norm_nonneg (orbit c (n+1))) hle 2
  linarith only [h,hu,hc,hsq]

theorem child_parameter_bound (c : ℂ) (n : ℕ) (h : orbit c (n+2)=16) :
    ‖c‖ ≤ 5 := by
  have h16 : 16 ≤ ‖orbit c (n+2)‖ := by rw [h]; norm_num
  have hz := child_predecessor_gt_three c n h16
  have hc := parameter_le_escaped c n (by linarith : 2 < ‖orbit c (n+1)‖)
  have he : orbit c (n+1)^2=(16:ℂ)-c := by
    change orbit c (n+1)^2+c=16 at h
    linear_combination h
  have hn := norm_sub_le (16:ℂ) c
  rw [← he,norm_pow] at hn
  norm_num at hn
  have hs := pow_le_pow_left₀ (norm_nonneg c) hc 2
  by_contra! hbad
  have hm := mul_pos (sub_pos.mpr hbad) (show 0 < ‖c‖+4 by positivity)
  nlinarith only [hm,hs,hn]

theorem child_predecessor_squared_bounds (c : ℂ) (n : ℕ)
    (h : orbit c (n+2)=16) :
    11 ≤ ‖orbit c (n+1)‖^2 ∧ ‖orbit c (n+1)‖^2 ≤ 21 := by
  have hc := child_parameter_bound c n h
  have he : orbit c (n+1)^2=(16:ℂ)-c := by
    change orbit c (n+1)^2+c=16 at h
    linear_combination h
  have hu := norm_sub_le (16:ℂ) c
  have hl := norm_sub_norm_le (16:ℂ) c
  rw [← he,norm_pow] at hu hl
  norm_num at hu hl
  constructor <;> linarith

def transitionLog (c : ℂ) (n : ℕ) : ℂ :=
  Complex.log (1+c/orbit c (n+1)^2)

theorem transition_log_argument (c : ℂ) (n : ℕ)
    (h : 16 ≤ ‖orbit c (n+2)‖) :
    ‖c/orbit c (n+1)^2‖ ≤ 1/3 := by
  have hz := child_predecessor_gt_three c n h
  have hc := parameter_le_escaped c n (by linarith : 2 < ‖orbit c (n+1)‖)
  rw [norm_div,norm_pow]
  apply (div_le_iff₀ (pow_pos (by linarith : 0 < ‖orbit c (n+1)‖) 2)).mpr
  have hm := mul_nonneg (norm_nonneg (orbit c (n+1))) (by linarith :
    0 ≤ ‖orbit c (n+1)‖-3)
  nlinarith only [hm,hc]

theorem transition_log_bound (c : ℂ) (n : ℕ)
    (h : 16 ≤ ‖orbit c (n+2)‖) : ‖transitionLog c n‖ ≤ 1/2 := by
  have ha := transition_log_argument c n h
  have hb := Complex.norm_log_one_add_half_le_self
    (show ‖c/orbit c (n+1)^2‖ ≤ 1/2 by linarith)
  unfold transitionLog
  linarith only [ha,hb]

theorem transition_log_exact (c : ℂ) (n : ℕ)
    (h : 16 ≤ ‖orbit c (n+2)‖) :
    orbit c (n+2)=orbit c (n+1)^2*Complex.exp (transitionLog c n) := by
  have ha := transition_log_argument c n h
  have hz := child_predecessor_gt_three c n h
  have hn : orbit c (n+1) ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : Complex.exp (transitionLog c n)=1+c/orbit c (n+1)^2 := by
    unfold transitionLog
    exact Complex.exp_log (Complex.slitPlane_ne_zero
      (Complex.mem_slitPlane_of_norm_lt_one (by linarith)))
  rw [he]
  change orbit c (n+1)^2+c=_
  field_simp [hn] <;> ring

/-- Uniform three-visit bank: not an arbitrary annular model. -/
def transportBand (n : ℕ) : Set ℂ :=
  {c | (12:ℝ)/5 ≤ ‖orbit c (n+1)‖ ∧ ‖orbit c (n+1)‖ ≤ (64:ℝ)/3}

theorem escape_from_lower (c : ℂ) (n : ℕ) (a : ℝ) (ha : 2 < a)
    (h : a ≤ ‖orbit c (n+1)‖) : a^2-a ≤ ‖orbit c (n+2)‖ := by
  have hc := parameter_le_escaped c n (ha.trans_le h)
  have hs := quadratic_lower c (orbit c (n+1))
  have hm := mul_nonneg (sub_nonneg.mpr h)
    (by linarith : 0 ≤ ‖orbit c (n+1)‖+a-1)
  change a^2-a ≤ ‖orbit c (n+1)^2+c‖
  nlinarith only [hc,hs,hm]

theorem transport_escape_three (c : ℂ) (n : ℕ)
    (h : (12:ℝ)/5 ≤ ‖orbit c (n+1)‖) : 30 ≤ ‖orbit c (n+4)‖ := by
  have h1 := escape_from_lower c n (12/5) (by norm_num) h
  have h2 := escape_from_lower c (n+1) 3 (by norm_num)
    (by norm_num at h1; linarith : 3 ≤ ‖orbit c (n+1+1)‖)
  have h3 := escape_from_lower c (n+2) 6 (by norm_num)
    (by norm_num at h2; exact h2)
  norm_num at h3
  exact h3

theorem transport_band_disjoint (i j : ℕ) (hij : i+3 ≤ j) :
    Disjoint (transportBand i) (transportBand j) := by
  apply Set.disjoint_left.mpr
  intro c hi hj
  have hs := transport_escape_three c i hi.1
  have hm := filled_antitone ((64:ℝ)/3) (by norm_num) hij
    (show c ∈ filled ((64:ℝ)/3) j from hj.2)
  change ‖orbit c (i+3+1)‖ ≤ (64:ℝ)/3 at hm
  linarith

theorem transport_band_closed (n : ℕ) : IsClosed (transportBand n) := by
  have hc : Continuous (fun c : ℂ => ‖orbit c (n+1)‖) :=
    (continuous_iff_continuousAt.mpr
      (fun c => (orbit_hasDerivAt (n+1) c).continuousAt)).norm
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem transport_band_subset_six (n : ℕ) (hn : 1 ≤ n) :
    transportBand n ⊆ Metric.closedBall (0:ℂ) 6 := by
  intro c hc
  have hm := filled_antitone ((64:ℝ)/3) (by norm_num) hn
    (show c ∈ filled ((64:ℝ)/3) n from hc.2)
  change ‖orbit c (1+1)‖ ≤ (64:ℝ)/3 at hm
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  have hs := escape_from_lower c 0 6 (by norm_num)
    (by simpa [orbit] using h.le)
  norm_num at hs
  linarith

theorem stride_band_volume_bound (r : ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, volume (transportBand (3*i+r+1))) ≤
      volume (Metric.closedBall (0:ℂ) 6) := by
  have hp : (↑s : Set ℕ).PairwiseDisjoint (fun i => transportBand (3*i+r+1)) := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact transport_band_disjoint _ _ (by omega)
    · exact (transport_band_disjoint _ _ (by omega)).symm
  rw [← measure_biUnion_finset (μ := volume) hp
    (fun i _ => (transport_band_closed (3*i+r+1)).measurableSet)]
  exact measure_mono (iUnion₂_subset
    (fun i _ => transport_band_subset_six _ (by omega)))


/-- The actual child parameter has a uniformly separated algebraic
sign bit in its predecessor orbit value. No numerical ray label is
used in this inequality. -/
theorem predecessor_real_margin (q : ℂ) (n : ℕ)
    (hq : orbit q (n+2)=16) :
    11 ≤ (orbit q (n+1)).re^2 ∧ 3 < |(orbit q (n+1)).re| := by
  have hc := child_parameter_bound q n hq
  have hr : q.re≤5 := (Complex.re_le_norm q).trans hc
  have he : (orbit q (n+1)).re^2-(orbit q (n+1)).im^2+q.re=16 := by
    have h := congrArg Complex.re hq
    change ((orbit q (n+1))^2+q).re=(16:ℂ).re at h
    rw [pow_two,Complex.add_re,Complex.mul_re] at h
    norm_num at h
    nlinarith only [h]
  have hsq : 11≤(orbit q (n+1)).re^2 := by
    nlinarith only [he,hr,sq_nonneg (orbit q (n+1)).im]
  refine ⟨hsq,?_⟩
  by_contra! hb
  have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h
  norm_num at h
  linarith

/-- Exact secant for a same-radius split transport: start at a
root of P_n²=16 and turn on the actual added parameter term t*q.
At t=1 the endpoint is a genuine child. -/
theorem split_transport_secant (p q t : ℂ) (n : ℕ)
    (hp : orbit p (n+1)^2=16) (hq : orbit q (n+1)^2+t*q=16) :
    (q-p)*secant q p (n+1)*(orbit q (n+1)+orbit p (n+1))= -t*q := by
  rw [← secant_identity]
  linear_combination hq-hp

/-- Actual Rouché margin in the preceding polynomial target plane.
For a disk of radius one about +4 or -4, |z²-16|≥7; the
perturbing parameter term has norm at most 5 when |t|≤1. -/
theorem split_rouche_margin (z c t : ℂ)
    (hz : ‖z-(4:ℂ)‖=1 ∨ ‖z-(-4:ℂ)‖=1)
    (hc : ‖c‖≤5) (ht : ‖t‖≤1) :
    7≤‖z^2-16‖ ∧ ‖t*c‖<‖z^2-16‖ := by
  have hf : z^2-16=(z-4)*(z+4) := by ring
  have hnorm : ‖z^2-16‖=‖z-4‖*‖z+4‖ := by rw [hf,norm_mul]
  have hdist : 8≤‖z-4‖+‖z+4‖ := by
    have h := norm_sub_le (z+4) (z-4)
    rw [show z+4-(z-4)=(8:ℂ) by ring] at h
    norm_num at h
    linarith
  have hlo : 7≤‖z^2-16‖ := by
    rcases hz with h|h
    · rw [hnorm,h,one_mul]; linarith
    · rw [sub_neg_eq_add] at h
      rw [hnorm,h,mul_one]; linarith
  have hu : ‖t*c‖≤5 := by
    rw [norm_mul]
    calc
      _≤1*5 := mul_le_mul ht hc (norm_nonneg _) (by norm_num)
      _=5 := one_mul _
  exact ⟨hlo,by linarith⟩


section Flow

/-- A depth-m binary leaf numbered i has this edge index at depth k+1. -/
def prefixIndex (m k i : ℕ) : ℕ := i / 2^(m-(k+1))

theorem prefix_lt (m k i : ℕ) (hk : k < m) (hi : i < 2^m) :
    prefixIndex m k i < 2^(k+1) := by
  unfold prefixIndex
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^(m-(k+1)))).mpr
  rw [← pow_add,show k+1+(m-(k+1))=m by omega]
  exact hi

theorem prefix_fiber_card (s : Finset ℕ) (m k j : ℕ) :
    (s.filter (fun i => prefixIndex m k i=j)).card ≤ 2^(m-(k+1)) := by
  let a : ℕ := 2^(m-(k+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have h := Finset.card_le_card_of_injOn (s := s.filter (fun i => prefixIndex m k i=j))
    (t := Finset.range a) (fun i : ℕ => i%a)
    (by
      intro i _
      exact Finset.mem_range.mpr (Nat.mod_lt _ ha))
    (by
      intro i hi l hl he
      have hi' : i/a=j := (Finset.mem_filter.mp hi).2
      have hl' : l/a=j := (Finset.mem_filter.mp hl).2
      have h1 := Nat.mod_add_div i a
      have h2 := Nat.mod_add_div l a
      rw [hi'] at h1
      rw [hl'] at h2
      change i % a = l % a at he
      rw [he] at h1
      exact h1.symm.trans h2)
  simpa [a] using h

def prefixMass (s : Finset ℕ) (m k j : ℕ) : ℝ :=
  ((s.filter (fun i => prefixIndex m k i=j)).card:ℝ)/(s.card:ℝ)

theorem prefix_mass_nonneg (s : Finset ℕ) (m k j : ℕ) :
    0 ≤ prefixMass s m k j := by unfold prefixMass; positivity

theorem prefix_mass_total (s : Finset ℕ) (m k : ℕ) (hk : k < m)
    (hs : s.Nonempty) (hsub : ∀ i ∈ s, i < 2^m) :
    (∑ j ∈ Finset.range (2^(k+1)), prefixMass s m k j)=1 := by
  have hc := Finset.sum_card_fiberwise_eq_card_filter s
    (Finset.range (2^(k+1))) (prefixIndex m k)
  have hf : s.filter (fun i => prefixIndex m k i ∈ Finset.range (2^(k+1)))=s :=
    Finset.filter_eq_self.mpr (fun i hi => Finset.mem_range.mpr
      (prefix_lt m k i hk (hsub i hi)))
  rw [hf] at hc
  have hcast : (∑ j ∈ Finset.range (2^(k+1)),
      ((s.filter (fun i => prefixIndex m k i=j)).card:ℝ))=(s.card:ℝ) := by exact_mod_cast hc
  have hpos : (0:ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr hs
  unfold prefixMass
  rw [← Finset.sum_div,hcast,div_self hpos.ne']

/-- The density threshold is integer-valued: no logarithm rounding is hidden. -/
theorem prefix_mass_tail_cap (s : Finset ℕ) (m k r j : ℕ)
    (hk : k < m) (hr : r ≤ k) (hs : s.Nonempty)
    (hden : (2:ℝ)^m ≤ (2:ℝ)^r*(s.card:ℝ)) :
    prefixMass s m k j ≤ QuadraticEscape.weight (k+1-r) := by
  have hcard : ((s.filter (fun i => prefixIndex m k i=j)).card:ℝ) ≤
      (2:ℝ)^(m-(k+1)) := by exact_mod_cast prefix_fiber_card s m k j
  have hpos : (0:ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hpow : (2:ℝ)^(m-(k+1))*(2:ℝ)^(k+1-r)*(2:ℝ)^r=(2:ℝ)^m := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have hmul := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ (2:ℝ)^(k+1-r)*(2:ℝ)^r by positivity)
  have hh : ((s.filter (fun i => prefixIndex m k i=j)).card:ℝ)*
      (2:ℝ)^(k+1-r)*(2:ℝ)^r ≤ (s.card:ℝ)*(2:ℝ)^r := by
    rw [← mul_assoc, ← mul_assoc, hpow] at hmul
    exact hmul.trans (hden.trans_eq (mul_comm _ _))
  have hfinal := (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^r)).mp hh
  unfold prefixMass QuadraticEscape.weight
  rw [one_div,inv_pow,← one_div]
  exact (div_le_div_iff₀ hpos (by positivity)).mpr (by simpa using hfinal)

theorem prefix_mass_readout (s : Finset ℕ) (m k : ℕ) (hk : k < m)
    (hsub : ∀ i ∈ s, i < 2^m) (l : ℕ → ℝ) :
    (∑ j ∈ Finset.range (2^(k+1)), l j*prefixMass s m k j)=
      (∑ i ∈ s, l (prefixIndex m k i))/(s.card:ℝ) := by
  have hfiber (j : ℕ) :
      (∑ i ∈ s.filter (fun i => prefixIndex m k i=j), l (prefixIndex m k i)) =
        l j*((s.filter (fun i => prefixIndex m k i=j)).card:ℝ) := by
    calc
      _ = ∑ i ∈ s.filter (fun i => prefixIndex m k i=j), l j :=
        Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
      _ = _ := by simp [mul_comm]
  calc
    _ = (∑ j ∈ Finset.range (2^(k+1)),
        l j*((s.filter (fun i => prefixIndex m k i=j)).card:ℝ))/(s.card:ℝ) := by
      simp only [prefixMass,mul_div_assoc,Finset.sum_div]
    _ = _ := by
      congr 1
      simp only [← hfiber]
      exact Finset.sum_fiberwise_of_maps_to (g := prefixIndex m k)
        (fun i hi => Finset.mem_range.mpr (prefix_lt m k i hk (hsub i hi)))
        (fun i => l (prefixIndex m k i))

def edgeEnergy (l : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (2^(k+1)), (l k j)^2

def flowPair (l p : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range (2^(k+1)), l k j*p k j

theorem flow_cauchy (l p : ℕ → ℕ → ℝ) (m : ℕ) :
    (flowPair l p m)^2 ≤ edgeEnergy l m*edgeEnergy p m := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range m)
    (fun k _ => Finset.sum_nonneg (fun j _ => sq_nonneg (l k j)))
    (fun k _ => Finset.sum_nonneg (fun j _ => sq_nonneg (p k j)))
    (fun k _ => Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2^(k+1))) (l k) (p k))

theorem level_energy_le_cap (p : ℕ → ℝ) (d : ℕ) (cap : ℝ)
    (hn : ∀ j ∈ Finset.range d, 0 ≤ p j)
    (hc : ∀ j ∈ Finset.range d, p j ≤ cap)
    (hm : (∑ j ∈ Finset.range d,p j)=1) :
    (∑ j ∈ Finset.range d,(p j)^2) ≤ cap := by
  calc
    _ ≤ ∑ j ∈ Finset.range d,cap*p j := Finset.sum_le_sum (fun j hj => by
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hc j hj) (hn j hj))
    _ = cap := by rw [← Finset.mul_sum,hm,mul_one]

theorem geometric_level_budget (v : ℕ → ℝ) (r m : ℕ)
    (h1 : ∀ k < m, v k ≤ 1)
    (ht : ∀ k < m, r ≤ k → v k ≤ QuadraticEscape.weight (k+1-r)) :
    (∑ k ∈ Finset.range m,v k) ≤ (r:ℝ)+1 := by
  by_cases hm : m ≤ r
  · have hh : (∑ k ∈ Finset.range m,v k) ≤ (m:ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.range m)
        (fun k hk => h1 k (Finset.mem_range.mp hk))
    have hr : (m:ℝ)≤r := by exact_mod_cast hm
    linarith
  · have hrm : r ≤ m := by omega
    have hinit : (∑ k ∈ Finset.range r,v k)≤(r:ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.range r)
        (fun k hk => h1 k (lt_of_lt_of_le (Finset.mem_range.mp hk) hrm))
    have hind (t : ℕ) (h : r+t ≤ m) :
        (∑ k ∈ Finset.range (r+t),v k)≤(r:ℝ)+1-QuadraticEscape.weight t := by
      induction t with
      | zero => simpa [QuadraticEscape.weight] using hinit
      | succ t ih =>
        have hv := ht (r+t) (by omega) (by omega)
        rw [show r+t+1-r=t+1 by omega] at hv
        have hh := ih (by omega)
        rw [Nat.add_succ,Finset.sum_range_succ,QuadraticEscape.weight_succ] at *
        linarith only [hv,hh]
    have hfin := hind (m-r) (by omega)
    rw [show r+(m-r)=m by omega] at hfin
    linarith [QuadraticEscape.weight_pos (m-r)]

theorem selected_leaf_flow_energy (s : Finset ℕ) (m r : ℕ)
    (hs : s.Nonempty) (hsub : ∀ i ∈ s, i<2^m)
    (hden : (2:ℝ)^m ≤ (2:ℝ)^r*(s.card:ℝ)) :
    edgeEnergy (prefixMass s m) m ≤ (r:ℝ)+1 := by
  unfold edgeEnergy
  apply geometric_level_budget _ r m
  · intro k hk
    have hm := prefix_mass_total s m k hk hs hsub
    apply level_energy_le_cap _ _ 1 (fun j _ => prefix_mass_nonneg s m k j) _ hm
    intro j hj
    rw [← hm]
    exact Finset.single_le_sum (fun i _ => prefix_mass_nonneg s m k i) hj
  · intro k hk hr
    exact level_energy_le_cap _ _ _ (fun j _ => prefix_mass_nonneg s m k j)
      (fun j _ => prefix_mass_tail_cap s m k r j hk hr hs hden)
      (prefix_mass_total s m k hk hs hsub)

def branchCost (l : ℕ → ℕ → ℝ) (m i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, l k (prefixIndex m k i)

/-- If at least 2^(-r) of a finite binary cylinder's descendants have
cost at least ε, the actual edge energy is at least ε²/(r+1).
The leaves, prefixIndex fibers and density bound are explicit finite objects. -/
theorem finite_descendant_entropy_barrier (l : ℕ → ℕ → ℝ) (m r : ℕ)
    (s : Finset ℕ) (ε : ℝ) (hε : 0 < ε)
    (hs : s.Nonempty) (hsub : ∀ i ∈ s, i<2^m)
    (hden : (2:ℝ)^m ≤ (2:ℝ)^r*(s.card:ℝ))
    (hbad : ∀ i ∈ s, ε ≤ branchCost l m i) :
    ε^2 ≤ ((r:ℝ)+1)*edgeEnergy l m := by
  have hpos : (0:ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hmean : ε ≤ flowPair l (prefixMass s m) m := by
    have hsum : (s.card:ℝ)*ε ≤ ∑ i ∈ s,branchCost l m i := by
      simpa using Finset.sum_le_sum (fun i hi => hbad i hi)
    apply le_trans ((le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hsum))
    apply le_of_eq
    unfold branchCost flowPair
    rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_congr rfl (fun k hk =>
      (prefix_mass_readout s m k (Finset.mem_range.mp hk) hsub (l k)).symm)
  have hsq := pow_le_pow_left₀ hε.le hmean 2
  have hc := flow_cauchy l (prefixMass s m) m
  have hf := selected_leaf_flow_energy s m r hs hsub hden
  have hnon : 0 ≤ edgeEnergy l m := by
    unfold edgeEnergy
    exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  exact hsq.trans (hc.trans (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hf hnon))

end Flow
end
end NecklaceGenealogy
