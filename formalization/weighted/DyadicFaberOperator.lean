import DyadicGrunskySidebands
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The multiple-clock Faber lift and the resonant Grunsky field

The algebraic Faber normalization, weighted polynomial degree, separated
sideband limits, exact doubling blocks, and Hilbert-space saturation lemma.
The analytic identification with parameter/dynamical exterior maps uses the
classical uniformizations and area formula stated in OPERATOR_FIELD.md.
-/
namespace DyadicFaberOperator

open Finset Filter
open scoped BigOperators Topology

noncomputable section

abbrev CP := Polynomial ℚ
abbrev PS := PowerSeries CP
abbrev FP := Polynomial CP

/-- Weight two for the parameter, weight one for the dynamical variable. -/
def Graded (f : PS) : Prop :=
  ∀ n : ℕ, 2*(PowerSeries.coeff n f).natDegree ≤ n

theorem graded_one : Graded (1:PS) := by
  intro n
  by_cases h : n=0 <;> simp [PowerSeries.coeff_one,h]

theorem graded_sub {f g : PS} (hf : Graded f) (hg : Graded g) :
    Graded (f-g) := by
  intro n
  rw [map_sub]
  have h := Polynomial.natDegree_sub_le (PowerSeries.coeff n f) (PowerSeries.coeff n g)
  have hmax : 2*max (PowerSeries.coeff n f).natDegree
      (PowerSeries.coeff n g).natDegree ≤ n := by
    rcases le_total (PowerSeries.coeff n f).natDegree (PowerSeries.coeff n g).natDegree with h | h
    · rw [max_eq_right h]; exact hg n
    · rw [max_eq_left h]; exact hf n
  omega

theorem graded_sum {ι : Type*} (s : Finset ι) (f : ι → PS)
    (h : ∀ i ∈ s, Graded (f i)) : Graded (∑ i ∈ s, f i) := by
  intro n
  rw [map_sum]
  have hdeg := Polynomial.natDegree_sum_le_of_forall_le s
    (fun i => PowerSeries.coeff n (f i)) (n := n/2) (fun i hi => by
      have hh := h i hi n
      omega)
  omega

theorem graded_mul {f g : PS} (hf : Graded f) (hg : Graded g) :
    Graded (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  have hdeg := Polynomial.natDegree_sum_le_of_forall_le (antidiagonal n)
    (fun i : ℕ × ℕ => PowerSeries.coeff i.1 f * PowerSeries.coeff i.2 g)
    (n := n/2) (fun i hi => by
      have hsum := mem_antidiagonal.mp hi
      have hm := Polynomial.natDegree_mul_le
        (p := PowerSeries.coeff i.1 f) (q := PowerSeries.coeff i.2 g)
      have h1 := hf i.1
      have h2 := hg i.2
      omega)
  omega

theorem graded_pow {f : PS} (hf : Graded f) (q : ℕ) : Graded (f^q) := by
  induction q with
  | zero => simpa using graded_one
  | succ q ih => rw [pow_succ]; exact graded_mul ih hf

theorem graded_shift {f : PS} (hf : Graded f) (a : CP) (s : ℕ)
    (ha : 2*a.natDegree ≤ s) :
    Graded (PowerSeries.X^s * (PowerSeries.C a*f)) := by
  intro n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_C_mul]
    have hm := Polynomial.natDegree_mul_le (p := a) (q := PowerSeries.coeff (n-s) f)
    have hh := hf (n-s)
    omega
  · simp

/-- The normalized inverse dynamical germ t*psi_c(1/t). -/
def B : PS := PowerSeries.mk fun n =>
  if n%2=0 then DyadicGrunskySidebands.dyn (n/2) else 0

theorem B_graded : Graded B := by
  intro n
  simp only [B,PowerSeries.coeff_mk]
  split_ifs
  · have h := DyadicGrunskySidebands.dyn_degree (n/2)
    omega
  · simp

theorem B_const : PowerSeries.constantCoeff B = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [B,DyadicGrunskySidebands.dyn_zero]

def headCoeff (q i : ℕ) : CP := PowerSeries.coeff (q-i) (B^q)

theorem headCoeff_degree (q i : ℕ) : 2*(headCoeff q i).natDegree ≤ q-i :=
  graded_pow B_graded q (q-i)

theorem headCoeff_self (q : ℕ) : headCoeff q q = 1 := by
  simp [headCoeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,B_const]

/-- Triangular Faber construction in the polynomial ring Q[c][z]. -/
def fstage : ℕ → ℕ → FP
  | 0 => fun i => if i=0 then 1 else 0
  | n+1 => fun i => if i=n+1 then
      Polynomial.X^(n+1) - ∑ j ∈ range (n+1),
        Polynomial.C (headCoeff (n+1) j)*fstage n j
    else fstage n i

def faber (q : ℕ) : FP := fstage q q

theorem fstage_agrees (n i : ℕ) (hi : i≤n) : fstage n i = faber i := by
  induction n with
  | zero => have h : i=0 := by omega
            subst i
            rfl
  | succ n ih =>
    by_cases h : i=n+1
    · subst i; rfl
    · simp only [fstage,if_neg h]
      exact ih (by omega)

theorem faber_zero : faber 0=1 := by simp [faber,fstage]

theorem faber_succ (n : ℕ) :
    faber (n+1) = Polynomial.X^(n+1) -
      ∑ j ∈ range (n+1), Polynomial.C (headCoeff (n+1) j)*faber j := by
  change fstage (n+1) (n+1)=_
  simp only [fstage, if_pos rfl, ite_true]
  apply congrArg (fun p : FP => Polynomial.X^(n+1) - p)
  apply sum_congr rfl
  intro j hj
  rw [fstage_agrees n j (by have := mem_range.mp hj; omega)]

theorem faber_degree_bound (q : ℕ) : (faber q).natDegree ≤ q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero => simp [faber_zero]
    | succ n =>
      rw [faber_succ]
      have hsum : (∑ j ∈ range (n+1),
          Polynomial.C (headCoeff (n+1) j)*faber j).natDegree ≤ n := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j hj
        have hjn : j<n+1 := mem_range.mp hj
        exact (Polynomial.natDegree_C_mul_le _ _).trans ((ih j hjn).trans (by omega))
      have hx : ((Polynomial.X:FP)^(n+1)).natDegree=n+1 := Polynomial.natDegree_X_pow (n+1)
      have h := Polynomial.natDegree_sub_le ((Polynomial.X:FP)^(n+1))
        (∑ j ∈ range (n+1), Polynomial.C (headCoeff (n+1) j)*faber j)
      rw [hx] at h
      exact h.trans (max_le le_rfl (hsum.trans (by omega)))

theorem faber_top (q : ℕ) : (faber q).coeff q = 1 := by
  cases q with
  | zero => simp [faber_zero]
  | succ n =>
    rw [faber_succ,Polynomial.coeff_sub,Polynomial.coeff_X_pow_self,
      Polynomial.finsetSum_coeff]
    have hsum : ∑ j ∈ range (n+1),
        (Polynomial.C (headCoeff (n+1) j)*faber j).coeff (n+1)=0 := by
      apply sum_eq_zero
      intro j hj
      rw [Polynomial.coeff_C_mul,Polynomial.coeff_eq_zero_of_natDegree_lt
        ((faber_degree_bound j).trans_lt (mem_range.mp hj)),mul_zero]
    rw [hsum,sub_zero]

theorem faber_weighted (q i : ℕ) (hi : i≤q) :
    2*((faber q).coeff i).natDegree ≤ q-i := by
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    cases q with
    | zero =>
      have h : i=0 := by omega
      subst i
      simp [faber_zero]
    | succ n =>
      rw [faber_succ,Polynomial.coeff_sub,Polynomial.finsetSum_coeff]
      have hx : (((Polynomial.X:FP)^(n+1)).coeff i).natDegree=0 := by
        rw [Polynomial.coeff_X_pow]
        split <;> simp
      have hsum : (∑ j ∈ range (n+1),
          (Polynomial.C (headCoeff (n+1) j)*faber j).coeff i).natDegree ≤ (n+1-i)/2 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j hj
        have hjn := mem_range.mp hj
        rw [Polynomial.coeff_C_mul]
        by_cases h : i≤j
        · have hh := ih j hjn i h
          have hc := headCoeff_degree (n+1) j
          have hm := Polynomial.natDegree_mul_le
            (p := headCoeff (n+1) j) (q := (faber j).coeff i)
          omega
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            ((faber_degree_bound j).trans_lt (by omega)),mul_zero,Polynomial.natDegree_zero]
          omega
      have hh := Polynomial.natDegree_sub_le (((Polynomial.X:FP)^(n+1)).coeff i)
        (∑ j ∈ range (n+1), (Polynomial.C (headCoeff (n+1) j)*faber j).coeff i)
      rw [hx,zero_max] at hh
      omega

/-- Normalized evaluation t^q F(psi_c(1/t)), avoiding Laurent inverses. -/
def normEvalHom (q : ℕ) : FP →+ PS where
  toFun p := ∑ i ∈ range (q+1),
    PowerSeries.X^(q-i) * (PowerSeries.C (p.coeff i)*B^i)
  map_zero' := by simp
  map_add' p r := by
    simp only [Polynomial.coeff_add,map_add,add_mul,mul_add,Finset.sum_add_distrib]

theorem normEval_X (q : ℕ) :
    normEvalHom q ((Polynomial.X:FP)^q)=B^q := by
  change (∑ i ∈ range (q+1),
    PowerSeries.X^(q-i) * (PowerSeries.C (((Polynomial.X:FP)^q).coeff i)*B^i))=_
  rw [sum_eq_single q]
  · simp
  · intro i hi hne
    simp [Polynomial.coeff_X_pow,hne,hne.symm]
  · simp

theorem normEval_scale (q : ℕ) (a : CP) (p : FP) :
    normEvalHom q (Polynomial.C a*p)=PowerSeries.C a*normEvalHom q p := by
  change (∑ i ∈ range (q+1),
    PowerSeries.X^(q-i)*(PowerSeries.C ((Polynomial.C a*p).coeff i)*B^i))=
    PowerSeries.C a*(∑ i ∈ range (q+1),
      PowerSeries.X^(q-i)*(PowerSeries.C (p.coeff i)*B^i))
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_C_mul,map_mul]
  ring

theorem normEval_shift {p : FP} {q i : ℕ} (hdeg : p.natDegree ≤ i) (hi : i≤q) :
    normEvalHom q p = PowerSeries.X^(q-i)*normEvalHom i p := by
  change (∑ j ∈ range (q+1), PowerSeries.X^(q-j)*(PowerSeries.C (p.coeff j)*B^j))=
    PowerSeries.X^(q-i)*(∑ j ∈ range (i+1),
      PowerSeries.X^(i-j)*(PowerSeries.C (p.coeff j)*B^j))
  have hsub : range (i+1) ⊆ range (q+1) := range_subset_range.mpr (by omega)
  have hsum := Finset.sum_subset (f := fun j => PowerSeries.X^(q-j)*
      (PowerSeries.C (p.coeff j)*B^j)) hsub (fun j hj hn => by
        have hj' : i<j := by
          have hh : ¬ j < i+1 := by simpa using hn
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj')]
        simp)
  rw [← hsum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ i := by have := mem_range.mp hj; omega
  calc
    _ = PowerSeries.X^(q-i+(i-j))*(PowerSeries.C (p.coeff j)*B^j) := by
      rw [show q-i+(i-j)=q-j by omega]
    _ = _ := by rw [pow_add]; ring

/-- Actual normalized Faber Laurent row, with c still a polynomial variable. -/
def row (q : ℕ) : PS := normEvalHom q (faber q)

theorem row_zero : row 0=1 := by
  simp [row,faber_zero,normEvalHom]

theorem row_succ (n : ℕ) :
    row (n+1) = B^(n+1)-∑ i ∈ range (n+1),
      PowerSeries.X^(n+1-i)*(PowerSeries.C (headCoeff (n+1) i)*row i) := by
  unfold row
  rw [faber_succ,map_sub,map_sum,normEval_X]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [normEval_scale,normEval_shift (faber_degree_bound i) (mem_range.mp hi).le]
  ring

theorem row_graded (q : ℕ) : Graded (row q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero => rw [row_zero]; exact graded_one
    | succ n =>
      rw [row_succ]
      apply graded_sub (graded_pow B_graded _) (graded_sum _ _ ?_)
      intro i hi
      exact graded_shift (ih i (mem_range.mp hi)) _ _ (headCoeff_degree _ _)

theorem row_low (q r : ℕ) (hr : r≤q) :
    PowerSeries.coeff r (row q)=if r=0 then 1 else 0 := by
  induction q using Nat.strong_induction_on generalizing r with
  | h q ih =>
    cases q with
    | zero =>
      have h : r=0 := by omega
      subst r
      simp [row_zero]
    | succ n =>
      rw [row_succ,map_sub,map_sum]
      by_cases h : r=0
      · subst r
        have hsum : ∑ i ∈ range (n+1),
            PowerSeries.coeff 0 (PowerSeries.X^(n+1-i)*
              (PowerSeries.C (headCoeff (n+1) i)*row i))=0 := by
          apply sum_eq_zero
          intro i hi
          rw [PowerSeries.coeff_X_pow_mul',if_neg (by have := mem_range.mp hi; omega)]
        rw [hsum,sub_zero]
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,B_const]
      · have his : n+1-r ∈ range (n+1) := mem_range.mpr (by omega)
        rw [sum_eq_single (n+1-r)]
        · rw [PowerSeries.coeff_X_pow_mul',show n+1-(n+1-r)=r by omega,
            if_pos le_rfl,Nat.sub_self,PowerSeries.coeff_C_mul,
            ih (n+1-r) (by omega) 0 (by omega)]
          rw [headCoeff,show n+1-(n+1-r)=r by omega]
          simp [h]
        · intro i hi hne
          rw [PowerSeries.coeff_X_pow_mul']
          split_ifs with hle
          · rw [PowerSeries.coeff_C_mul,
              ih i (mem_range.mp hi) (r-(n+1-i)) (by have := mem_range.mp hi; omega),
              if_neg (by omega),mul_zero]
          · rfl
        · exact fun hh => False.elim (hh his)

def responseCoeff (q m : ℕ) : CP := PowerSeries.coeff (q+m) (row q)

theorem response_degree (q m : ℕ) : 2*(responseCoeff q m).natDegree≤q+m :=
  row_graded q (q+m)

/-- No nonnegative spurious Laurent term under multiplication of the clock.
This is the arithmetic step in F_{qd}^M(c)=F_q^c(P_{n+1}(c)). -/
theorem lift_gap {q d m : ℕ} (hm : 0 < m) (hd : q+1 < 2*d) :
    (responseCoeff q m).natDegree < m*d := by
  have h := response_degree q m
  have hd' : 1≤d := by omega
  have hmul : 0≤(m:ℤ)-1 := by omega
  have hprod := mul_nonneg hmul (show 0≤2*(d:ℤ)-1 by omega)
  have hcast : (q:ℤ)+1<2*(d:ℤ) := by exact_mod_cast hd
  have hdeg : 2*((responseCoeff q m).natDegree:ℤ)≤(q:ℤ)+m := by exact_mod_cast h
  have hlt : ((responseCoeff q m).natDegree:ℤ)<(m:ℤ)*d := by nlinarith
  exact_mod_cast hlt

theorem later_response_zero (a : ℕ → ℤ → ℂ) (q : ℕ)
    (hs : ∀ (m : ℕ) (j : ℤ), 2*j < -((q:ℤ)+m) → a m j=0)
    {d m l : ℕ} (hl : m<l) (hd : 0<d) (j : ℤ)
    (hc : 2*j+(q:ℤ)+m+1<2*(d:ℤ)) :
    a l (j+((m:ℤ)-l)*(d:ℤ))=0 := by
  apply hs
  have hml : (m:ℤ)+1≤l := by exact_mod_cast Nat.succ_le_iff.mpr hl
  have hd' : (1:ℤ)≤d := by exact_mod_cast Nat.succ_le_iff.mpr hd
  have hp := mul_nonneg (show 0≤(l:ℤ)-m-1 by omega)
    (show 0≤2*(d:ℤ)-1 by omega)
  nlinarith

def multipleReadout (a : ℕ → ℤ → ℂ) (d K : ℕ) (v : ℤ) : ℂ :=
  ∑ i ∈ range K, a (i+1) (v-((i:ℤ)+1)*(d:ℤ))

theorem multiple_readout_cut (a : ℕ → ℤ → ℂ) (q : ℕ)
    (hs : ∀ (m : ℕ) (j : ℤ), 2*j < -((q:ℤ)+m) → a m j=0)
    {d m K : ℕ} (hmK : m≤K) (hd : 0<d) (j : ℤ)
    (hc : 2*j+(q:ℤ)+m+1<2*(d:ℤ)) :
    multipleReadout a d K ((m:ℤ)*d+j)=multipleReadout a d m ((m:ℤ)*d+j) := by
  unfold multipleReadout
  symm
  apply Finset.sum_subset (range_subset_range.mpr hmK)
  intro i hi hn
  have hm : m < i+1 := by
    have hh : ¬ i < m := by simpa using hn
    omega
  have hz := later_response_zero a q hs hm hd j hc
  push_cast at hz
  rw [show (m:ℤ)*d+j-((i:ℤ)+1)*d = j+((m:ℤ)-(i+1))*d by ring]
  exact hz

theorem multiple_band_succ (a : ℕ → ℤ → ℂ) (d m : ℕ) (j : ℤ) :
    multipleReadout a d (m+1) (((m:ℤ)+1)*d+j) =
      a (m+1) j+∑ i ∈ range m, a (i+1) (j+((m:ℤ)-i)*d) := by
  unfold multipleReadout
  rw [sum_range_succ,add_comm]
  have he : ((m:ℤ)+1)*d+j-((m:ℤ)+1)*d=j := by ring
  rw [he]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  ring

theorem multiple_band_limit (a : ℕ → ℤ → ℂ)
    (hdecay : ∀ l, Tendsto (a l) atTop (𝓝 0)) (m : ℕ) (j : ℤ) :
    Tendsto (fun d : ℕ => multipleReadout a d (m+1) (((m:ℤ)+1)*d+j))
      atTop (𝓝 (a (m+1) j)) := by
  have hterm (i : ℕ) (hi : i ∈ range m) :
      Tendsto (fun d : ℕ => a (i+1) (j+((m:ℤ)-i)*d)) atTop (𝓝 0) := by
    apply (hdecay (i+1)).comp
    apply tendsto_atTop.2
    intro b
    have hi' : (i:ℤ) < m := by exact_mod_cast mem_range.mp hi
    filter_upwards [eventually_ge_atTop ((b-j).toNat)] with d hd
    have hdc : ((b-j).toNat:ℤ)≤d := by exact_mod_cast hd
    have hb : b-j≤((b-j).toNat:ℤ) := by omega
    have hdn : 0≤(d:ℤ) := by positivity
    nlinarith [mul_nonneg (show 0≤(m:ℤ)-i-1 by omega) hdn]
  have hs : Tendsto (fun d : ℕ => ∑ i ∈ range m,
      a (i+1) (j+((m:ℤ)-i)*d)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range m) hterm
  have hh : Tendsto (fun _ : ℕ => a (m+1) j) atTop (𝓝 (a (m+1) j)) := tendsto_const_nhds
  simpa only [multiple_band_succ,add_zero] using hh.add hs

/-! ## Exact valuation blocks for the dynamical operator -/

theorem double_iterate (G : ℕ → ℕ → ℂ)
    (h : ∀ q m, G (2*q) (2*m)=G q m) (n q m : ℕ) :
    G (2^n*q) (2^n*m)=G q m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    rw [show (2:ℕ)^n*2*q=2*(2^n*q) by ring,
      show (2:ℕ)^n*2*m=2*(2^n*m) by ring,h,ih]

theorem separated_valuation_blocks (G : ℕ → ℕ → ℂ)
    (h : ∀ q m, G (2*q) (2*m)=G q m)
    (hz : ∀ q m, G (2*q) (2*m+1)=0)
    (hsym : ∀ q m, G q m=G m q)
    {n l q m : ℕ} (hne : n≠l) (hq : q%2=1) (hm : m%2=1) :
    G (2^n*q) (2^l*m)=0 := by
  rcases lt_or_gt_of_ne hne with hnl | hln
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hnl)
    rw [hr,pow_add,pow_succ]
    rw [show (2:ℕ)^n*2*2^r*m=2^n*(2*(2^r*m)) by ring,
      double_iterate G h n,hsym,show q=2*(q/2)+1 by omega,hz]
  · rw [hsym]
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hln)
    rw [hr,pow_add,pow_succ]
    rw [show (2:ℕ)^l*2*2^r*q=2^l*(2*(2^r*q)) by ring,
      double_iterate G h l,hsym,show m=2*(m/2)+1 by omega,hz]

/-- Chebyshev/Joukowski is an exactly resonant dynamical endpoint. -/
def cheb : ℕ → Polynomial ℂ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | n+2 => Polynomial.X * cheb (n+1)-cheb n

theorem cheb_eval (w v : ℂ) (h : w*v=1) (q : ℕ) :
    (cheb q).eval (w+v)=w^q+v^q := by
  induction q using Nat.twoStepInduction with
  | zero => norm_num [cheb]
  | one => simp [cheb]
  | more n ih ih' =>
    simp only [cheb,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,ih,ih']
    rw [pow_succ w (n+1),pow_succ v (n+1),pow_succ w n,pow_succ v n]
    linear_combination (w^n+v^n)*h

def peak (c : ℂ) : ℂ := (2-c)/4

theorem peak_norm_le {c : ℂ} (hc : ‖c‖≤2) : ‖peak c‖≤1 := by
  unfold peak
  rw [norm_div,show ‖(4:ℂ)‖=4 by norm_num]
  have h := norm_sub_le (2:ℂ) c
  norm_num at h
  linarith

theorem peak_at_minus_two : peak (-2)=1 := by norm_num [peak]

theorem peak_eq_only {c : ℂ} (hc : ‖c‖≤2) (he : ‖peak c‖=1) : c=-2 := by
  have h : ‖(2:ℂ)-c‖=4 := by
    unfold peak at he
    rw [norm_div,show ‖(4:ℂ)‖=4 by norm_num] at he
    linarith
  have hs : c.normSq≤4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg c]
  have hsq : ((2:ℂ)-c).normSq=16 := by
    rw [Complex.normSq_eq_norm_sq,h]
    norm_num
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hsq
  norm_num at hsq
  rw [Complex.normSq_apply] at hs
  have hre : c.re=-2 := by nlinarith [sq_nonneg c.im,sq_nonneg (c.re+2)]
  have him : c.im=0 := by rw [hre] at hs; nlinarith [sq_nonneg c.im]
  apply Complex.ext <;> simp [hre,him]

theorem peak_strict {c : ℂ} (hc : ‖c‖≤2) (hne : c≠-2) :
    ‖peak c‖<1 := lt_of_le_of_ne (peak_norm_le hc) (fun h => hne (peak_eq_only hc h))

/-- Exact compression on dyadic indices for a symmetric row matrix with the
quadratic Faber low-frequency gap and the first diagonal coefficient. -/
theorem dyadic_compression_entry (G : ℕ → ℕ → ℂ)
    (hs : ∀ i j, G i j=G j i)
    (hg : ∀ n j, j+1 < 2^(n+1) → G (2^(n+1)) j=0)
    (hd : ∀ n, G (2^(n+1)) (2^(n+1))=(1/4:ℂ))
    (n m : ℕ) :
    G (2^(n+1)) (2^(m+1))=if n=m then (1/4:ℂ) else 0 := by
  have gap (a b : ℕ) (hab : a<b) : (2:ℕ)^(a+1)+1 < 2^(b+1) := by
    have hp : (2:ℕ) ≤ 2^(a+1) := by
      calc
        2 = 2^1 := by norm_num
        _ ≤ 2^(a+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq : (2:ℕ)^(a+1+1) ≤ 2^(b+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hq
    omega
  by_cases h : n=m
  · subst m; simpa using hd n
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with hnm | hmn
    · rw [hs]
      exact hg m _ (gap n m hnm)
    · exact hg n _ (gap m n hmn)

end
end DyadicFaberOperator
