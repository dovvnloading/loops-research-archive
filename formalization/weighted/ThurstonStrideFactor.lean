import ThurstonStrideAlgebra
import QuadraticEscape

/-! Arbitrary-stride exact marked-cover obstruction, in the finite normalized
postcritical chart of ordinary unicritical pullback. -/
namespace ThurstonStride
open Polynomial
noncomputable section

structure Cycle (n : ℕ) where
  mark : ℕ → ℂ
  zero_mark : mark 0=0
  one_mark : mark 1=1
  closing_mark : mark n=0
  distinct : ∀ {i j : ℕ}, i < n → j < n → i ≠ j → mark i ≠ mark j

def Pull {n : ℕ} (x y : Cycle n) : Prop :=
  ∀ i < n, (x.mark 2-1)*(y.mark i)^2+1=x.mark (i+1)

def coeff {n : ℕ} (w : ℕ → Cycle n) (j : ℕ) : ℂ := (w j).mark 2-1

def Chain {n : ℕ} (w : ℕ → Cycle n) (r : ℕ) : Prop :=
  ∀ j < r, Pull (w j) (w (j+1))

theorem mark_ne_zero {n : ℕ} (x : Cycle n) {i : ℕ} (hi : i < n) (hpos : 0 < i) :
    x.mark i ≠ 0 := by
  have h := x.distinct hi (by omega : 0 < n) (by omega : i ≠ 0)
  simpa only [x.zero_mark] using h

theorem coeff_ne_zero {n : ℕ} (hn : 2 < n) (w : ℕ → Cycle n) (j : ℕ) :
    coeff w j ≠ 0 := by
  apply sub_ne_zero.mpr
  have h := (w j).distinct (i:=2) (j:=1) hn (by omega) (by omega)
  simpa only [coeff,(w j).one_mark] using h

/-- The closing label stands for the distinct label zero. -/
theorem closing_distinct {n : ℕ} (x : Cycle n) {i j : ℕ}
    (hi : 0 < i) (hi' : i ≤ n) (hj : 0 < j) (hj' : j ≤ n) (hne : i ≠ j) :
    x.mark i ≠ x.mark j := by
  by_cases hI : i=n
  · rw [hI,x.closing_mark]
    exact (mark_ne_zero x (by omega) hj).symm
  · by_cases hJ : j=n
    · rw [hJ,x.closing_mark]
      exact mark_ne_zero x (by omega) hi
    · exact x.distinct (by omega) (by omega) hne

/-- All actual cover equations through the block, with the variable the
square of the last coordinate. This also applies to shorter prefixes. -/
theorem block_eval {n : ℕ} (k : ℕ) (w : ℕ → Cycle n)
    (hw : Chain w (k+1)) (i : ℕ) (hi : i+(k+1) ≤ n) :
    (blockPoly (coeff w) k 1).eval (((w (k+1)).mark i)^2) =
      (w 0).mark (i+(k+1)) := by
  induction k generalizing w with
  | zero =>
      simpa [blockPoly,coeff] using hw 0 (by omega) i (by omega)
  | succ k ih =>
      let v : ℕ → Cycle n := fun j=>w (j+1)
      have hv : Chain v (k+1) := by
        intro j hj
        exact hw (j+1) (by omega)
      have hh := ih v hv (by omega)
      have hstep := hw 0 (by omega) (i+(k+1)) (by omega)
      change (coeff w 0)*((w 1).mark (i+(k+1)))^2+1 =
        (w 0).mark (i+(k+1)+1) at hstep
      have hinner : (blockPoly (fun j=>coeff w (j+1)) k 1).eval
          (((w (k+1+1)).mark i)^2) = (w 1).mark (i+(k+1)) := hh
      simp only [blockPoly,eval_add,eval_mul,eval_C,eval_pow,eval_one]
      rw [hinner]
      simpa only [Nat.add_assoc] using hstep

/-- The square of each retained terminal mark is distinct: equality
would force a collision of the corresponding shifted initial labels. -/
theorem stride_squares_injective (r m : ℕ) (hr : 0 < r) (w : ℕ → Cycle (r*m))
    (k : ℕ) (hk : r=k+1) (hw : Chain w r) :
    Function.Injective (fun j : Fin m => ((w r).mark (r*j.val))^2) := by
  intro i j he
  by_contra hn
  have hij : i.val ≠ j.val := fun h=>hn (Fin.ext h)
  have hi : r*i.val+r ≤ r*m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left r (by omega)
  have hj : r*j.val+r ≤ r*m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left r (by omega)
  have h1 := block_eval k w (by simpa [hk] using hw) (r*i.val) (by simpa [hk] using hi)
  have h2 := block_eval k w (by simpa [hk] using hw) (r*j.val) (by simpa [hk] using hj)
  rw [← hk] at h1 h2
  change ((w r).mark (r*i.val))^2 = ((w r).mark (r*j.val))^2 at he
  rw [he] at h1
  have hne : r*i.val+r ≠ r*j.val+r := by
    intro h
    apply hij
    exact Nat.eq_of_mul_eq_mul_left hr (by omega : r*i.val=r*j.val)
  exact closing_distinct (w 0) (by omega) hi (by omega) hj hne (h1.symm.trans h2)

/-- Coordinate projection keeping the cyclic stride-r labels and normalizing
by the first nonzero retained mark, with infinity implicit. -/
def readout (r m : ℕ) (x : Cycle (r*m)) (j : Fin m) : ℂ :=
  x.mark (r*j.val)/x.mark r

theorem scale_nonzero (r m : ℕ) (hr : 0 < r) (hm : 1 < m)
    (x X : Cycle (r*m)) : X.mark r / x.mark r ≠ 0 := by
  have hlt : r < r*m := by
    simpa using Nat.mul_lt_mul_of_pos_left hm hr
  exact div_ne_zero (mark_ne_zero X hlt hr) (mark_ne_zero x hlt hr)

theorem readout_scale (r m : ℕ) (hr : 0 < r) (hm : 1 < m)
    (x X : Cycle (r*m)) (h : readout r m x=readout r m X)
    (j : ℕ) (hj : j ≤ m) :
    X.mark (r*j)=(X.mark r/x.mark r)*x.mark (r*j) := by
  by_cases he : j=m
  · simp [he,x.closing_mark,X.closing_mark]
  · have hlt : r < r*m := by simpa using Nat.mul_lt_mul_of_pos_left hm hr
    have hx := mark_ne_zero x hlt hr
    have hX := mark_ne_zero X hlt hr
    have hh := congrFun h (⟨j,by omega⟩ : Fin m)
    change x.mark (r*j)/x.mark r=X.mark (r*j)/X.mark r at hh
    field_simp [hx,hX] at hh ⊢
    linear_combination -hh

/-- Core new result: two normalized cyclic readouts force an identity of
actual nested cover polynomials. The degree bound is in the *square*
variable, so m > 2^k suffices for stride k+1. -/
theorem stride_polynomial_identity (k m : ℕ) (hm : 1 < m) (hcount : 2^k < m) (hn : 2 < (k+1)*m)
    (w W : ℕ → Cycle ((k+1)*m)) (hw : Chain w (k+1)) (hW : Chain W (k+1))
    (hi : readout (k+1) m (w 0)=readout (k+1) m (W 0))
    (ho : readout (k+1) m (w (k+1))=readout (k+1) m (W (k+1))) :
    blockPoly (coeff W) k (((W (k+1)).mark (k+1)/(w (k+1)).mark (k+1))^2) =
      C ((W 0).mark (k+1)/(w 0).mark (k+1))*blockPoly (coeff w) k 1 := by
  let s := (W 0).mark (k+1)/(w 0).mark (k+1)
  let t := (W (k+1)).mark (k+1)/(w (k+1)).mark (k+1)
  have hs : s ≠ 0 := scale_nonzero _ _ (by omega) hm _ _
  have ht : t ≠ 0 := scale_nonzero _ _ (by omega) hm _ _
  change blockPoly (coeff W) k (t^2)=C s*blockPoly (coeff w) k 1
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq
    (f:=fun j : Fin m => ((w (k+1)).mark ((k+1)*j.val))^2)
  · exact stride_squares_injective (k+1) m (by omega) w k rfl hw
  · intro j
    have hbound : (k+1)*j.val+(k+1) ≤ (k+1)*m := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have h1 := block_eval k w hw ((k+1)*j.val) hbound
    have h2 := block_eval k W hW ((k+1)*j.val) hbound
    have hscale := readout_scale (k+1) m (by omega) hm _ _ ho j.val (by omega)
    have hscale' := readout_scale (k+1) m (by omega) hm _ _ hi (j.val+1) (by omega)
    change (W (k+1)).mark ((k+1)*j.val)=t*(w (k+1)).mark ((k+1)*j.val) at hscale
    rw [Nat.mul_succ] at hscale'
    change (W 0).mark ((k+1)*j.val+(k+1))=s*(w 0).mark ((k+1)*j.val+(k+1)) at hscale'
    rw [blockPoly_eval_scale,eval_mul,eval_C,h1]
    rw [hscale,mul_pow] at h2
    rw [h2,hscale']
  · rw [blockPoly_degree _ _ _ (fun i _=>coeff_ne_zero hn W i) (pow_ne_zero 2 ht),
      natDegree_C_mul hs,blockPoly_degree _ _ _ (fun i _=>coeff_ne_zero hn w i) one_ne_zero,
      max_self,Fintype.card_fin]
    exact hcount

/-- All outer coefficients and the original forgotten scale are determined
by the two readouts. The final coefficient retains only the terminal scale. -/
theorem stride_recovers_coefficients (k m : ℕ) (hk : 1 ≤ k) (hcount : 2^k < m)
    (w W : ℕ → Cycle ((k+1)*m)) (hw : Chain w (k+1)) (hW : Chain W (k+1))
    (hi : readout (k+1) m (w 0)=readout (k+1) m (W 0))
    (ho : readout (k+1) m (w (k+1))=readout (k+1) m (W (k+1))) :
    (w 0).mark (k+1)=(W 0).mark (k+1) ∧
      (∀ i < k, coeff w i=coeff W i) ∧
      (coeff W k)*(((W (k+1)).mark (k+1)/(w (k+1)).mark (k+1))^2)=coeff w k := by
  have hpow : 0 < 2^k := by positivity
  have hm : 1 < m := by omega
  have hn : 2 < (k+1)*m := by
    have h := Nat.mul_le_mul_right m (show 2 ≤ k+1 by omega)
    omega
  have hlt : k+1 < (k+1)*m := by simpa using Nat.mul_lt_mul_of_pos_left hm (by omega : 0 < k+1)
  let s := (W 0).mark (k+1)/(w 0).mark (k+1)
  let t := (W (k+1)).mark (k+1)/(w (k+1)).mark (k+1)
  have hs : s ≠ 0 := scale_nonzero _ _ (by omega) hm _ _
  have ht : t ≠ 0 := scale_nonzero _ _ (by omega) hm _ _
  have h := stride_polynomial_identity k m hm hcount hn w W hw hW hi ho
  obtain ⟨hs1,hrest,hlast⟩ := blockPoly_scaled_rigidity k (coeff W) (coeff w)
    (t^2) 1 s (fun i _=>coeff_ne_zero hn W i) (fun i _=>coeff_ne_zero hn w i)
    (pow_ne_zero 2 ht) one_ne_zero hs h
  have hscale : (w 0).mark (k+1)=(W 0).mark (k+1) := by
    change (W 0).mark (k+1)/(w 0).mark (k+1)=1 at hs1
    field_simp [mark_ne_zero (w 0) hlt (by omega)] at hs1
    linear_combination -hs1
  exact ⟨hscale,fun i hi=> (hrest i hi).symm,by simpa [t] using hlast⟩

/-- Recover every initial label in the first block from equality of
the outer coefficients; the two fixed anchors handle labels zero and one. -/
theorem first_block_eq {n : ℕ} (k : ℕ) (w W : ℕ → Cycle n)
    (hw : Chain w (k+1)) (hW : Chain W (k+1))
    (hc : ∀ i < k, coeff w i=coeff W i) (j : ℕ) (hj : j < k+1) (hn : k+1 ≤ n) :
    (w 0).mark j=(W 0).mark j := by
  cases j with
  | zero => rw [(w 0).zero_mark,(W 0).zero_mark]
  | succ j =>
      cases j with
      | zero => rw [(w 0).one_mark,(W 0).one_mark]
      | succ j =>
          have h1 := block_eval j w (fun l hl=>hw l (by omega)) 1 (by omega)
          have h2 := block_eval j W (fun l hl=>hW l (by omega)) 1 (by omega)
          rw [(w (j+1)).one_mark] at h1
          rw [(W (j+1)).one_mark] at h2
          have hpoly := blockPoly_congr j (coeff w) (coeff W) 1 1
            (fun i hi=>hc i (by omega)) rfl
          rw [hpoly] at h1
          simpa only [Nat.add_comm] using h1.symm.trans h2

/-- A history of blocks with actual consecutive cover equations and matching
endpoints. No choices of inverse branches are fixed. -/
def History (r n : ℕ) (x : ℕ → Cycle n) (w : ℕ → ℕ → Cycle n) (N : ℕ) : Prop :=
  ∀ t < N, w t 0=x t ∧ w t r=x (t+1) ∧ Chain (w t) r

theorem stride_word_recovers_marking (k m : ℕ) (hk : 1 ≤ k) (hm : 2^k < m)
    (x X : ℕ → Cycle ((k+1)*m)) (w W : ℕ → ℕ → Cycle ((k+1)*m))
    (hx : History (k+1) ((k+1)*m) x w m)
    (hX : History (k+1) ((k+1)*m) X W m)
    (hobs : ∀ t ≤ m, readout (k+1) m (x t)=readout (k+1) m (X t)) :
    ∀ i < (k+1)*m, (x 0).mark i=(X 0).mark i := by
  have hpow : 0 < 2^k := by positivity
  have hm1 : 1 < m := by omega
  have hn : k+1 ≤ (k+1)*m := by
    simpa using Nat.mul_le_mul_left (k+1) (by omega : 1 ≤ m)
  have hrecovery (t : ℕ) (ht : t < m) :
      (x t).mark (k+1)=(X t).mark (k+1) ∧
      (∀ i < k, coeff (w t) i=coeff (W t) i) ∧
      coeff (W t) k*(((X (t+1)).mark (k+1)/(x (t+1)).mark (k+1))^2)=coeff (w t) k := by
    obtain ⟨ha,hb,hc⟩ := hx t ht
    obtain ⟨hA,hB,hC⟩ := hX t ht
    have h := stride_recovers_coefficients k m hk hm (w t) (W t) hc hC
      (by rw [ha,hA]; exact hobs t (by omega))
      (by rw [hb,hB]; exact hobs (t+1) (by omega))
    simpa only [ha,hA,hb,hB] using h
  have hcoeff (t : ℕ) (ht : t+1 < m) : ∀ i ≤ k, coeff (w t) i=coeff (W t) i := by
    obtain ⟨_,hrest,hlast⟩ := hrecovery t (by omega)
    have hs := (hrecovery (t+1) ht).1
    have hlt : k+1 < (k+1)*m := by simpa using Nat.mul_lt_mul_of_pos_left hm1 (by omega : 0 < k+1)
    rw [← hs,div_self (mark_ne_zero (x (t+1)) hlt (by omega))] at hlast
    intro i hi
    by_cases he : i=k
    · rw [he]
      simpa using hlast.symm
    · exact hrest i (by omega)
  have htri (j : ℕ) : ∀ t l : ℕ, t+j < m → l < k+1 →
      (x t).mark ((k+1)*j+l)=(X t).mark ((k+1)*j+l) := by
    induction j with
    | zero =>
        intro t l ht hl
        obtain ⟨ha,hb,hc⟩ := hx t (by omega)
        obtain ⟨hA,hB,hC⟩ := hX t (by omega)
        simpa only [Nat.mul_zero,Nat.zero_add,ha,hA] using
          first_block_eq k (w t) (W t) hc hC (hrecovery t (by omega)).2.1 l hl hn
    | succ j ih =>
        intro t l ht hl
        obtain ⟨ha,hb,hc⟩ := hx t (by omega)
        obtain ⟨hA,hB,hC⟩ := hX t (by omega)
        have hindex : (k+1)*j+l+(k+1) ≤ (k+1)*m := by
          have h := Nat.mul_le_mul_left (k+1) (show j+2 ≤ m by omega)
          rw [Nat.mul_add] at h
          omega
        have h1 := block_eval k (w t) hc ((k+1)*j+l) hindex
        have h2 := block_eval k (W t) hC ((k+1)*j+l) hindex
        have hpoly := blockPoly_congr k (coeff (w t)) (coeff (W t)) 1 1
          (hcoeff t (by omega)) rfl
        rw [hb,ha,hpoly,ih (t+1) l (by omega) hl] at h1
        rw [hB,hA] at h2
        have he := h1.symm.trans h2
        rw [Nat.mul_succ]
        simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he
  intro i hi
  let j := i/(k+1)
  let l := i%(k+1)
  have hj : j < m := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mpr (by simpa [Nat.mul_comm] using hi)
  have hl : l < k+1 := Nat.mod_lt _ (by omega)
  have h := htri j 0 l (by omega) hl
  have he : (k+1)*j+l=i := by
    dsimp [j,l]
    exact Nat.div_add_mod i (k+1)
  simpa only [he] using h

/-- No deterministic quotient carrying the cyclic stride readout can
identify different initial markings of valid histories. -/
theorem stride_factor_lossless (k m : ℕ) (hk : 1 ≤ k) (hm : 2^k < m)
    (x X : ℕ → Cycle ((k+1)*m)) (w W : ℕ → ℕ → Cycle ((k+1)*m))
    (hx : History (k+1) ((k+1)*m) x w m)
    (hX : History (k+1) ((k+1)*m) X W m)
    {S : Type*} (advance : S→S) (decode : S→Fin m→ℂ)
    (s t : ℕ→S) (hs : ∀ j < m, s (j+1)=advance (s j))
    (ht : ∀ j < m, t (j+1)=advance (t j))
    (hr : ∀ j ≤ m, readout (k+1) m (x j)=decode (s j))
    (hR : ∀ j ≤ m, readout (k+1) m (X j)=decode (t j))
    (h0 : s 0=t 0) :
    ∀ i < (k+1)*m, (x 0).mark i=(X 0).mark i := by
  have he (j : ℕ) : j ≤ m → s j=t j := by
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
        intro hj
        rw [hs j (by omega),ht j (by omega),ih (by omega)]
  apply stride_word_recovers_marking k m hk hm x X w W hx hX
  intro j hj
  rw [hr j hj,hR j hj,he j hj]

/-- Every exact-period quadratic center is a fixed point of this actual
finite chart, with no assumption on the renormalization type. -/
theorem actual_center_cycle {n : ℕ} (hn : 2 < n) (c : ℂ) (hc : c ≠ 0)
    (hp : QuadraticEscape.orbit c n 0=0)
    (hd : ∀ {i j : ℕ}, i < n → j < n → i ≠ j →
      QuadraticEscape.orbit c i 0 ≠ QuadraticEscape.orbit c j 0) :
    ∃ x : Cycle n, (∀ i, x.mark i=QuadraticEscape.orbit c i 0/c) ∧ Pull x x := by
  let x : Cycle n :=
    { mark := fun i=>QuadraticEscape.orbit c i 0/c
      zero_mark := by simp [QuadraticEscape.orbit]
      one_mark := by simp [QuadraticEscape.orbit,hc]
      closing_mark := by simp [hp]
      distinct := by
        intro i j hi hj hij he
        apply hd hi hj hij
        field_simp [hc] at he
        exact he }
  have hcoef : x.mark 2-1=c := by
    change QuadraticEscape.orbit c 2 0/c-1=c
    simp only [QuadraticEscape.orbit,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add]
    field_simp [hc] <;> ring
  refine ⟨x,fun _=>rfl,?_⟩
  intro i hi
  rw [hcoef]
  change c*(QuadraticEscape.orbit c i 0/c)^2+1=((QuadraticEscape.orbit c i 0)^2+c)/c
  field_simp [hc] <;> ring

#print axioms stride_polynomial_identity
#print axioms stride_recovers_coefficients
#print axioms stride_word_recovers_marking
#print axioms stride_factor_lossless
#print axioms actual_center_cycle
end
end ThurstonStride
