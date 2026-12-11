import PolynomialClockParity

/-!
# Odd polynomial clock rigidity by ramification counting

Two opposite fibers of an odd intermediate chart have square-factor
descriptions. Their residual factors exhaust its derivative. This
forces every nonlinear odd-degree three-edge chain to live at equal
parameters, with the nonzero case necessarily the Chebyshev parameter.
-/

namespace PolynomialClockDelay

open Polynomial
noncomputable section
set_option maxHeartbeats 4000000

def PairShape (c d : ℂ) (p u v : P) : Prop :=
  p-C d = (X-C c)*u^2 ∧ p+C d = (X+C c)*v^2

theorem shape_eval_left {c d : ℂ} {p u v : P} (h : PairShape c d p u v) (z : ℂ) :
    p.eval z-d = (z-c)*(u.eval z)^2 := by
  have e := congrArg (fun q : P => q.eval z) h.1
  simpa using e

theorem shape_eval_right {c d : ℂ} {p u v : P} (h : PairShape c d p u v) (z : ℂ) :
    p.eval z+d = (z+c)*(v.eval z)^2 := by
  have e := congrArg (fun q : P => q.eval z) h.2
  simpa using e

theorem shape_mark {c d : ℂ} {p u v : P} (h : PairShape c d p u v) :
    p.eval c = d := by
  have e := shape_eval_left h c
  simpa using e

theorem shape_factors_nonzero {c d : ℂ} {p u v : P} (hp : 0 < p.natDegree)
    (h : PairShape c d p u v) : u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · intro hu
    have e := congrArg natDegree h.1
    simp [hu] at e
    omega
  · intro hv
    have e := congrArg natDegree h.2
    simp [hv] at e
    omega

theorem shape_degrees {c d : ℂ} {p u v : P} (hp : 0 < p.natDegree)
    (h : PairShape c d p u v) :
    p.natDegree = 1+2*u.natDegree ∧ p.natDegree = 1+2*v.natDegree := by
  obtain ⟨hu,hv⟩ := shape_factors_nonzero hp h
  constructor
  · have e := congrArg natDegree h.1
    rw [natDegree_sub_C, natDegree_mul (X_sub_C_ne_zero c) (pow_ne_zero 2 hu),
      natDegree_X_sub_C, natDegree_pow] at e
    exact e
  · have e := congrArg natDegree h.2
    rw [natDegree_add_C, natDegree_mul (X_add_C_ne_zero c) (pow_ne_zero 2 hv),
      natDegree_X_add_C, natDegree_pow] at e
    exact e

theorem shape_derivative_left {c d : ℂ} {p u v : P} (h : PairShape c d p u v) :
    p.derivative = u*(u+C 2*(X-C c)*u.derivative) := by
  have e := congrArg derivative h.1
  simp only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X,
    derivative_pow, one_sub_zero, one_mul, Nat.reduceSub, Nat.cast_ofNat, pow_one] at e
  linear_combination e

theorem shape_derivative_right {c d : ℂ} {p u v : P} (h : PairShape c d p u v) :
    p.derivative = v*(v+C 2*(X+C c)*v.derivative) := by
  have e := congrArg derivative h.2
  simp only [derivative_add, derivative_C, add_zero, derivative_mul, derivative_X,
    derivative_pow, one_mul, Nat.reduceSub, Nat.cast_ofNat, pow_one] at e
  linear_combination e

/-- The two residual factors are coprime because their two fibers
have distinct values. An explicit Bezout certificate avoids any
analytic assumptions about critical points. -/
theorem shape_coprime {c d : ℂ} {p u v : P} (hd : d ≠ 0)
    (h : PairShape c d p u v) : IsCoprime u v := by
  let k : ℂ := (2*d)⁻¹
  have hk : k*(2*d) = 1 := inv_mul_cancel₀ (mul_ne_zero (by norm_num) hd)
  have hkc : C k * (C (2*d) : P) = 1 := by rw [← map_mul,hk,map_one]
  have he : (X+C c)*v^2-(X-C c)*u^2 = C (2*d) := by
    rw [← h.1, ← h.2, map_mul]
    norm_num
    ring
  refine ⟨-(C k*(X-C c)*u), C k*(X+C c)*v, ?_⟩
  calc
    _ = C k*((X+C c)*v^2-(X-C c)*u^2) := by ring
    _ = 1 := by rw [he,hkc]

/-- Degree exhaustion: the product of the two fiber factors is
the derivative, up to a nonzero constant. -/
theorem shape_derivative_exhaustion {c d : ℂ} {p u v : P} (hd : d ≠ 0)
    (hp : 0 < p.natDegree) (h : PairShape c d p u v) :
    ∃ k : ℂ, k ≠ 0 ∧ p.derivative = u*v*C k := by
  obtain ⟨hu,hv⟩ := shape_factors_nonzero hp h
  have hdvdU : u ∣ p.derivative := ⟨_,shape_derivative_left h⟩
  have hdvdV : v ∣ p.derivative := ⟨_,shape_derivative_right h⟩
  obtain ⟨a,ha⟩ := (shape_coprime hd h).mul_dvd hdvdU hdvdV
  have hder : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have ha0 : a ≠ 0 := by
    intro hz
    apply hder
    simp [ha,hz]
  obtain ⟨hn,hm⟩ := shape_degrees hp h
  have he := congrArg natDegree ha
  rw [natDegree_derivative, natDegree_mul (mul_ne_zero hu hv) ha0,
    natDegree_mul hu hv] at he
  have hadeg : a.natDegree = 0 := by omega
  have hac : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero hadeg
  refine ⟨a.coeff 0,?_,?_⟩
  · intro hz
    apply ha0
    simp [hac,hz]
  · rwa [← hac]

theorem shape_critical_values {c d : ℂ} {p u v : P} (hd : d ≠ 0)
    (hp : 0 < p.natDegree) (h : PairShape c d p u v) (z : ℂ)
    (hz : p.derivative.eval z = 0) : p.eval z = d ∨ p.eval z = -d := by
  obtain ⟨k,hk,he⟩ := shape_derivative_exhaustion hd hp h
  rw [he,eval_mul,eval_mul,eval_C] at hz
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hk) with hu | hv
  · left
    have e := shape_eval_left h z
    rw [hu,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at e
    exact sub_eq_zero.mp e
  · right
    have e := shape_eval_right h z
    rw [hv,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at e
    exact eq_neg_of_add_eq_zero_left e

theorem shape_unramified_mark {c d : ℂ} {p u v : P} (hd : d ≠ 0)
    (hp : 0 < p.natDegree) (h : PairShape c d p u v) :
    p.derivative.eval c ≠ 0 := by
  obtain ⟨hu,hv⟩ := shape_factors_nonzero hp h
  obtain ⟨k,hk,he⟩ := shape_derivative_exhaustion hd hp h
  have hh : u*(u+C 2*(X-C c)*u.derivative)=u*(v*C k) := by
    calc
      _ = p.derivative := (shape_derivative_left h).symm
      _ = _ := by rw [he,mul_assoc]
  have hc := mul_left_cancel₀ hu hh
  have ev := congrArg (fun q : P => q.eval c) hc
  have ev' : u.eval c = v.eval c*k := by simpa using ev
  have huval : u.eval c ≠ 0 := by
    intro hz
    rw [hz] at ev'
    have hvval := (mul_eq_zero.mp ev'.symm).resolve_right hk
    have e := shape_eval_right h c
    rw [shape_mark h,hvval] at e
    have hdz : d = 0 := by linear_combination (1/2:ℂ)*e
    exact hd hdz
  intro hz
  rw [shape_derivative_left h] at hz
  have hsq : (u.eval c)^2 = 0 := by simpa [pow_two] using hz
  exact pow_ne_zero 2 huval hsq

theorem shape_unramified_right_unique {c d : ℂ} {p u v : P}
    (h : PairShape c d p u v) (z : ℂ) (hz : p.eval z = -d)
    (hder : p.derivative.eval z ≠ 0) : z = -c := by
  have hv : v.eval z ≠ 0 := by
    intro hv
    apply hder
    rw [shape_derivative_right h,eval_mul,hv,zero_mul]
  have e := shape_eval_right h z
  rw [hz,neg_add_cancel] at e
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero 2 hv))

theorem shape_has_critical_left {c d : ℂ} {p u v : P}
    (hp : 1 < p.natDegree) (h : PairShape c d p u v) :
    ∃ z : ℂ, p.eval z = d ∧ p.derivative.eval z = 0 := by
  have hn := (shape_degrees (by omega) h).1
  have hu : 0 < u.natDegree := by omega
  have hdeg : u.degree ≠ 0 := by
    intro hz
    have hz' := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hz)
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root u hdeg
  change u.eval z = 0 at hz
  refine ⟨z,?_,?_⟩
  · have e := shape_eval_left h z
    simpa [hz,sub_eq_zero] using e
  · rw [shape_derivative_left h,eval_mul,hz,zero_mul]

/-- The zero target does not evade the odd-degree argument. The
root at c has odd multiplicity in the first factorization and even
multiplicity in the reflected factorization unless c=0. -/
theorem shape_zero_target {c : ℂ} {p u v : P} (hp : 0 < p.natDegree)
    (h : PairShape c 0 p u v) : c = 0 := by
  classical
  by_contra hc
  obtain ⟨hu,hv⟩ := shape_factors_nonzero hp h
  have hneg : c ≠ -c := by
    intro he
    apply hc
    linear_combination (1/2:ℂ)*he
  have e1 : p = (X-C c)*u^2 := by simpa using h.1
  have e2 : p = (X-C (-c))*v^2 := by simpa [sub_neg_eq_add] using h.2
  have h1 : p.rootMultiplicity c = 1+(u.rootMultiplicity c+u.rootMultiplicity c) := by
    rw [e1,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero c) (pow_ne_zero 2 hu)),
      rootMultiplicity_X_sub_C_self,pow_two,rootMultiplicity_mul (mul_ne_zero hu hu)]
  have h2 : p.rootMultiplicity c = v.rootMultiplicity c+v.rootMultiplicity c := by
    rw [e2,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero (-c)) (pow_ne_zero 2 hv)),
      rootMultiplicity_X_sub_C,if_neg hneg,pow_two,rootMultiplicity_mul (mul_ne_zero hv hv),
      zero_add]
  omega

theorem odd_linear_form {p : P} (hdeg : p.natDegree = 1) (ho : OddP p) :
    ∃ a : ℂ, a ≠ 0 ∧ p = C a*X := by
  obtain ⟨a,ha,b,hp⟩ := natDegree_eq_one.mp hdeg
  have hz := odd_zero ho
  rw [← hp] at hz
  have hb : b = 0 := by simpa using hz
  exact ⟨a,ha,by simpa [hb] using hp.symm⟩

theorem odd_three_edges {c d : ℂ} {A B D E : P}
    (hab : Edge c d A B) (hbd : Edge c d B D) (hde : Edge c d D E)
    (hp : 0 < A.natDegree) (ho : Odd A.natDegree) : c = d := by
  have hAB := edge_degree hab
  have hBD := edge_degree hbd
  have hnB : 0 < B.natDegree := by omega
  have hnD : 0 < D.natDegree := by omega
  have hAo : OddP A := edge_odd (by intro hz; simp [hz] at hp) ho hab
  have hBo : OddP B := edge_odd (by intro hz; simp [hz] at hnB)
    (by rwa [← hAB]) hbd
  have hDo : OddP D := edge_odd (by intro hz; simp [hz] at hnD)
    (by rwa [← hBD,← hAB]) hde
  obtain ⟨u,v,hu,hv⟩ := odd_target_pair hab hAo hBo
  obtain ⟨w,t,hw,ht⟩ := odd_target_pair hbd hBo hDo
  have hB : PairShape c d B u v := ⟨hu,hv⟩
  have hD : PairShape c d D w t := ⟨hw,ht⟩
  by_cases hc : c = 0
  · have he := shape_mark hB
    rw [hc,odd_zero hBo] at he
    exact hc.trans he
  by_cases hd : d = 0
  · subst d
    exact shape_zero_target hnB hB
  by_cases hlin : A.natDegree = 1
  · obtain ⟨a,ha,haB⟩ := odd_linear_form (by omega : B.natDegree = 1) hBo
    obtain ⟨b,hb,hbD⟩ := odd_linear_form (by omega : D.natDegree = 1) hDo
    have h1 : a*c = d := by simpa [haB] using shape_mark hB
    have h2 : b*c = d := by simpa [hbD] using shape_mark hD
    have heq : a=b := by
      have e : (a-b)*c=0 := by linear_combination h1-h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hc)
    have e : b*(1+c)=a^2+d := by simpa [haB,hbD] using edge_eval hbd 1
    have hs : a*(a-1)=0 := by linear_combination -e+h2+heq
    have hone := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left ha)
    simpa [hone] using h1
  · obtain ⟨z,hz,hzder⟩ := shape_has_critical_left (by omega) hB
    have hz0 : z ≠ 0 := by
      intro he
      apply hd
      rw [he,odd_zero hBo] at hz
      exact hz.symm
    have e := edge_derivative_eval hbd z
    rw [hzder,mul_zero] at e
    have hcrit := (mul_eq_zero.mp e).resolve_left hz0
    have him := edge_eval hbd z
    rw [hz] at him
    rcases shape_critical_values hd hnD hD _ hcrit with h' | h'
    · have e' : d^2=0 := by linear_combination him-h'
      exact False.elim (pow_ne_zero 2 hd e')
    · have e' : d*(d+2)=0 := by linear_combination him-h'
      have hd2 : d = -2 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e').resolve_left hd)
      have hder := edge_derivative_eval hbd c
      rw [shape_mark hB] at hder
      have hDder : D.derivative.eval (c^2+c) ≠ 0 := by
        intro he
        rw [he,mul_zero] at hder
        exact mul_ne_zero hd (shape_unramified_mark hd hnB hB) hder.symm
      have him' := edge_eval hbd c
      rw [shape_mark hB] at him'
      have hz' : D.eval (c^2+c) = -d := by rw [him',hd2]; norm_num
      have hcc := shape_unramified_right_unique hD _ hz' hDder
      have hprod : c*(c+2)=0 := by linear_combination hcc
      have hc2 : c = -2 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hprod).resolve_left hc)
      exact hc2.trans hd2.symm

end
end PolynomialClockDelay
