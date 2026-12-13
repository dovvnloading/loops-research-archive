import QuadraticCriticalTransversality
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Incompatible clocks in the actual critical-polynomial genealogy

The residue polynomial is a reduction of the actual integer polynomial,
not a separately chosen finite-field model. The arithmetic obstruction is
independent of the analytic ordering of its complex roots.
-/
namespace NecklaceArithmeticClock

open Polynomial LoopsQuadraticTransversality
noncomputable section
set_option maxHeartbeats 1000000

def sample (R : ℤ) (n : ℕ) : ℤ[X] := orbitPoly (n+1)-C R

theorem sample_monic_degree (R : ℤ) (n : ℕ) :
    (sample R n).Monic ∧ (sample R n).natDegree=2^n := by
  obtain ⟨hm,hd⟩ := orbitPoly_monic_degree n
  have hlt : (C R).natDegree < (orbitPoly (n+1)).natDegree := by
    rw [natDegree_C,hd]
    positivity
  unfold sample
  exact ⟨hm.sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- The actual resultant, not merely a numerical product over approximate roots. -/
theorem adjacent_resultant (R : ℤ) (n : ℕ) :
    (sample R n).resultant (sample R (n+1)) =
      (-1:ℤ)^(2^n)*(sample R n).eval (R-R^2) := by
  let f := sample R n
  let g := sample R (n+1)
  let l : ℤ[X] := X-C (R-R^2)
  let p := orbitPoly (n+1)+C R
  obtain ⟨hm,hd⟩ := sample_monic_degree R n
  have hfd : f.natDegree=2^n := hd
  have hfm : f.Monic := hm
  have hgd : g.natDegree=2^(n+1) := (sample_monic_degree R (n+1)).2
  have hp : p.natDegree ≤ 2^n := by
    dsimp [p]
    exact (natDegree_add_le _ _).trans (by
      rw [(orbitPoly_monic_degree n).2,natDegree_C,max_eq_left (Nat.zero_le _)])
  have hl : l.natDegree ≤ 1 := by
    dsimp [l]
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_X,natDegree_C]; omega)
  have he : g=l+f*p := by
    change orbitPoly (n+2)-C R =
      (X-C (R-R^2))+(orbitPoly (n+1)-C R)*(orbitPoly (n+1)+C R)
    rw [orbitPoly]
    simp only [map_sub,map_pow]
    ring
  have hpow : (2:ℕ)^(n+1)=2^n+2^n := by rw [pow_succ]; omega
  have hdeg : p.natDegree+2^n ≤ 2^(n+1) := by omega
  have hcoeff : f.coeff (2^n)=1 := by
    rw [← hfd]
    exact hfm
  change f.resultant g f.natDegree g.natDegree =
    (-1:ℤ)^(2^n)*f.eval (R-R^2)
  rw [hfd,hgd,he,resultant_add_mul_right f l p _ _ hdeg hfd.le]
  have hplus : (2:ℕ)^(n+1)=1+(2^(n+1)-1) := by
    have hh : 0 < (2:ℕ)^(n+1) := by positivity
    omega
  rw [hplus,resultant_add_right_deg f l _ _ _ hl,hcoeff,one_pow,one_mul]
  exact resultant_X_sub_C_right f _ _ hfd.le

def intOrbit (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => intOrbit c n^2+c

theorem int_orbit_eval (c : ℤ) (n : ℕ) :
    (orbitPoly n).eval c=intOrbit c n := by
  induction n with
  | zero => simp [orbitPoly,intOrbit]
  | succ n ih => simp [orbitPoly,intOrbit,ih]

theorem sample_eval (R c : ℤ) (n : ℕ) :
    (sample R n).eval c=intOrbit c (n+1)-R := by
  simp [sample,int_orbit_eval]

/-- At c=R-R², R itself is a fixed point. Its distance from the
integer critical orbit therefore satisfies an exact multiplicative recurrence. -/
theorem fixed_defect_step (R : ℤ) (n : ℕ) :
    intOrbit (R-R^2) (n+1)-R =
      (intOrbit (R-R^2) n+R)*(intOrbit (R-R^2) n-R) := by
  change intOrbit (R-R^2) n^2+(R-R^2)-R=_
  ring

/-- Exact dyadic exponent, with odd quotient exhibited explicitly.
n is zero-based, so the first critical polynomial has index n=0. -/
theorem fixed_defect_odd (s n : ℕ) (hs : 2 ≤ s) :
    ∃ a : ℤ, intOrbit ((2:ℤ)^s-((2:ℤ)^s)^2) (n+1)-(2:ℤ)^s =
      (2:ℤ)^(2*s+(s+1)*n)*(2*a+1) := by
  let R : ℤ := (2:ℤ)^s
  change ∃ a : ℤ, intOrbit (R-R^2) (n+1)-R=
    (2:ℤ)^(2*s+(s+1)*n)*(2*a+1)
  induction n with
  | zero =>
    refine ⟨-1,?_⟩
    simp only [Nat.mul_zero,Nat.add_zero,intOrbit,zero_pow (by decide : (2:ℕ)≠0),zero_add]
    dsimp [R]
    rw [show 2*s=s*2 by omega,pow_mul]
    ring
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let e : ℕ := 2*s+(s+1)*n
    let b : ℕ := e-(s+2)
    have he : s+2+b=e := by
      dsimp [b,e]
      omega
    have hp : (2:ℤ)^e=(2:ℤ)^(s+1)*2*(2:ℤ)^b := by
      rw [← pow_succ,← pow_add,he]
    have hsum : intOrbit (R-R^2) (n+1)+R =
      (2:ℤ)^(s+1)*(2*((2:ℤ)^b*(2*a+1))+1) := by
      change intOrbit (R-R^2) (n+1)-R=(2:ℤ)^e*(2*a+1) at ha
      rw [hp] at ha
      have hR : (2:ℤ)^(s+1)=2*R := by
        dsimp [R]
        rw [pow_succ]
        ring
      rw [hR] at ha ⊢
      linear_combination ha
    let v : ℤ := (2:ℤ)^b*(2*a+1)
    refine ⟨2*a*v+a+v,?_⟩
    change intOrbit (R-R^2) (n+1+1)-R=_
    rw [fixed_defect_step,hsum,ha]
    have hn : 2*s+(s+1)*(n+1)=(s+1)+(2*s+(s+1)*n) := by ring
    rw [hn,pow_add]
    dsimp [v]
    ring

theorem power_of_two_exact (x : ℤ) (e : ℕ)
    (h : ∃ a : ℤ, x=(2:ℤ)^e*(2*a+1)) :
    (2:ℤ)^e ∣ x ∧ ¬ (2:ℤ)^(e+1) ∣ x := by
  obtain ⟨a,ha⟩ := h
  constructor
  · exact ⟨2*a+1,ha⟩
  · rintro ⟨b,hb⟩
    rw [ha,pow_succ,mul_assoc] at hb
    have he : (2:ℤ)^e ≠ 0 := pow_ne_zero _ (by norm_num)
    have hc := mul_left_cancel₀ he hb
    omega

/-- Exact 2-adic valuation of every consecutive-level resultant at
escape target 2^s, for every s≥2, in the integer divisibility form. -/
theorem adjacent_resultant_dyadic_exact (s n : ℕ) (hs : 2 ≤ s) :
    let R : ℤ := (2:ℤ)^s
    let D := (sample R n).resultant (sample R (n+1))
    (2:ℤ)^(2*s+(s+1)*n) ∣ D ∧
      ¬ (2:ℤ)^(2*s+(s+1)*n+1) ∣ D := by
  dsimp only
  apply power_of_two_exact
  obtain ⟨a,ha⟩ := fixed_defect_odd s n hs
  rw [adjacent_resultant,sample_eval,ha]
  by_cases hn : n=0
  · subst n
    refine ⟨-a-1,?_⟩
    simp
    ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have he : (-1:ℤ)^(2^(k+1))=1 := by
      rw [pow_succ,Nat.mul_comm,pow_mul]
      norm_num
    exact ⟨a,by rw [he,one_mul]⟩

section Residue

variable (K : Type*) [Field K] [CharP K 2]

/-- Actual reduction of the critical polynomial into characteristic two. -/
def residue (n : ℕ) : K[X] := (orbitPoly n).map (Int.castRingHom K)

theorem residue_zero : residue K 0=0 := by simp [residue,orbitPoly]

theorem residue_succ (n : ℕ) :
    residue K (n+1)=residue K n^2+X := by simp [residue,orbitPoly]

theorem even_sample_reduction (R : ℤ) (hR : (R:K)=0) (n : ℕ) :
    (sample R n).map (Int.castRingHom K)=residue K (n+1) := by
  unfold sample residue
  rw [Polynomial.map_sub, Polynomial.map_C]
  change _ - C (R : K) = _
  rw [hR, map_zero, sub_zero]

theorem residue_monic_degree (n : ℕ) :
    (residue K (n+1)).Monic ∧ (residue K (n+1)).natDegree=2^n := by
  obtain ⟨hm,hd⟩ := orbitPoly_monic_degree n
  unfold residue
  exact ⟨hm.map _,(natDegree_map_of_leadingCoeff_ne_zero _
    (by rw [hm.leadingCoeff]; simp)).trans hd⟩

theorem residue_derivative (n : ℕ) :
    (residue K (n+1)).derivative=1 := by
  have htwo : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [residue_succ,derivative_add,derivative_sq,derivative_X,htwo,C_0,zero_mul,zero_mul,zero_add]

theorem residue_separable (n : ℕ) : (residue K (n+1)).Separable := by
  rw [separable_def']
  exact ⟨0,1,by simp [residue_derivative]⟩

def tEval (n : ℕ) (x : K) : K := (residue K n).eval x

theorem trace_eval_succ (n : ℕ) (x : K) :
    tEval K (n+1) x=(tEval K n x)^2+x := by simp [tEval,residue_succ]

theorem trace_clock (n : ℕ) (x : K) :
    (tEval K n x)^2+tEval K n x=x^(2^n)+x := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have htwo : (2:K)=0 := CharP.cast_eq_zero K 2
  induction n with
  | zero =>
    simp only [tEval,residue_zero,eval_zero,zero_pow (by decide : (2:ℕ)≠0),
      add_zero,pow_zero,pow_one]
    rw [← two_mul,htwo,zero_mul]
  | succ n ih =>
    have hx : x^2+x^2=0 := by rw [← two_mul,htwo,zero_mul]
    calc
      _ = ((tEval K n x)^2+tEval K n x)^2+x^2+x := by
        rw [trace_eval_succ,add_pow_char _ _ 2,add_pow_char _ _ 2]
        ring
      _ = _ := by
        rw [ih,add_pow_char _ _ 2,show (2:ℕ)^(n+1)=2^n*2 by exact pow_succ 2 n,pow_mul]
        rw [show (x^(2^n))^2+x^2+x^2+x =
          (x^(2^n))^2+(x^2+x^2)+x by ring,hx,add_zero]

theorem trace_frobenius (n : ℕ) (x : K) :
    tEval K n (x^2)=(tEval K n x)^2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  induction n with
  | zero => simp [tEval,residue_zero]
  | succ n ih =>
    rw [trace_eval_succ,trace_eval_succ,ih,add_pow_char _ _ 2]

theorem trace_root_clock (n : ℕ) (x : K) (h : tEval K n x=0) :
    x^(2^n)=x := by
  have htwo : (2:K)=0 := CharP.cast_eq_zero K 2
  have hsum := trace_clock K n x
  rw [h] at hsum
  simp at hsum
  have hx : x+x=0 := by rw [← two_mul,htwo,zero_mul]
  linear_combination -hsum-hx

theorem trace_iterated_stability (m k : ℕ) (x : K) (hx : tEval K m x=0) :
    tEval K m (x^(2^k))=0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ,pow_mul,trace_frobenius,ih]; simp

theorem equivariant_clock_transfer (m k : ℕ) (F : K → K)
    (hF : ∀ x, tEval K m x=0 → F (x^2)=(F x)^2)
    (x : K) (hx : tEval K m x=0) :
    F (x^(2^k))=(F x)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_mul,hF _ (trace_iterated_stability K m k x hx),ih]

/-- A Frobenius-compatible map from consecutive source roots can hit
only prime-field parent roots; no surjectivity hypothesis is needed. -/
theorem adjacent_equivariant_image_small (n : ℕ) (F : K → K)
    (hF : ∀ x, tEval K (n+1) x=0 → F (x^2)=(F x)^2)
    (x : K) (hx : tEval K (n+1) x=0)
    (hy : tEval K n (F x)=0) :
    F x=0 ∨ F x=1 := by
  have h1 := trace_root_clock K n (F x) hy
  have h2 := equivariant_clock_transfer K (n+1) (n+1) F hF x hx
  rw [trace_root_clock K (n+1) x hx,pow_succ,pow_mul,h1] at h2
  have hprod : F x*(F x-1)=0 := by linear_combination -h2
  rcases mul_eq_zero.mp hprod with h|h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

variable [IsAlgClosed K]

def rootsAt (n : ℕ) : Finset K := by
  classical
  exact (residue K (n+1)).roots.toFinset

theorem roots_at_card (n : ℕ) : (rootsAt K n).card=2^n := by
  classical
  unfold rootsAt
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (residue_separable K n)),
    IsAlgClosed.card_roots_eq_natDegree,(residue_monic_degree K n).2]

theorem mem_roots_at (n : ℕ) (x : K) :
    x ∈ rootsAt K n ↔ tEval K (n+1) x=0 := by
  classical
  unfold rootsAt tEval
  rw [Multiset.mem_toFinset,mem_roots (residue_monic_degree K n).1.ne_zero]
  rfl

/-- Consecutive iteration clocks cannot have a surjective Frobenius-compatible
parent map, as soon as the actual target has four or more roots. -/
theorem no_adjacent_equivariant_surjection (n : ℕ) (hn : 2 ≤ n)
    (F : K → K)
    (hF : ∀ x, tEval K (n+2) x=0 → F (x^2)=(F x)^2) :
    ¬ (∀ y ∈ rootsAt K n, ∃ x ∈ rootsAt K (n+1), F x=y) := by
  classical
  intro hsurj
  have hsub : rootsAt K n ⊆ ({0,1}:Finset K) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hsurj y hy
    have h := adjacent_equivariant_image_small K (n+1) F hF x
      ((mem_roots_at K (n+1) x).mp hx) ((mem_roots_at K n (F x)).mp hy)
    simpa using h
  have hcard := Finset.card_le_card hsub
  rw [roots_at_card] at hcard
  have htwo : ({0,1}:Finset K).card=2 := by simp
  rw [htwo] at hcard
  have hp : (2:ℕ)^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  norm_num at hp
  omega

end Residue
end
end NecklaceArithmeticClock
