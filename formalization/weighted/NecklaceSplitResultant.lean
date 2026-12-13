import QuadraticCriticalTransversality
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Exact split-homotopy resultant

The same-radius phase-preserving deformation is an actual integer
critical-polynomial homotopy. The theorem uses the Sylvester resultant,
with no root-label assumptions and no approximated roots.
-/
namespace NecklaceSplitResultant
open Polynomial LoopsQuadraticTransversality
noncomputable section
set_option maxHeartbeats 1000000

/-- Resultant under a linear perturbation of a monic polynomial.
The degree padding in the Sylvester resultant is kept explicitly. -/
theorem monic_linear_shift_resultant (f : ℤ[X]) (hf : f.Monic)
    (hd : 1<f.natDegree) (v : ℤ) :
    f.resultant (f+C v*X)=v^f.natDegree*(-1:ℤ)^f.natDegree*f.eval 0 := by
  let D := f.natDegree
  have hlin : (C v*X).natDegree≤1 := by
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; norm_num)
  have hgd : (f+C v*X).natDegree=D :=
    natDegree_add_eq_left_of_natDegree_lt (hlin.trans_lt hd)
  have he : f+C v*X=C v*X+f*1 := by ring
  have hD : 1≤D := by dsimp [D]; omega
  have hh : (1:ℤ[X]).natDegree+D≤D := by simp
  change f.resultant (f+C v*X) D (f+C v*X).natDegree=_
  rw [hgd,he,resultant_add_mul_right f (C v*X) 1 D D hh le_rfl,
    resultant_C_mul_right]
  have hpad : f.resultant X D D=f.resultant X D 1 := by
    calc
      _ = f.resultant X D (1+(D-1)) := by rw [Nat.add_sub_of_le hD]
      _ = f.coeff D^(D-1)*f.resultant X D 1 :=
        resultant_add_right_deg f X D 1 (D-1) (by simp)
      _ = _ := by rw [show f.coeff D=1 from hf,one_pow,one_mul]
  rw [hpad]
  have hx : f.resultant X D 1=(-1:ℤ)^D*f.eval 0 := by
    have hzero := resultant_X_sub_C_right f D (0:ℤ) le_rfl
    rw [map_zero, sub_zero] at hzero
    exact hzero
  rw [hx]
  ring

def splitPoly (R t : ℤ) (n : ℕ) : ℤ[X] :=
  orbitPoly (n+1)^2+C t*X-C R

theorem split_monic_degree (R t : ℤ) (n : ℕ) :
    (splitPoly R t n).Monic ∧ (splitPoly R t n).natDegree=2^(n+1) := by
  obtain ⟨hm,hd⟩ := orbitPoly_monic_degree n
  have hp := hm.pow 2
  have hdeg : (orbitPoly (n+1)^2).natDegree=2^(n+1) := by
    rw [hm.natDegree_pow,hd,pow_succ,Nat.mul_comm]
  have hlin : (C t*X-C R).natDegree≤1 := by
    have h1 : (C t*X).natDegree≤1 :=
      natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; norm_num)
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_C]; exact max_le h1 (by decide))
  have hlt : (C t*X-C R).natDegree<(orbitPoly (n+1)^2).natDegree := by
    rw [hdeg]
    exact hlin.trans_lt (by
      simpa using Nat.pow_lt_pow_right (a := 2) (by decide) (by omega : 0<n+1))
  have he : splitPoly R t n=orbitPoly (n+1)^2+(C t*X-C R) := by
    unfold splitPoly
    ring
  rw [he]
  exact ⟨hp.add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hdeg⟩

theorem orbit_poly_eval_zero (n : ℕ) : (orbitPoly n).eval 0=0 := by
  induction n with
  | zero => simp [orbitPoly]
  | succ n ih => simp [orbitPoly,ih]

theorem split_eval_zero (R t : ℤ) (n : ℕ) :
    (splitPoly R t n).eval 0= -R := by
  simp [splitPoly,orbit_poly_eval_zero]

theorem split_difference (R t u : ℤ) (n : ℕ) :
    splitPoly R u n=splitPoly R t n+C (u-t)*X := by
  unfold splitPoly
  rw [map_sub]
  ring

/-- Exact all-pairs resultant at arbitrary integer coupling times,
for every positive actual iteration n+1 and every integer target R. -/
theorem actual_split_resultant (R t u : ℤ) (n : ℕ) :
    (splitPoly R t n).resultant (splitPoly R u n)=
      -R*(u-t)^(2^(n+1)) := by
  obtain ⟨hm,hd⟩ := split_monic_degree R t n
  have hgt : 1<(splitPoly R t n).natDegree := by
    rw [hd]
    simpa using Nat.pow_lt_pow_right (a := 2) (by decide) (by omega : 0<n+1)
  rw [split_difference R t u n,monic_linear_shift_resultant _ hm hgt,hd,split_eval_zero]
  have hsign : (-1:ℤ)^(2^(n+1))=1 := by
    rw [show (2:ℕ)^(n+1)=2*2^n by rw [pow_succ]; omega,pow_mul]
    norm_num
  rw [hsign]
  ring

theorem split_resultant_nonzero (R t u : ℤ) (n : ℕ)
    (hR : R≠0) (htu : u≠t) :
    (splitPoly R t n).resultant (splitPoly R u n)≠0 := by
  rw [actual_split_resultant]
  exact mul_ne_zero (neg_ne_zero.mpr hR) (pow_ne_zero _ (sub_ne_zero.mpr htu))

end
end NecklaceSplitResultant
