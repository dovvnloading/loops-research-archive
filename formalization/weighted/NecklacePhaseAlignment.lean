import Mathlib

/-!
# Phase-sensitive transport: finite first-harmonic energy calibration

No conformal or arithmetic symmetry is assumed in the finite inequality.
The cyclic samples can be the actual roots in their angular order, and
the weight is the standard character on their cyclic phase group.
-/
namespace NecklacePhaseAlignment

open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def moment {I : Type*} (s : Finset I) (w a : I → ℂ) : ℂ :=
  ∑ i∈s, a i*w i

def cost {I : Type*} (s : Finset I) (a b : I → ℂ) : ℝ :=
  ∑ i∈s, ‖a i-b i‖^2

theorem moment_cost_bound {I : Type*} (s : Finset I) (w a b : I → ℂ)
    (hw : ∀ i∈s, ‖w i‖=1) :
    ‖moment s w a-moment s w b‖^2 ≤ (s.card:ℝ)*cost s a b := by
  unfold moment cost
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  have h := norm_sum_le s (fun i => (a i-b i)*w i)
  have he : (∑ i∈s, ‖(a i-b i)*w i‖) = ∑ i∈s, ‖a i-b i‖ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [norm_mul,hw i hi,mul_one]
  rw [he] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun _ : I => (1:ℝ)) (fun i => ‖a i-b i‖)
  exact hsq.trans (by simpa using hcs)

/-- A general quantitative phase inequality. A and B are the two parent
readouts; C is the child readout; z is their relative phase. -/
theorem phase_charge (A B C z : ℂ) (U V : ℝ)
    (hz : ‖z‖=1) (hAB : B*z=A)
    (hU : ‖C-A‖^2≤U) (hV : ‖C-B‖^2≤V) :
    ‖z-1‖^2*‖A‖^2≤2*(U+V) := by
  have he : (z-1)*A=(A-B)*z := by
    linear_combination hAB
  have hnorm : ‖z-1‖*‖A‖=‖A-B‖ := by
    rw [← norm_mul,he,norm_mul,hz,mul_one]
  have hsq : ‖z-1‖^2*‖A‖^2=‖A-B‖^2 := by
    rw [← mul_pow,hnorm]
  have ht : ‖A-B‖≤‖C-A‖+‖C-B‖ := by
    have hh := norm_add_le (A-C) (C-B)
    have heq : (A-C)+(C-B)=A-B := by ring
    rw [heq,norm_sub_rev A C] at hh
    exact hh
  rw [hsq]
  have hp := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [hp,hU,hV,sq_nonneg (‖C-A‖-‖C-B‖)]

section Cyclic
variable {G : Type*} [AddCommGroup G] [Fintype G]

def weights (χ : G → ℂ) (ω : Bool → ℂ) (x : G×Bool) : ℂ :=
  χ x.1*ω x.2

def lifted (p : G → ℂ) (a : G) (x : G×Bool) : ℂ :=
  p (x.1+a)

def reversed (p : G → ℂ) (a : G) (x : G×Bool) : ℂ :=
  p (-x.1+a)

theorem weight_unit (χ : G → ℂ) (ω : Bool → ℂ)
    (hχ : ∀ j,‖χ j‖=1) (hω : ∀ b,‖ω b‖=1) (x : G×Bool) :
    ‖weights χ ω x‖=1 := by rw [weights,norm_mul,hχ,hω,one_mul]

/-- Exact first-harmonic rotation of a two-child parent assignment.
This is valid on any finite cyclic character, without numerical phases. -/
theorem rotation_moment (χ : G → ℂ) (ω : Bool → ℂ) (p : G → ℂ)
    (hχ : ∀ i j, χ (i+j)=χ i*χ j) (a : G) :
    moment Finset.univ (weights χ ω) (lifted p a)*χ a =
      moment Finset.univ (weights χ ω) (lifted p 0) := by
  classical
  unfold moment weights lifted
  rw [Finset.sum_mul]
  calc
    _ = ∑ x : G×Bool, p (x.1+a)*(χ (x.1+a)*ω x.2) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hχ]
      ring
    _ = ∑ x : G×Bool, p (x.1+0)*(χ x.1*ω x.2) := by
      apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl Bool))
      intro x
      simp [Equiv.prodCongr]

/-- Reflected angular order replaces the first positive harmonic by
the negative harmonic, and multiplies it by a unit phase. -/
theorem reflection_moment (χ : G → ℂ) (ω : Bool → ℂ) (p : G → ℂ)
    (hχ : ∀ i j, χ (i+j)=χ i*χ j) (a : G) :
    moment Finset.univ (weights χ ω) (reversed p a) =
      χ a*moment Finset.univ (weights (fun j => χ (-j)) ω) (lifted p 0) := by
  classical
  unfold moment weights reversed lifted
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv
    (Equiv.prodCongr ((Equiv.neg G).trans (Equiv.addRight a)) (Equiv.refl Bool))
  intro x
  change p (-x.1+a)*(χ x.1*ω x.2)=
    χ a*(p ((-x.1+a)+0)*(χ (-(-x.1+a))*ω x.2))
  have h : χ x.1=χ a*χ (-(-x.1+a)) := by
    rw [← hχ]
    congr 1
    abel
  rw [h,add_zero]
  ring

/-- Phase calibration using the exact finite two-child pairing and
the physical squared Euclidean matching costs. -/
theorem cyclic_shift_energy (χ : G → ℂ) (ω : Bool → ℂ) (p : G → ℂ)
    (q : G×Bool → ℂ)
    (hχ : ∀ i j, χ (i+j)=χ i*χ j)
    (hu : ∀ j,‖χ j‖=1) (hw : ∀ b,‖ω b‖=1) (a : G) :
    ‖χ a-1‖^2*‖moment Finset.univ (weights χ ω) (lifted p 0)‖^2 ≤
      2*((Fintype.card (G×Bool):ℝ)*
          (cost Finset.univ q (lifted p 0)+cost Finset.univ q (lifted p a))) := by
  have h0 := moment_cost_bound Finset.univ (weights χ ω) q (lifted p 0)
    (fun x _ => weight_unit χ ω hu hw x)
  have h1 := moment_cost_bound Finset.univ (weights χ ω) q (lifted p a)
    (fun x _ => weight_unit χ ω hu hw x)
  simp only [Finset.card_univ] at h0 h1
  have h := phase_charge _ _ _ _ _ _ (hu a)
    (rotation_moment χ ω p hχ a) h0 h1
  convert h using 1 <;> ring

theorem reflected_energy_barrier (χ : G → ℂ) (ω : Bool → ℂ) (p : G → ℂ)
    (q : G×Bool → ℂ)
    (hχ : ∀ i j, χ (i+j)=χ i*χ j)
    (hu : ∀ j,‖χ j‖=1) (hw : ∀ b,‖ω b‖=1) (a : G) :
    (‖moment Finset.univ (weights χ ω) q‖-
      ‖moment Finset.univ (weights (fun j => χ (-j)) ω) (lifted p 0)‖)^2 ≤
      (Fintype.card (G×Bool):ℝ)*cost Finset.univ q (reversed p a) := by
  have h := moment_cost_bound Finset.univ (weights χ ω) q (reversed p a)
    (fun x _ => weight_unit χ ω hu hw x)
  rw [Finset.card_univ,reflection_moment χ ω p hχ a] at h
  let C := moment Finset.univ (weights χ ω) q
  let B := moment Finset.univ (weights (fun j => χ (-j)) ω) (lifted p 0)
  have h1 := norm_sub_norm_le C (χ a*B)
  have h2 := norm_sub_norm_le (χ a*B) C
  rw [norm_mul,hu a,one_mul] at h1 h2
  rw [norm_sub_rev (χ a*B) C] at h2
  have hab : |‖C‖-‖B‖|≤‖C-χ a*B‖ := abs_le.mpr ⟨by linarith, h1⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at hsq
  exact hsq.trans h
end Cyclic

/-- The two nontrivial Laurent jet coefficients are forced by the
actual leading-coefficient identities of the normalized root. The
coefficient comparison for the physical polynomial is in ALIGNMENT.md. -/
theorem normalized_root_two_jet (d A B : ℝ) (hd : 0<d)
    (hA : d*A=d/2)
    (hB : d*B+d*(d-1)/2*A^2=d*(d-2)/8) :
    A=1/2 ∧ B= -1/8 := by
  have ha : A=1/2 := by
    have h : d*(A-1/2)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd.ne')
  rw [ha] at hB
  have hb : d*(B+1/8)=0 := by nlinarith only [hB]
  exact ⟨ha,by
    have h := (mul_eq_zero.mp hb).resolve_left hd.ne'
    linarith⟩

end
end NecklacePhaseAlignment
