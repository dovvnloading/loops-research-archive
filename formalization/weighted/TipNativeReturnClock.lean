import Period27IntervalSound
import QuadraticEscapeFullness
import Mathlib

/-!
# Actual 3/9 tip: the physical critical return clock

This uses the same signed dyadic recurrence and parameter bracket as
the accepted 3/9 direct-decoration audit (#155). The arithmetic
enclosures are transferred to actual real and complex polynomial
iterates. In particular the six-step pre-root branch clock is not
the critical return clock on the real spine. The whole terminal
packet leaves the spine through the first eight physical steps.

The obstruction concerns a specified source identification. It
does not rule out a different carrier or a different native block.
-/

namespace LoopsTipNativeReturnClock

open Set Function Topology
open LoopsFormal.Period27
open QuadraticEscape LoopsStationaryFiberDynamics

noncomputable section

/-- Exact real grid containment, with no rationality premise on x. -/
def Scaled (g : Int) (b : Bounds) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (g : ℝ) ∧ x * (g : ℝ) ≤ (b.hi : ℝ)

theorem scaled_add (g : Int) (a b : Bounds) (x y : ℝ)
    (hx : Scaled g a x) (hy : Scaled g b y) :
    Scaled g (addBounds a b) (x+y) := by
  change ((a.lo + b.lo : Int) : ℝ) ≤ (x+y) * (g : ℝ) ∧
    (x+y) * (g : ℝ) ≤ ((a.hi + b.hi : Int) : ℝ)
  push_cast
  rw [add_mul]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- The existing signed-floor/ceiling engine encloses a square of
an arbitrary real input, not just an integer or rational grid point. -/
theorem scaled_square (g : Int) (hg : 0 < g) (b : Bounds) (x : ℝ)
    (hx : Scaled g b x) : Scaled g (squareBoundsAt g b) (x^2) := by
  let L : Int := if b.lo ≤ 0 ∧ 0 ≤ b.hi then 0
    else min (b.lo*b.lo) (b.hi*b.hi)
  let U : Int := max (b.lo*b.lo) (b.hi*b.hi)
  let v : ℝ := x * (g : ℝ)
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hl : (b.lo : ℝ) ≤ v := hx.1
  have hh : v ≤ (b.hi : ℝ) := hx.2
  have hL : (L : ℝ) ≤ v^2 := by
    by_cases hc : b.lo ≤ 0 ∧ 0 ≤ b.hi
    · simp [L,hc,sq_nonneg]
    · by_cases hpos : 0 ≤ b.lo
      · have hp : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hpos
        have hm : L ≤ b.lo*b.lo := by
          simp only [L,hc,if_false]
          exact min_le_left _ _
        have hmR : (L : ℝ) ≤ (b.lo : ℝ)*(b.lo : ℝ) := by exact_mod_cast hm
        have hsq := mul_self_le_mul_self hp hl
        simpa only [pow_two] using hmR.trans hsq
      · have hneg : b.hi ≤ 0 := by omega
        have hn : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hneg
        have hm : L ≤ b.hi*b.hi := by
          simp only [L,hc,if_false]
          exact min_le_right _ _
        have hmR : (L : ℝ) ≤ (b.hi : ℝ)*(b.hi : ℝ) := by exact_mod_cast hm
        have hs := mul_self_le_mul_self (neg_nonneg.mpr hn) (neg_le_neg hh)
        have hs' : (b.hi : ℝ)*(b.hi : ℝ) ≤ v*v := by nlinarith only [hs]
        simpa only [pow_two] using hmR.trans hs'
  have hU : v^2 ≤ (U : ℝ) := by
    by_cases hv : 0 ≤ v
    · have hs := mul_self_le_mul_self hv hh
      have hm : b.hi*b.hi ≤ U := le_max_right _ _
      have hmR : (b.hi : ℝ)*(b.hi : ℝ) ≤ (U : ℝ) := by exact_mod_cast hm
      simpa only [pow_two] using hs.trans hmR
    · have hs := mul_self_le_mul_self (neg_nonneg.mpr (le_of_not_ge hv))
        (neg_le_neg hl)
      have hs' : v*v ≤ (b.lo : ℝ)*(b.lo : ℝ) := by nlinarith only [hs]
      have hm : b.lo*b.lo ≤ U := le_max_left _ _
      have hmR : (b.lo : ℝ)*(b.lo : ℝ) ≤ (U : ℝ) := by exact_mod_cast hm
      simpa only [pow_two] using hs'.trans hmR
  have hd : ((L / g : Int) : ℝ) * (g : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast signed_floor_rounds_outward L g hg
  have hu : (U : ℝ) ≤ ((-((-U)/g) : Int) : ℝ) * (g : ℝ) := by
    exact_mod_cast signed_ceil_rounds_outward U g hg
  change ((L/g : Int) : ℝ) ≤ x^2 * (g : ℝ) ∧
    x^2 * (g : ℝ) ≤ ((-((-U)/g) : Int) : ℝ)
  constructor
  · apply le_of_mul_le_mul_right _ hgR
    calc
      ((L/g : Int) : ℝ) * (g : ℝ) ≤ (L : ℝ) := hd
      _ ≤ v^2 := hL
      _ = x^2 * (g : ℝ) * (g : ℝ) := by dsimp [v]; ring
  · apply le_of_mul_le_mul_right _ hgR
    calc
      x^2 * (g : ℝ) * (g : ℝ) = v^2 := by dsimp [v]; ring
      _ ≤ (U : ℝ) := hU
      _ ≤ ((-((-U)/g) : Int) : ℝ) * (g : ℝ) := hu

/-- Genuine real polynomial iteration, in the same chronological
order as QuadraticEscape.orbit. -/
def realOrbit (c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => (realOrbit c n x)^2+c

theorem realOrbit_shift (c : ℝ) (n : ℕ) (x : ℝ) :
    realOrbit c (n+1) x = realOrbit c n (x^2+c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (realOrbit c (n+1) x)^2+c =
      (realOrbit c n (x^2+c))^2+c
    rw [ih]

theorem realOrbit_add (c : ℝ) (m n : ℕ) (x : ℝ) :
    realOrbit c (m+n) x = realOrbit c n (realOrbit c m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (realOrbit c (m+n) x)^2+c =
      (realOrbit c n (realOrbit c m x))^2+c
    rw [ih]

theorem complexOrbit_real (c : ℝ) (n : ℕ) (x : ℝ) :
    orbit (c : ℂ) n (x : ℂ) = (realOrbit c n x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (orbit (c : ℂ) n (x : ℂ))^2 + (c : ℂ) =
      ((realOrbit c n x)^2+c : ℝ)
    rw [ih]
    push_cast
    rfl

theorem realOrbit_continuous (n : ℕ) : Continuous (fun p : ℝ × ℝ =>
    realOrbit p.1 n p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    change Continuous (fun p : ℝ × ℝ => (realOrbit p.1 n p.2)^2+p.1)
    exact (ih.pow 2).add continuous_fst

theorem scaled_iteration (g : Int) (hg : 0 < g) (n : ℕ)
    (C B : Bounds) (c x : ℝ) (hc : Scaled g C c) (hx : Scaled g B x) :
    Scaled g (pointAfterAt g n C B) (realOrbit c n x) := by
  induction n generalizing B x with
  | zero => exact hx
  | succ n ih =>
    rw [realOrbit_shift]
    change Scaled g (pointAfterAt g n C (addBounds (squareBoundsAt g B) C))
      (realOrbit c n (x^2+c))
    exact ih _ _ (scaled_add g _ _ _ _ (scaled_square g hg B x hx) hc)

-- The original #155 parameter and the original grid resolution.
def grid : Int := 2^224
def key : Int := -607918036626757496169199575185708826140
def gridStep : Int := 2^96

def tipBracket : Bounds := ⟨key*gridStep,(key+1)*gridStep⟩
def tipLeft : ℝ := (key : ℝ)/2^128
def tipRight : ℝ := ((key+1 : Int) : ℝ)/2^128

theorem grid_positive : 0 < grid := by decide +kernel

theorem grid_real_positive : (0 : ℝ) < (grid : ℝ) := by
  exact_mod_cast grid_positive

theorem tipLeft_lt_right : tipLeft < tipRight := by
  norm_num [tipLeft,tipRight,key]

theorem tip_parameter_scaled (c : ℝ) (hc : c ∈ Icc tipLeft tipRight) :
    Scaled grid tipBracket c := by
  have hl : tipLeft * (grid : ℝ) = (tipBracket.lo : ℝ) := by
    norm_num [tipLeft,tipBracket,grid,gridStep,key]
  have hr : tipRight * (grid : ℝ) = (tipBracket.hi : ℝ) := by
    norm_num [tipRight,tipBracket,grid,gridStep,key]
  exact ⟨hl ▸ mul_le_mul_of_nonneg_right hc.1 grid_real_positive.le,
    hr ▸ mul_le_mul_of_nonneg_right hc.2 grid_real_positive.le⟩

def leftBox : Bounds := ⟨tipBracket.lo,tipBracket.lo⟩
def rightBox : Bounds := ⟨tipBracket.hi,tipBracket.hi⟩

theorem left_parameter_scaled : Scaled grid leftBox tipLeft := by
  constructor <;> norm_num [Scaled,leftBox,tipLeft,tipBracket,key,gridStep,grid]

theorem right_parameter_scaled : Scaled grid rightBox tipRight := by
  constructor <;> norm_num [Scaled,rightBox,tipRight,tipBracket,key,gridStep,grid]

theorem zero_scaled : Scaled grid zeroBound 0 := by
  simp [Scaled,zeroBound]

def P (c : ℝ) (n : ℕ) : ℝ := realOrbit c n 0

def endpointSumBox (C : Bounds) : Bounds :=
  addBounds (pointAfterAt grid 18 C zeroBound) (pointAfterAt grid 9 C zeroBound)

theorem endpoint_integer_signs :
    0 < (endpointSumBox leftBox).lo ∧ (endpointSumBox rightBox).hi < 0 := by
  decide +kernel

theorem tip_left_sign : 0 < P tipLeft 18 + P tipLeft 9 := by
  have h18 := scaled_iteration grid grid_positive 18 leftBox zeroBound
    tipLeft 0 left_parameter_scaled zero_scaled
  have h9 := scaled_iteration grid grid_positive 9 leftBox zeroBound
    tipLeft 0 left_parameter_scaled zero_scaled
  have hs := scaled_add grid _ _ _ _ h18 h9
  have hp : (0 : ℝ) < ((endpointSumBox leftBox).lo : ℝ) := by
    exact_mod_cast endpoint_integer_signs.1
  have h : (0 : ℝ) < (P tipLeft 18 + P tipLeft 9) * (grid : ℝ) :=
    hp.trans_le hs.1
  exact pos_of_mul_pos_left h grid_real_positive.le

theorem tip_right_sign : P tipRight 18 + P tipRight 9 < 0 := by
  have h18 := scaled_iteration grid grid_positive 18 rightBox zeroBound
    tipRight 0 right_parameter_scaled zero_scaled
  have h9 := scaled_iteration grid grid_positive 9 rightBox zeroBound
    tipRight 0 right_parameter_scaled zero_scaled
  have hs := scaled_add grid _ _ _ _ h18 h9
  have hp : ((endpointSumBox rightBox).hi : ℝ) < 0 := by
    exact_mod_cast endpoint_integer_signs.2
  have h : (P tipRight 18 + P tipRight 9) * (grid : ℝ) < 0 :=
    hs.2.trans_lt hp
  exact neg_of_mul_neg_left h grid_real_positive.le

theorem P_continuous (n : ℕ) : Continuous (fun c : ℝ => P c n) :=
  (realOrbit_continuous n).comp (continuous_id.prodMk continuous_const)

/-- The algebraic tip relation has an actual real solution in the
exact isolated source bracket. No witness is introduced as a field
of a proposed virtual block. -/
theorem exists_real_tip : ∃ c : ℝ, tipLeft < c ∧ c < tipRight ∧ P c 18 = -P c 9 := by
  let F : ℝ → ℝ := fun c => -(P c 18 + P c 9)
  have hF : Continuous F := ((P_continuous 18).add (P_continuous 9)).neg
  have hl : F tipLeft < 0 := neg_neg_of_pos tip_left_sign
  have hr : 0 < F tipRight := neg_pos.mpr tip_right_sign
  obtain ⟨c,hc,he⟩ := (intermediate_value_Icc tipLeft_lt_right.le
    hF.continuousOn) (show (0 : ℝ) ∈ Icc (F tipLeft) (F tipRight) from ⟨hl.le,hr.le⟩)
  refine ⟨c,?_,?_,?_⟩
  · exact lt_of_le_of_ne hc.1 (fun h => (ne_of_lt hl) (h ▸ he))
  · exact lt_of_le_of_ne hc.2 (fun h => (ne_of_gt hr) (h ▸ he))
  · change -(P c 18 + P c 9) = 0 at he
    linarith

/-- All remaining estimates hold for the *whole* closed bracket.
The source's separately verified uniqueness therefore suffices
to identify the accepted tip; the estimates are not root guesses. -/
def criticalBox (n : ℕ) : Bounds := pointAfterAt grid n tipBracket zeroBound

theorem critical_bounds (c : ℝ) (hc : c ∈ Icc tipLeft tipRight) (n : ℕ) :
    Scaled grid (criticalBox n) (P c n) :=
  scaled_iteration grid grid_positive n tipBracket zeroBound c 0
    (tip_parameter_scaled c hc) zero_scaled

def Outside10 (B : Bounds) : Prop :=
  10*B.hi < -grid ∨ grid < 10*B.lo

theorem outside10_real (B : Bounds) (x : ℝ) (hx : Scaled grid B x)
    (h : Outside10 B) : x < -(1:ℝ)/10 ∨ 1/10 < x := by
  have hg := grid_real_positive
  rcases h with h | h
  · left
    have hi : 10 * (B.hi : ℝ) < -(grid : ℝ) := by exact_mod_cast h
    apply (mul_lt_mul_iff_right₀ hg).mp
    linarith [hx.2]
  · right
    have hl : (grid : ℝ) < 10 * (B.lo : ℝ) := by exact_mod_cast h
    apply (mul_lt_mul_iff_right₀ hg).mp
    linarith [hx.1]

theorem first_eight_integer_outside (j : Fin 8) :
    Outside10 (criticalBox (j.val+1)) := by
  unfold Outside10
  revert j
  decide +kernel

theorem first_eight_real_outside (c : ℝ) (hc : c ∈ Icc tipLeft tipRight)
    (n : ℕ) (hn : 0 < n) (h9 : n < 9) :
    P c n < -(1:ℝ)/10 ∨ 1/10 < P c n := by
  let j : Fin 8 := ⟨n-1,by omega⟩
  have hj : j.val+1 = n := by dsimp [j]; omega
  have h := first_eight_integer_outside j
  rw [hj] at h
  exact outside10_real _ _ (critical_bounds c hc n) h

theorem cycle_hits_integer :
    -grid < 32*(criticalBox 9).lo ∧ (criticalBox 9).hi < 0 ∧
    0 < (criticalBox 18).lo ∧ 32*(criticalBox 18).hi < grid := by
  decide +kernel

theorem terminal_endpoint_bounds (c : ℝ) (hc : c ∈ Icc tipLeft tipRight) :
    -(1:ℝ)/32 < P c 9 ∧ P c 9 < 0 ∧ 0 < P c 18 ∧ P c 18 < 1/32 := by
  obtain ⟨h1,h2,h3,h4⟩ := cycle_hits_integer
  have h₁ : -(grid : ℝ) < 32*((criticalBox 9).lo : ℝ) := by exact_mod_cast h1
  have h₂ : ((criticalBox 9).hi : ℝ) < 0 := by exact_mod_cast h2
  have h₃ : 0 < ((criticalBox 18).lo : ℝ) := by exact_mod_cast h3
  have h₄ : 32*((criticalBox 18).hi : ℝ) < (grid : ℝ) := by exact_mod_cast h4
  have hb9 := critical_bounds c hc 9
  have hb18 := critical_bounds c hc 18
  have hg := grid_real_positive
  refine ⟨?_,?_,?_,?_⟩
  · apply (mul_lt_mul_iff_right₀ hg).mp
    linarith [hb9.1]
  · exact neg_of_mul_neg_left (hb9.2.trans_lt h₂) hg.le
  · exact pos_of_mul_pos_left (h₃.trans_le hb18.1) hg.le
  · apply (mul_lt_mul_iff_right₀ hg).mp
    linarith [hb18.2]

/-- The physical endpoint relation yields an actual periodic orbit
from time ten; the terminal packet is not a sixth-iterate fixed set. -/
theorem actual_period9_tail (c : ℝ) (h : P c 18 = -P c 9) (k : ℕ) :
    P c (19+k) = P c (10+k) := by
  induction k with
  | zero =>
    change (P c 18)^2+c = (P c 9)^2+c
    rw [h]
    ring
  | succ k ih =>
    change (P c (19+k))^2+c = (P c (10+k))^2+c
    rw [ih]

/-- Real fixed-point bracket for G=f^3, from the same outward
arithmetic used by the actual 3/9 source audit. -/
def aLowerBox : Bounds := ⟨3*grid/32,3*grid/32⟩
def aUpperBox : Bounds := ⟨grid/10, -((-grid)/10)⟩

theorem a_lower_scaled : Scaled grid aLowerBox (3/32:ℝ) := by
  constructor <;> norm_num [aLowerBox,grid]

theorem a_upper_scaled : Scaled grid aUpperBox (1/10:ℝ) := by
  constructor <;> norm_num [aUpperBox,grid]

theorem dividing_integer_bounds :
    32*(pointAfterAt grid 3 tipBracket aLowerBox).lo > 3*grid ∧
    10*(pointAfterAt grid 3 tipBracket aUpperBox).hi < grid := by
  decide +kernel

private theorem lower_from_scaled (g l x : ℝ) (hg : 0 < g)
    (h : l ≤ x*g) (h' : 3*g < 32*l) : 3/32 < x := by
  apply (mul_lt_mul_iff_right₀ hg).mp
  linarith only [h,h']

private theorem upper_from_scaled (g u x : ℝ) (hg : 0 < g)
    (h : x*g ≤ u) (h' : 10*u < g) : x < 1/10 := by
  apply (mul_lt_mul_iff_right₀ hg).mp
  linarith only [h,h']

private theorem fixed_of_signs (G : ℝ → ℝ) (hG : Continuous G)
    (hlo : (3/32:ℝ) < G (3/32)) (hhi : G (1/10) < 1/10) :
    ∃ a : ℝ, 3/32 < a ∧ a < 1/10 ∧ G a = a := by
  let F : ℝ → ℝ := fun x => x - G x
  have hF : Continuous F := continuous_id.sub hG
  have hlF : F (3/32) < 0 := sub_neg.mpr hlo
  have hrF : 0 < F (1/10) := sub_pos.mpr hhi
  obtain ⟨a,ha,he⟩ := (intermediate_value_Icc
    (by norm_num : (3/32:ℝ) ≤ 1/10) hF.continuousOn)
    (show (0:ℝ) ∈ Icc (F (3/32)) (F (1/10)) from ⟨hlF.le,hrF.le⟩)
  refine ⟨a,?_,?_,?_⟩
  · exact lt_of_le_of_ne ha.1 (fun h => (ne_of_lt hlF) (h ▸ he))
  · exact lt_of_le_of_ne ha.2 (fun h => (ne_of_gt hrF) (h ▸ he))
  · change a-G a = 0 at he
    linarith only [he]

theorem dividing_fixed_point_exists (c : ℝ) (hc : c ∈ Icc tipLeft tipRight) :
    ∃ a : ℝ, 3/32 < a ∧ a < 1/10 ∧ realOrbit c 3 a = a := by
  have hl : Scaled grid (pointAfterAt grid 3 tipBracket aLowerBox)
      (realOrbit c 3 (3/32)) :=
    scaled_iteration grid grid_positive 3 tipBracket aLowerBox c (3/32)
      (tip_parameter_scaled c hc) a_lower_scaled
  have hr : Scaled grid (pointAfterAt grid 3 tipBracket aUpperBox)
      (realOrbit c 3 (1/10)) :=
    scaled_iteration grid grid_positive 3 tipBracket aUpperBox c (1/10)
      (tip_parameter_scaled c hc) a_upper_scaled
  have hli : 3*(grid : ℝ) < 32*((pointAfterAt grid 3 tipBracket aLowerBox).lo : ℝ) := by
    exact_mod_cast dividing_integer_bounds.1
  have hri : 10*((pointAfterAt grid 3 tipBracket aUpperBox).hi : ℝ) < (grid : ℝ) := by
    exact_mod_cast dividing_integer_bounds.2
  exact fixed_of_signs (realOrbit c 3)
    ((realOrbit_continuous 3).comp (continuous_const.prodMk continuous_id))
    (lower_from_scaled _ _ _ grid_real_positive hl.1 hli)
    (upper_from_scaled _ _ _ grid_real_positive hr.2 hri)

/-- The physical planar spine and terminal packet are the exact
sets named by the accepted source, not a chosen quotient. -/
def spine (a : ℝ) : Set ℂ := Complex.ofReal '' Icc (-a) a

def terminal (c : ℝ) : Set ℂ := Complex.ofReal '' Icc (P c 9) (P c 18)

theorem real_mem_spine (a x : ℝ) : (x : ℂ) ∈ spine a ↔ x ∈ Icc (-a) a := by
  constructor
  · rintro ⟨z,hz,he⟩
    rw [Complex.ofReal_injective he] at hz
    exact hz
  · intro h
    exact ⟨x,h,rfl⟩

theorem critical_zero_in_terminal (c : ℝ) (hc : c ∈ Icc tipLeft tipRight) :
    (0 : ℂ) ∈ terminal c := by
  have hb := terminal_endpoint_bounds c hc
  exact ⟨0,⟨hb.2.1.le,hb.2.2.1.le⟩,by simp⟩

theorem terminal_inside_spine (c a : ℝ) (hc : c ∈ Icc tipLeft tipRight)
    (ha : 3/32 < a) : terminal c ⊆ spine a := by
  obtain ⟨h₁,_,_,h₄⟩ := terminal_endpoint_bounds c hc
  rintro _ ⟨x,hx,rfl⟩
  apply (real_mem_spine a x).2
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- The first positive PHYSICAL critical return to the proposed
spine is nine, not six (nor one or two G-steps). -/
theorem first_critical_spine_return_nine (c a : ℝ) (hc : c ∈ Icc tipLeft tipRight)
    (ha : 3/32 < a) (hb : a < 1/10) :
    orbit (c : ℂ) 9 0 ∈ spine a ∧
    ∀ n : ℕ, 0 < n → n < 9 → orbit (c : ℂ) n 0 ∉ spine a := by
  have hterm := terminal_endpoint_bounds c hc
  constructor
  · rw [← Complex.ofReal_zero,complexOrbit_real]
    apply (real_mem_spine _ _).2
    change -a ≤ P c 9 ∧ P c 9 ≤ a
    exact ⟨by linarith [hterm.1],by linarith [hterm.2.1]⟩
  · intro n hn h9 hmem
    have he : orbit (c : ℂ) n 0 = (P c n : ℂ) := by
      simpa only [Complex.ofReal_zero, P] using complexOrbit_real c n 0
    rw [he,real_mem_spine] at hmem
    rcases first_eight_real_outside c hc n hn h9 with h | h
    · linarith [hmem.1]
    · linarith [hmem.2]

theorem no_positive_return_in_six_window (c a : ℝ) (hc : c ∈ Icc tipLeft tipRight)
    (ha : 3/32 < a) (hb : a < 1/10) :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 6 ∧ orbit (c : ℂ) n 0 ∈ spine a := by
  rintro ⟨n,hn,h6,hmem⟩
  exact (first_critical_spine_return_nine c a hc ha hb).2 n hn (by omega) hmem

/-- Enclose the WHOLE terminal packet, not just a single marked point.
The exact interval box is [-1/32,1/32], containing K9 by the source. -/
def terminalBox : Bounds := ⟨-(grid/32),grid/32⟩

def terminalImageBox (n : ℕ) : Bounds :=
  pointAfterAt grid n tipBracket terminalBox

theorem terminal_box_scaled (x : ℝ) (hx : x ∈ Icc (-(1:ℝ)/32) (1/32)) :
    Scaled grid terminalBox x := by
  have hl : (-(1:ℝ)/32) * (grid : ℝ) = (terminalBox.lo : ℝ) := by
    norm_num [terminalBox,grid]
  have hh : (1/32:ℝ) * (grid : ℝ) = (terminalBox.hi : ℝ) := by
    norm_num [terminalBox,grid]
  exact ⟨hl ▸ mul_le_mul_of_nonneg_right hx.1 grid_real_positive.le,
    hh ▸ mul_le_mul_of_nonneg_right hx.2 grid_real_positive.le⟩

theorem terminal_image_integer_outside (j : Fin 8) :
    Outside10 (terminalImageBox (j.val+1)) := by
  unfold Outside10
  revert j
  decide +kernel

theorem terminal_image_outside (c a : ℝ) (hc : c ∈ Icc tipLeft tipRight)
    (hb : a < 1/10) (n : ℕ) (hn : 0 < n) (h9 : n < 9) :
    Disjoint (orbit (c : ℂ) n '' terminal c) (spine a) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨w,⟨x,hx,rfl⟩,rfl⟩ hz
  have hends := terminal_endpoint_bounds c hc
  have hbox : x ∈ Icc (-(1:ℝ)/32) (1/32) :=
    ⟨hends.1.le.trans hx.1,hx.2.trans hends.2.2.2.le⟩
  have hsc := scaled_iteration grid grid_positive n tipBracket terminalBox c x
    (tip_parameter_scaled c hc) (terminal_box_scaled x hbox)
  let j : Fin 8 := ⟨n-1,by omega⟩
  have hj : j.val+1 = n := by dsimp [j]; omega
  have h := terminal_image_integer_outside j
  rw [hj] at h
  have hout := outside10_real _ _ hsc h
  rw [complexOrbit_real,real_mem_spine] at hz
  rcases hout with hl | hr
  · linarith [hz.1]
  · linarith [hz.2]

/-- Any selected sixth-iterate domain mapping back to the spine is
disjoint from the entire terminal packet. This is true regardless
of the observation, the target tree, or the gate list. -/
theorem sixth_return_domain_excludes_terminal (c a : ℝ)
    (hc : c ∈ Icc tipLeft tipRight) (hb : a < 1/10)
    (A : Set ℂ) (hA : MapsTo (orbit (c : ℂ) 6) A (spine a)) :
    Disjoint A (terminal c) := by
  apply Set.disjoint_left.mpr
  intro x hx hxK
  exact Set.disjoint_left.mp (terminal_image_outside c a hc hb 6 (by decide) (by decide))
    ⟨x,hxK,rfl⟩ (hA hx)

/-- Necessary failure of the old window signature if the complete
source record includes the actual separately typed terminal arrow.
No choice of the two pre-root branch domains can repair it. -/
theorem no_complete_six_step_root_transition (c a : ℝ)
    (hc : c ∈ Icc tipLeft tipRight) (hb : a < 1/10)
    (used : Set ℂ) (hs : used ⊆ spine a)
    (hroot : orbit (c : ℂ) 6 '' terminal c ⊆ used) : False := by
  have h0 := critical_zero_in_terminal c hc
  have hu := hroot (mem_image_of_mem (orbit (c : ℂ) 6) h0)
  exact Set.disjoint_left.mp (terminal_image_outside c a hc hb 6 (by decide) (by decide))
    ⟨0,h0,rfl⟩ (hs hu)

/-- The stronger requirement to keep the actual critical orbit segment
through horizon six also cannot hold on this spine, even at the
stage-time G=f^3 checkpoints. -/
theorem no_complete_G_clock_six_window (c a : ℝ)
    (hc : c ∈ Icc tipLeft tipRight) (ha : 3/32 < a) (hb : a < 1/10)
    (used : Set ℂ) (hs : used ⊆ spine a)
    (h3 : orbit (c : ℂ) 3 0 ∈ used) : False :=
  (first_critical_spine_return_nine c a hc ha hb).2 3 (by decide) (by decide) (hs h3)

/-- The actual native period-three cycle for G=f^3 at the second
source scale, as given in the accepted terminal-nest proof. -/
def Gcycle (c : ℝ) : Set ℂ :=
  terminal c ∪ (orbit (c : ℂ) 3 '' terminal c ∪ orbit (c : ℂ) 6 '' terminal c)

/-- Neither of the other two actual native G-phase packets meets I. -/
theorem noncentral_G_phases_outside (c a : ℝ)
    (hc : c ∈ Icc tipLeft tipRight) (hb : a < 1/10) :
    Disjoint (orbit (c : ℂ) 3 '' terminal c) (spine a) ∧
      Disjoint (orbit (c : ℂ) 6 '' terminal c) (spine a) :=
  ⟨terminal_image_outside c a hc hb 3 (by decide) (by decide),
    terminal_image_outside c a hc hb 6 (by decide) (by decide)⟩

/-- Using the actual native terminal Hubbard-tree cycle as the
positive case cannot meet the old requirement that the complete
used support be contained in I. The complete cycle is an original
source requirement, not a gate list chosen after contraction. -/
theorem complete_native_G_cycle_not_on_spine (c a : ℝ)
    (hc : c ∈ Icc tipLeft tipRight) (hb : a < 1/10) :
    ¬ Gcycle c ⊆ spine a := by
  intro h
  have h0 := critical_zero_in_terminal c hc
  have him : orbit (c : ℂ) 3 0 ∈ orbit (c : ℂ) 3 '' terminal c :=
    ⟨0,h0,rfl⟩
  exact Set.disjoint_left.mp (noncentral_G_phases_outside c a hc hb).1
    him (h (show orbit (c : ℂ) 3 0 ∈ Gcycle c from Or.inr (Or.inl him)))

/-- Project the exact arrow-list restriction in the former
MatchesWindow test. The only two permitted domains return to I
under f^6; the actual source's separate terminal domain cannot
occur in either position, with either possible side label. -/
theorem complete_terminal_domain_not_two_branch_list (c a : ℝ)
    (hc : c ∈ Icc tipLeft tipRight) (hb : a < 1/10) (A B : Set ℂ)
    (hA : MapsTo (orbit (c : ℂ) 6) A (spine a))
    (hB : MapsTo (orbit (c : ℂ) 6) B (spine a)) (side : Bool) :
    (6,terminal c,side) ∉
      ([(6,A,false),(6,B,true)] : List (ℕ × Set ℂ × Bool)) := by
  intro h
  have h0 := critical_zero_in_terminal c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · have he : terminal c = A := congrArg (fun x : ℕ × Set ℂ × Bool => x.2.1) h
    exact Set.disjoint_left.mp (sixth_return_domain_excludes_terminal c a hc hb A hA)
      (he ▸ h0) h0
  · have he : terminal c = B := congrArg (fun x : ℕ × Set ℂ × Bool => x.2.1) h
    exact Set.disjoint_left.mp (sixth_return_domain_excludes_terminal c a hc hb B hB)
      (he ▸ h0) h0

/-- Nonvacuous physical witness: the source equation, the dividing
fixed-point bracket and the true first-return and whole-packet exit
claims hold for an actual real quadratic. This is NOT an existence
theorem for a complete native virtual-Molecule block. -/
theorem actual_tip_return_clock_witness :
    ∃ c a : ℝ, tipLeft < c ∧ c < tipRight ∧
      orbit (c : ℂ) 18 0 = -orbit (c : ℂ) 9 0 ∧
      3/32 < a ∧ a < 1/10 ∧ orbit (c : ℂ) 3 (a : ℂ) = (a : ℂ) ∧
      terminal c ⊆ spine a ∧ (0 : ℂ) ∈ terminal c ∧
      orbit (c : ℂ) 9 0 ∈ spine a ∧
      (∀ n : ℕ, 0 < n → n < 9 → orbit (c : ℂ) n 0 ∉ spine a) ∧
      (∀ n : ℕ, 0 < n → n < 9 →
        Disjoint (orbit (c : ℂ) n '' terminal c) (spine a)) := by
  obtain ⟨c,hl,hr,hroot⟩ := exists_real_tip
  have hc : c ∈ Icc tipLeft tipRight := ⟨hl.le,hr.le⟩
  obtain ⟨a,ha,hb,hfix⟩ := dividing_fixed_point_exists c hc
  have h9 := first_critical_spine_return_nine c a hc ha hb
  refine ⟨c,a,hl,hr,?_,ha,hb,?_,terminal_inside_spine c a hc ha,
    critical_zero_in_terminal c hc,h9.1,h9.2,terminal_image_outside c a hc hb⟩
  · have he18 : orbit (c : ℂ) 18 0 = (P c 18 : ℂ) := by
      simpa only [Complex.ofReal_zero, P] using complexOrbit_real c 18 0
    have he9 : orbit (c : ℂ) 9 0 = (P c 9 : ℂ) := by
      simpa only [Complex.ofReal_zero, P] using complexOrbit_real c 9 0
    rw [he18,he9,hroot]
    push_cast
    rfl
  · rw [complexOrbit_real,hfix]

end
end LoopsTipNativeReturnClock
