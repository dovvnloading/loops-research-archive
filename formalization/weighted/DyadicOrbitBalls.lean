import RationalParameterGrid
import QuadraticTrappingEscape

/-!
# Outward-rounded complex orbit balls

The executable state uses signed integer center coordinates and a natural
error radius at one fixed scale. The proof bounds every actual complex
orbit in the input parameter disk, not just its center trajectory.
-/
namespace LoopsDyadicOrbitBalls

open Set Metric
open LoopsPersistentParameterJoins
open LoopsRationalParameterGrid

def S : ℕ := 2^64
noncomputable def SR : ℝ := (S : ℝ)

theorem S_pos : 0 < S := by decide
theorem SR_pos : 0 < SR := by unfold SR; exact_mod_cast S_pos

noncomputable def point (u v : ℤ) : ℂ := ⟨(u:ℝ)/SR,(v:ℝ)/SR⟩

def normIndex (u v : ℤ) : ℕ := (u*u+v*v).toNat
def loNorm (u v : ℤ) : ℕ := (normIndex u v).sqrt
def hiNorm (u v : ℤ) : ℕ := loNorm u v+1

theorem normIndex_cast (u v : ℤ) :
    (normIndex u v : ℝ) = (u:ℝ)^2+(v:ℝ)^2 := by
  have h : 0 ≤ u*u+v*v := by nlinarith [sq_nonneg u,sq_nonneg v]
  have h' : ((normIndex u v : ℕ) : ℤ) = u*u+v*v := Int.toNat_of_nonneg h
  have h'' : (normIndex u v : ℝ) = (u:ℝ)*(u:ℝ)+(v:ℝ)*(v:ℝ) := by
    exact_mod_cast h'
  rw [h'']
  ring

theorem point_norm_sq (u v : ℤ) :
    ‖point u v‖^2 = (normIndex u v : ℝ)/SR^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,normIndex_cast]
  change ((u:ℝ)/SR)*((u:ℝ)/SR)+((v:ℝ)/SR)*((v:ℝ)/SR) = _
  ring

theorem loNorm_sound (u v : ℤ) : (loNorm u v : ℝ)/SR ≤ ‖point u v‖ := by
  have h : (loNorm u v : ℝ)^2 ≤ (normIndex u v : ℝ) := by
    unfold loNorm
    exact_mod_cast Nat.sqrt_le' (normIndex u v)
  apply (sq_le_sq₀ (div_nonneg (Nat.cast_nonneg _) SR_pos.le) (norm_nonneg _)).mp
  rw [div_pow,point_norm_sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem hiNorm_sound (u v : ℤ) : ‖point u v‖ ≤ (hiNorm u v : ℝ)/SR := by
  have h : (normIndex u v : ℝ) ≤ (hiNorm u v : ℝ)^2 := by
    unfold hiNorm loNorm
    exact_mod_cast (Nat.lt_succ_sqrt' (normIndex u v)).le
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) SR_pos.le)).mp
  rw [div_pow,point_norm_sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem point_sub (a b u v : ℤ) : point a b-point u v = point (a-u) (b-v) := by
  apply Complex.ext <;>
    simp [point,Complex.sub_re,Complex.sub_im] <;> ring

/-- Every signed integer floor division loses at most one coordinate unit. -/
theorem rounded_coordinate (z : ℤ) :
    |(z:ℝ)/SR^2-((z/(S:ℤ):ℤ):ℝ)/SR| ≤ 1/SR := by
  have hS : 0 < (S:ℤ) := by exact_mod_cast S_pos
  have h1 : ((z/(S:ℤ):ℤ):ℝ)*SR ≤ (z:ℝ) := by
    unfold SR
    exact_mod_cast Int.ediv_mul_le z hS.ne'
  have h2 : (z:ℝ) < (((z/(S:ℤ):ℤ):ℝ)+1)*SR := by
    unfold SR
    exact_mod_cast Int.lt_ediv_add_one_mul_self z hS
  have heq : (z:ℝ)/SR^2-((z/(S:ℤ):ℤ):ℝ)/SR =
      ((z:ℝ)-((z/(S:ℤ):ℤ):ℝ)*SR)/SR^2 := by
    field_simp [SR_pos.ne']
    <;> ring
  rw [heq,abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _))]
  calc
    _ ≤ SR/SR^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 1/SR := by field_simp [SR_pos.ne']

structure Ball where
  u : ℤ
  v : ℤ
  e : ℕ
deriving Repr

def zero : Ball := ⟨0,0,0⟩

def advance (a b : ℤ) (ε : ℕ) (B : Ball) : Ball :=
  ⟨(B.u*B.u-B.v*B.v)/(S:ℤ)+a,
    (2*B.u*B.v)/(S:ℤ)+b,
    ((2*hiNorm B.u B.v+B.e)*B.e)/S+ε+3⟩

noncomputable def Encloses (B : Ball) (z : ℂ) : Prop :=
  ‖z-point B.u B.v‖ ≤ (B.e:ℝ)/SR

/-- The two coordinate roundings together lose at most 2/S in complex
norm. No floating-point arithmetic is used. -/
theorem rounding_sound (a b u v : ℤ) :
    ‖(point u v)^2+point a b-
      point ((u*u-v*v)/(S:ℤ)+a) ((2*u*v)/(S:ℤ)+b)‖ ≤ 2/SR := by
  let w := (point u v)^2+point a b-
      point ((u*u-v*v)/(S:ℤ)+a) ((2*u*v)/(S:ℤ)+b)
  have hre : w.re = ((u*u-v*v:ℤ):ℝ)/SR^2-
      (((u*u-v*v)/(S:ℤ):ℤ):ℝ)/SR := by
    dsimp [w]
    simp only [point,pow_two,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Int.cast_add,Int.cast_sub,Int.cast_mul]
    ring
  have him : w.im = ((2*u*v:ℤ):ℝ)/SR^2-
      (((2*u*v)/(S:ℤ):ℤ):ℝ)/SR := by
    dsimp [w]
    simp only [point,pow_two,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  change ‖w‖ ≤ 2/SR
  apply (Complex.norm_le_abs_re_add_abs_im w).trans
  rw [hre,him]
  calc
    _ ≤ 1/SR+1/SR := add_le_add (rounded_coordinate (u*u-v*v))
      (rounded_coordinate (2*u*v))
    _ = 2/SR := by ring

/-- Uniform propagation of the entire parameter disk and entire
previous orbit ball. The ceiling in the error recurrence is outward. -/
theorem advance_sound (a b : ℤ) (ε : ℕ) (B : Ball) (c z : ℂ)
    (hc : ‖c-point a b‖ ≤ (ε:ℝ)/SR) (hz : Encloses B z) :
    Encloses (advance a b ε B) (z^2+c) := by
  let w := point B.u B.v
  let w' := point ((B.u*B.u-B.v*B.v)/(S:ℤ)+a)
    ((2*B.u*B.v)/(S:ℤ)+b)
  let N : ℝ := hiNorm B.u B.v
  let E : ℝ := B.e
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hzr : ‖z-w‖ ≤ E/SR := hz
  have hw : ‖w‖ ≤ N/SR := hiNorm_sound B.u B.v
  have hsum : ‖z+w‖ ≤ (2*N+E)/SR := by
    have ht : ‖z+w‖ ≤ ‖z-w‖+‖w+w‖ := by
      rw [show z+w=(z-w)+(w+w) by abel]
      exact norm_add_le _ _
    have ht' := norm_add_le w w
    calc
      _ ≤ E/SR+(N/SR+N/SR) := ht.trans (add_le_add hzr
        (ht'.trans (add_le_add hw hw)))
      _ = _ := by ring
  have hprod : ‖(z-w)*(z+w)‖ ≤ ((2*N+E)*E)/SR^2 := by
    rw [norm_mul]
    calc
      _ ≤ (E/SR)*((2*N+E)/SR) :=
        mul_le_mul hzr hsum (norm_nonneg _) (div_nonneg hE SR_pos.le)
      _ = _ := by ring
  have hr : ‖w^2+point a b-w'‖ ≤ 2/SR :=
    rounding_sound a b B.u B.v
  have htotal : ‖z^2+c-w'‖ ≤ ((2*N+E)*E)/SR^2+(ε:ℝ)/SR+2/SR := by
    rw [show z^2+c-w'=(z-w)*(z+w)+(c-point a b)+(w^2+point a b-w') by ring]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hprod hc)) hr)
  let k : ℕ := (2*hiNorm B.u B.v+B.e)*B.e
  have hk : (k:ℝ) ≤ ((k/S:ℕ):ℝ)*SR+SR := by
    have hi : k < (k/S+1)*S :=
      (Nat.div_lt_iff_lt_mul S_pos).mp (Nat.lt_succ_self _)
    have hh : (k:ℝ) < (((k/S:ℕ):ℝ)+1)*SR := by
      unfold SR
      exact_mod_cast hi
    linarith
  have hk' : (k:ℝ) = (2*N+E)*E := by
    dsimp [k,N,E]
    push_cast
    ring
  have hq : ((2*N+E)*E)/SR^2 ≤ (((k/S:ℕ):ℝ)+1)/SR := by
    rw [← hk']
    calc
      _ ≤ (((k/S:ℕ):ℝ)*SR+SR)/SR^2 :=
        div_le_div_of_nonneg_right hk (sq_nonneg _)
      _ = _ := by field_simp [SR_pos.ne'] <;> ring
  change ‖z^2+c-w'‖ ≤ ((k/S+ε+3:ℕ):ℝ)/SR
  push_cast
  calc
    _ ≤ ((2*N+E)*E)/SR^2+(ε:ℝ)/SR+2/SR := htotal
    _ ≤ (((k/S:ℕ):ℝ)+1)/SR+(ε:ℝ)/SR+2/SR :=
      add_le_add (add_le_add hq le_rfl) le_rfl
    _ = _ := by ring

theorem zero_encloses : Encloses zero 0 := by
  have hz : point 0 0 = 0 := by apply Complex.ext <;> simp [point]
  simp [Encloses,zero,hz]

def trace (a b : ℤ) (ε : ℕ) : ℕ → Ball
  | 0 => zero
  | n+1 => advance a b ε (trace a b ε n)

theorem trace_sound (a b : ℤ) (ε : ℕ) (c : ℂ)
    (hc : ‖c-point a b‖ ≤ (ε:ℝ)/SR) (n : ℕ) :
    Encloses (trace a b ε n) (QuadraticEscape.orbit c n 0) := by
  induction n with
  | zero => exact zero_encloses
  | succ n ih => exact advance_sound a b ε _ c _ hc ih

def escaped (B : Ball) : Bool := decide (5*S+B.e < loNorm B.u B.v)

theorem escaped_sound (B : Ball) (z : ℂ) (hz : Encloses B z)
    (he : escaped B = true) : 5 < ‖z‖ := by
  have hh : 5*S+B.e < loNorm B.u B.v := of_decide_eq_true he
  have hh' : 5*SR+(B.e:ℝ) < (loNorm B.u B.v:ℝ) := by
    unfold SR
    exact_mod_cast hh
  have hl := loNorm_sound B.u B.v
  have htr : ‖point B.u B.v‖ ≤ ‖z‖+‖z-point B.u B.v‖ := by
    have hx := norm_sub_le z (z-point B.u B.v)
    rwa [show z-(z-point B.u B.v)=point B.u B.v by abel] at hx
  have hh'' : 5+(B.e:ℝ)/SR < (loNorm B.u B.v:ℝ)/SR := by
    calc
      _ = (5*SR+(B.e:ℝ))/SR := by field_simp [SR_pos.ne'] <;> ring
      _ < _ := div_lt_div_of_pos_right hh' SR_pos
  unfold Encloses at hz
  linarith

def escapeFrom (a b : ℤ) (ε : ℕ) : ℕ → Ball → Bool
  | 0,_ => false
  | n+1,B =>
    let C := advance a b ε B
    if escaped C then true
    else if 2*S < C.e then false
    else escapeFrom a b ε n C

theorem orbit_succ_start (c z : ℂ) (n : ℕ) :
    QuadraticEscape.orbit c (n+1) z =
      QuadraticEscape.orbit c n (z^2+c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (QuadraticEscape.orbit c (n+1) z)^2+c =
      (QuadraticEscape.orbit c n (z^2+c))^2+c
    rw [ih]

theorem escapeFrom_sound (a b : ℤ) (ε : ℕ) (c : ℂ)
    (hc : ‖c-point a b‖ ≤ (ε:ℝ)/SR) (n : ℕ) (B : Ball) (z : ℂ)
    (hz : Encloses B z) (h : escapeFrom a b ε n B = true) :
    ∃ k ≤ n, 5 < ‖QuadraticEscape.orbit c k z‖ := by
  induction n generalizing B z with
  | zero => simp [escapeFrom] at h
  | succ n ih =>
    let C := advance a b ε B
    have hC : Encloses C (z^2+c) := advance_sound a b ε B c z hc hz
    change (if escaped C then true else
      if 2*S < C.e then false else escapeFrom a b ε n C) = true at h
    by_cases he : escaped C = true
    · exact ⟨1,by omega,escaped_sound C _ hC he⟩
    · by_cases hstop : 2*S < C.e
      · simp [he,hstop] at h
      · have hnext : escapeFrom a b ε n C = true := by simpa [he,hstop] using h
        obtain ⟨k,hk,hk'⟩ := ih C (z^2+c) hC hnext
        exact ⟨k+1,by omega,by rwa [orbit_succ_start]⟩

/-- The actual orbit enters a prescribed dyadic disk if the numerical
center's upper norm bound plus its outward radius fits in that disk. -/
def hit (B : Ball) (u v : ℤ) (R : ℕ) : Prop :=
  hiNorm (B.u-u) (B.v-v)+B.e ≤ R

instance (B : Ball) (u v : ℤ) (R : ℕ) : Decidable (hit B u v R) :=
  inferInstanceAs (Decidable (hiNorm (B.u-u) (B.v-v)+B.e ≤ R))

theorem hit_sound (B : Ball) (z : ℂ) (u v : ℤ) (R : ℕ)
    (hz : Encloses B z) (hh : hit B u v R) :
    ‖z-point u v‖ ≤ (R:ℝ)/SR := by
  have h : (hiNorm (B.u-u) (B.v-v):ℝ)+(B.e:ℝ) ≤ (R:ℝ) := by
    exact_mod_cast hh
  have ht : ‖z-point u v‖ ≤ ‖z-point B.u B.v‖+‖point B.u B.v-point u v‖ := by
    rw [show z-point u v=(z-point B.u B.v)+(point B.u B.v-point u v) by abel]
    exact norm_add_le _ _
  rw [point_sub] at ht
  have hn := hiNorm_sound (B.u-u) (B.v-v)
  unfold Encloses at hz
  have hdiv := div_le_div_of_nonneg_right h SR_pos.le
  rw [add_div] at hdiv
  linarith

end LoopsDyadicOrbitBalls
