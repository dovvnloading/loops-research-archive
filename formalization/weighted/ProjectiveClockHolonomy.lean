import Mathlib

/-!
# Projective clock holonomy for actual quadratic maps

Each clock has its own arbitrary invertible complex projective frame.
The equation is written in homogeneous coordinates, so it does not
exclude poles or presume that infinity is preserved. Five distinct
finite probes on each edge suffice. Three edges identify the parameter;
two edges do not, even when every frame is affine.
-/

namespace ProjectiveClockHolonomy

open Polynomial
noncomputable section

set_option maxHeartbeats 2000000

structure Frame where
  a : ℂ
  b : ℂ
  u : ℂ
  v : ℂ

def det (M : Frame) : ℂ := M.a*M.v-M.b*M.u

def act (M : Frame) (p : ℂ × ℂ) : ℂ × ℂ :=
  (M.a*p.1+M.b*p.2, M.u*p.1+M.v*p.2)

def quadratic (c : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1^2+c*p.2^2, p.2^2)

def wedge (p q : ℂ × ℂ) : ℂ := p.1*q.2-p.2*q.1

def Live (p : ℂ × ℂ) : Prop := p.1 ≠ 0 ∨ p.2 ≠ 0

def residual (c d : ℂ) (M N : Frame) (x y : ℂ) : ℂ :=
  wedge (act N (quadratic c (x,y))) (quadratic d (act M (x,y)))

def Compatible (c d : ℂ) (M N : Frame) : Prop :=
  ∀ x y : ℂ, residual c d M N x y = 0

def Diagonal (M : Frame) : Prop := M.b = 0 ∧ M.u = 0

def Anti (M : Frame) : Prop := M.a = 0 ∧ M.v = 0

theorem act_live (M : Frame) (hM : det M ≠ 0)
    (p : ℂ × ℂ) (hp : Live p) : Live (act M p) := by
  by_contra h
  have h1 : (act M p).1 = 0 := by
    by_contra hn
    exact h (Or.inl hn)
  have h2 : (act M p).2 = 0 := by
    by_contra hn
    exact h (Or.inr hn)
  simp only [act, Prod.fst, Prod.snd] at h1 h2
  have e1 : det M*p.1 = 0 := by
    unfold det
    linear_combination M.v*h1-M.b*h2
  have e2 : det M*p.2 = 0 := by
    unfold det
    linear_combination M.a*h2-M.u*h1
  rcases hp with hp | hp
  · exact hp ((mul_eq_zero.mp e1).resolve_left hM)
  · exact hp ((mul_eq_zero.mp e2).resolve_left hM)

theorem quadratic_live (c : ℂ) (p : ℂ × ℂ) (hp : Live p) :
    Live (quadratic c p) := by
  by_cases hy : p.2 = 0
  · left
    rcases hp with hx | hy'
    · simpa [quadratic, hy] using pow_ne_zero 2 hx
    · exact False.elim (hy' hy)
  · right
    exact pow_ne_zero 2 hy

theorem wedge_from_common (p q r : ℂ × ℂ) (hp : Live p)
    (hpq : wedge p q = 0) (hpr : wedge p r = 0) : wedge q r = 0 := by
  rcases hp with hx | hy
  · have he : p.1 * wedge q r = 0 := by
      calc
        _ = q.1*wedge p r-r.1*wedge p q := by unfold wedge; ring
        _ = 0 := by rw [hpq,hpr]; ring
    exact (mul_eq_zero.mp he).resolve_left hx
  · have he : p.2 * wedge q r = 0 := by
      calc
        _ = q.2*wedge p r-r.2*wedge p q := by unfold wedge; ring
        _ = 0 := by rw [hpq,hpr]; ring
    exact (mul_eq_zero.mp he).resolve_left hy

theorem act_wedge (M : Frame) (p q : ℂ × ℂ) :
    wedge (act M p) (act M q) = det M * wedge p q := by
  simp only [act, wedge, det, Prod.fst, Prod.snd]
  ring

theorem quadratic_wedge (c : ℂ) (p q : ℂ × ℂ) :
    wedge (quadratic c p) (quadratic c q) =
      wedge p q * (p.1*q.2+p.2*q.1) := by
  simp only [quadratic, wedge, Prod.fst, Prod.snd]
  ring

/-- The two distinct points x and -x belong to a common quadratic fiber.
The frame must preserve that relation, even when its image contains a pole. -/
theorem source_even (c d : ℂ) (M N : Frame)
    (hM : det M ≠ 0) (hN : det N ≠ 0) (h : Compatible c d M N)
    (x : ℂ) (hx : x ≠ 0) : M.b*M.v-x^2*M.a*M.u = 0 := by
  have h1 := h x 1
  have h2 := h (-x) 1
  change wedge (act N (quadratic c (x,1))) (quadratic d (act M (x,1))) = 0 at h1
  change wedge (act N (quadratic c (-x,1))) (quadratic d (act M (-x,1))) = 0 at h2
  have he : quadratic c (-x,1) = quadratic c (x,1) := by simp [quadratic]
  rw [he] at h2
  have hp : Live (act N (quadratic c (x,1))) :=
    act_live N hN _ (quadratic_live c _ (Or.inr one_ne_zero))
  have hh := wedge_from_common _ _ _ hp h1 h2
  rw [quadratic_wedge, act_wedge] at hh
  have hw : wedge (x,(1:ℂ)) (-x,1) = 2*x := by
    simp only [wedge, Prod.fst, Prod.snd]
    ring
  have hn : det M * wedge (x,(1:ℂ)) (-x,1) ≠ 0 := by
    rw [hw]
    exact mul_ne_zero hM (mul_ne_zero (by norm_num) hx)
  have hs := (mul_eq_zero.mp hh).resolve_left hn
  simp only [act, Prod.fst, Prod.snd] at hs
  linear_combination (1/2:ℂ)*hs

/-- Every input frame of an exact edge either preserves or swaps 0 and infinity. -/
theorem source_axes (c d : ℂ) (M N : Frame)
    (hM : det M ≠ 0) (hN : det N ≠ 0) (h : Compatible c d M N) :
    Diagonal M ∨ Anti M := by
  have h1 := source_even c d M N hM hN h 1 one_ne_zero
  have h2 := source_even c d M N hM hN h 2 (by norm_num)
  have hau : M.a*M.u = 0 := by
    linear_combination (1/3:ℂ)*h1-(1/3:ℂ)*h2
  have hbv : M.b*M.v = 0 := by
    linear_combination h1+hau
  rcases mul_eq_zero.mp hau with ha | hu
  · have hb : M.b ≠ 0 := by
      intro hb
      apply hM
      simp [det, ha, hb]
    exact Or.inr ⟨ha,(mul_eq_zero.mp hbv).resolve_left hb⟩
  · have hv : M.v ≠ 0 := by
      intro hv
      apply hM
      simp [det, hu, hv]
    exact Or.inl ⟨(mul_eq_zero.mp hbv).resolve_right hv, hu⟩

theorem diagonal_nonzero (M : Frame) (hM : det M ≠ 0) (hm : Diagonal M) :
    M.a ≠ 0 ∧ M.v ≠ 0 := by
  have h : M.a*M.v ≠ 0 := by simpa [det, hm.1, hm.2] using hM
  constructor
  · intro ha
    exact h (by simp [ha])
  · intro hv
    exact h (by simp [hv])

theorem anti_nonzero (M : Frame) (hM : det M ≠ 0) (hm : Anti M) :
    M.b ≠ 0 ∧ M.u ≠ 0 := by
  have h : M.b*M.u ≠ 0 := by simpa [det, hm.1, hm.2, neg_mul] using hM
  constructor
  · intro hb
    exact h (by simp [hb])
  · intro hu
    exact h (by simp [hu])

/-- Two adjacent axis-preserving frames cannot change orientation.
If both swap the axes, both parameters are zero. -/
theorem adjacent_axes (c d : ℂ) (M N : Frame)
    (hM : det M ≠ 0) (hN : det N ≠ 0) (h : Compatible c d M N)
    (hm : Diagonal M ∨ Anti M) (hn : Diagonal N ∨ Anti N) :
    (Diagonal M ∧ Diagonal N) ∨ (c = 0 ∧ d = 0) := by
  rcases hm with hm | hm <;> rcases hn with hn | hn
  · exact Or.inl ⟨hm, hn⟩
  · have ha := (diagonal_nonzero M hM hm).1
    have hu := (anti_nonzero N hN hn).2
    have e : N.u*M.a^2 = 0 := by
      calc
        _ = -residual c d M N 1 0 := by
          simp [residual, act, quadratic, wedge, hm.1, hm.2, hn.1, hn.2] <;> ring
        _ = 0 := by rw [h 1 0, neg_zero]
    exact False.elim (mul_ne_zero hu (pow_ne_zero 2 ha) e)
  · have hu := (anti_nonzero M hM hm).2
    have ha := (diagonal_nonzero N hN hn).1
    have e : N.a*M.u^2 = 0 := by
      calc
        _ = residual c d M N 1 0 := by
          simp [residual, act, quadratic, wedge, hm.1, hm.2, hn.1, hn.2] <;> ring
        _ = 0 := h 1 0
    exact False.elim (mul_ne_zero ha (pow_ne_zero 2 hu) e)
  · have hb := (anti_nonzero M hM hm).1
    have hu := (anti_nonzero M hM hm).2
    have hv := (anti_nonzero N hN hn).2
    have e0 : (N.u*M.b^2)*c = 0 := by
      calc
        _ = -residual c d M N 0 1 := by
          simp [residual, act, quadratic, wedge, hm.1, hm.2, hn.1, hn.2] <;> ring
        _ = 0 := by rw [h 0 1, neg_zero]
    have ei : (N.u*M.u^2)*d = 0 := by
      calc
        _ = -residual c d M N 1 0 := by
          simp [residual, act, quadratic, wedge, hm.1, hm.2, hn.1, hn.2] <;> ring
        _ = 0 := by rw [h 1 0, neg_zero]
    exact Or.inr ⟨(mul_eq_zero.mp e0).resolve_left (mul_ne_zero hv (pow_ne_zero 2 hb)),
      (mul_eq_zero.mp ei).resolve_left (mul_ne_zero hv (pow_ne_zero 2 hu))⟩

/-- Once the two frames preserve the axes, the genuine quadratic degree
squares the clock scale and transports the constant term. -/
theorem diagonal_scale (c d : ℂ) (M N : Frame)
    (hM : det M ≠ 0) (hN : det N ≠ 0) (h : Compatible c d M N)
    (hm : Diagonal M) (hn : Diagonal N) :
    (N.a/N.v)*c = d ∧ N.a/N.v = (M.a/M.v)^2 := by
  have hvM := (diagonal_nonzero M hM hm).2
  have hvN := (diagonal_nonzero N hN hn).2
  have e0 : (N.a*c-N.v*d)*M.v^2 = 0 := by
    calc
      _ = residual c d M N 0 1 := by
        simp [residual, act, quadratic, wedge, hm.1, hm.2, hn.1, hn.2] <;> ring
      _ = 0 := h 0 1
  have hc : N.a*c = N.v*d :=
    sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right (pow_ne_zero 2 hvM))
  have e1 : N.a*(1+c)*M.v^2-N.v*(M.a^2+d*M.v^2) = 0 := by
    calc
      _ = residual c d M N 1 1 := by
        simp [residual, act, quadratic, wedge, hm.1, hm.2, hn.1, hn.2] <;> ring
      _ = 0 := h 1 1
  have he : N.a*M.v^2 = N.v*M.a^2 := by
    linear_combination e1-M.v^2*hc
  constructor
  · field_simp [hvN] <;> linear_combination hc
  · field_simp [hvN,hvM] <;> linear_combination he

/-- Main rigidity theorem: independent projective charts at all four clocks. -/
theorem three_edges_rigid (c d : ℂ) (A B C D : Frame)
    (hA : det A ≠ 0) (hB : det B ≠ 0) (hC : det C ≠ 0) (hD : det D ≠ 0)
    (hAB : Compatible c d A B) (hBC : Compatible c d B C)
    (hCD : Compatible c d C D) : c = d := by
  have ha := source_axes c d A B hA hB hAB
  have hb := source_axes c d B C hB hC hBC
  have hc := source_axes c d C D hC hD hCD
  rcases adjacent_axes c d A B hA hB hAB ha hb with hab | hz
  · rcases adjacent_axes c d B C hB hC hBC hb hc with hbc | hz
    · have h1 := (diagonal_scale c d A B hA hB hAB hab.1 hab.2).1
      have h2 := diagonal_scale c d B C hB hC hBC hbc.1 hbc.2
      by_cases hz : c = 0
      · rw [hz,mul_zero] at h1
        exact hz.trans h1
      · have hs : B.a/B.v ≠ 0 :=
          div_ne_zero (diagonal_nonzero B hB hbc.1).1
            (diagonal_nonzero B hB hbc.1).2
        have hp : (B.a/B.v)*((B.a/B.v)-1)*c = 0 := by
          linear_combination h2.1-h1-c*h2.2
        have hz' := (mul_eq_zero.mp hp).resolve_right hz
        have hone := sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left hs)
        simpa [hone] using h1
    · exact hz.1.trans hz.2.symm
  · exact hz.1.trans hz.2.symm

/-- The actual cross-multiplied equation on finite input points has degree at most four. -/
def residualPoly (c d : ℂ) (M N : Frame) : Polynomial ℂ :=
  (Polynomial.C N.a*(X^2+Polynomial.C c)+Polynomial.C N.b)*
    (Polynomial.C M.u*X+Polynomial.C M.v)^2 -
  (Polynomial.C N.u*(X^2+Polynomial.C c)+Polynomial.C N.v)*
    ((Polynomial.C M.a*X+Polynomial.C M.b)^2+
      Polynomial.C d*(Polynomial.C M.u*X+Polynomial.C M.v)^2)

theorem residualPoly_degree (c d : ℂ) (M N : Frame) :
    (residualPoly c d M N).natDegree ≤ 4 := by
  unfold residualPoly
  compute_degree

theorem residualPoly_eval (c d : ℂ) (M N : Frame) (z : ℂ) :
    (residualPoly c d M N).eval z = residual c d M N z 1 := by
  simp [residualPoly, residual, act, quadratic, wedge]

/-- Homogeneous interpolation identity (the five nodes are 0, 1, -1, 2, -2).
Unlike finite-only rational division, this also certifies the input at infinity. -/
theorem interpolation_identity (c d : ℂ) (M N : Frame) (x y : ℂ) :
    24 * residual c d M N x y =
    6*(x-y)*(x+y)*(x-2*y)*(x+2*y)*residual c d M N 0 1 -
    4*x*(x+y)*(x-2*y)*(x+2*y)*residual c d M N 1 1 -
    4*x*(x-y)*(x-2*y)*(x+2*y)*residual c d M N (-1) 1 +
    x*(x-y)*(x+y)*(x+2*y)*residual c d M N 2 1 +
    x*(x-y)*(x+y)*(x-2*y)*residual c d M N (-2) 1 := by
  simp only [residual, act, quadratic, wedge, Prod.fst, Prod.snd]
  ring

/-- Any five distinct finite probes on an edge suffice; their locations can vary
from one edge to the next. No chart pole must be omitted. -/
theorem five_probes (c d : ℂ) (M N : Frame) (z : Fin 5 → ℂ)
    (hz : Function.Injective z) (h : ∀ i, residual c d M N (z i) 1 = 0) :
    Compatible c d M N := by
  have hp : residualPoly c d M N = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz
      (fun i => (residualPoly_eval c d M N (z i)).trans (h i))
      (by simpa using (lt_of_le_of_lt (residualPoly_degree c d M N) (by decide : 4 < 5)))
  have hall (t : ℂ) : residual c d M N t 1 = 0 := by
    rw [← residualPoly_eval, hp]
    simp
  intro x y
  have he := interpolation_identity c d M N x y
  rw [hall 0, hall 1, hall (-1), hall 2, hall (-2)] at he
  have hzero : (24:ℂ) * residual c d M N x y = 0 := by simpa using he
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

theorem three_probe_edges_rigid (c d : ℂ) (A B C D : Frame)
    (hA : det A ≠ 0) (hB : det B ≠ 0) (hC : det C ≠ 0) (hD : det D ≠ 0)
    (z₀ z₁ z₂ : Fin 5 → ℂ)
    (i₀ : Function.Injective z₀) (i₁ : Function.Injective z₁) (i₂ : Function.Injective z₂)
    (h₀ : ∀ i, residual c d A B (z₀ i) 1 = 0)
    (h₁ : ∀ i, residual c d B C (z₁ i) 1 = 0)
    (h₂ : ∀ i, residual c d C D (z₂ i) 1 = 0) : c = d :=
  three_edges_rigid c d A B C D hA hB hC hD
    (five_probes c d A B z₀ i₀ h₀) (five_probes c d B C z₁ i₁ h₁)
    (five_probes c d C D z₂ i₂ h₂)

def affine (a b : ℂ) : Frame := ⟨a,b,0,1⟩

theorem affine_det (a b : ℂ) : det (affine a b) = a := by simp [det, affine]

theorem affine_step (c d s t k : ℂ) (ht : t = s^2) (hk : t*c+k = d) :
    Compatible c d (affine s 0) (affine t k) := by
  intro x y
  simp only [residual, act, quadratic, wedge, affine, Prod.fst, Prod.snd]
  linear_combination x^2*y^2*ht+y^4*hk

/-- Sharp threshold: any two nonzero parameters admit two consecutive exact
edges, with affine frames and no singularities. The third is indispensable. -/
theorem two_edges_alias (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ A B C : Frame, det A ≠ 0 ∧ det B ≠ 0 ∧ det C ≠ 0 ∧
      Compatible c d A B ∧ Compatible c d B C := by
  let s : ℂ := d/c
  have hs : s ≠ 0 := div_ne_zero hd hc
  have hsc : s*c = d := div_mul_cancel₀ d hc
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq s (by norm_num : 0 < (2:ℕ))
  have hrn : r ≠ 0 := by
    intro hz
    apply hs
    simpa [hz] using hr.symm
  refine ⟨affine r 0, affine s 0, affine (s^2) (d-s^2*c), ?_, ?_, ?_, ?_, ?_⟩
  · rwa [affine_det]
  · rwa [affine_det]
  · rw [affine_det]
    exact pow_ne_zero 2 hs
  · exact affine_step c d r s 0 hr.symm (by simpa using hsc)
  · exact affine_step c d s (s^2) (d-s^2*c) rfl (by ring)

end
end ProjectiveClockHolonomy
