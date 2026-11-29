import ParentWaveThinReference
import ParentWaveIdealHomotopy
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The left class in a genuine native boundary collar

A path in the slit surface whose real coordinate stays below the right
end of the ending atom avoids the entire right ray from the left tip.
Its continuous square-root lift lies in a convex right half-plane.
The resulting explicit relative homotopy identifies the canonical left
class, rather than assuming a collar-classification result.
-/

namespace ParentWaveCutRay

open Set Complex Metric Function Filter MarkedSlitTransport
open ParentWaveThinReference ParentWaveIdealHomotopy
open scoped Topology

noncomputable section

private theorem parameter_cases (t : Parameter) :
    t = initial ∨ t = terminal ∨ t ∈ parameterInterior := by
  by_cases h0 : (t:ℝ) = 0
  · exact Or.inl (Subtype.ext h0)
  by_cases h1 : (t:ℝ) = 1
  · exact Or.inr (Or.inl (Subtype.ext h1))
  exact Or.inr (Or.inr ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),
    lt_of_le_of_ne t.2.2 h1⟩)

theorem leftReference_avoids_right_ray {a : ℝ} {γ : Curve}
    (hγ : LeftReference a γ) :
    ∀ t ∈ parameterInterior, (γ t).im ≠ 0 ∨ (γ t).re < a := by
  intro t ht
  rcases lt_trichotomy (t:ℝ) (1/2:ℝ) with h | h | h
  · exact Or.inl (hγ.below t ht.1 h).ne
  · have he : t = middle := Subtype.ext h
    exact Or.inr (he ▸ hγ.crossing_re)
  · exact Or.inl (hγ.above t h ht.2).ne'

/-- The square root is constructed on the actual parameter interval;
its sign is selected by connectedness of the slit-plane path. -/
theorem exists_right_square_root (a : ℝ) (γ : Curve)
    (hfirst : (γ initial).im = 0 ∧ a < (γ initial).re)
    (hlast : (γ terminal).im = 0 ∧ a < (γ terminal).re)
    (hcut : ∀ t ∈ parameterInterior, (γ t).im ≠ 0 ∨ (γ t).re < a) :
    ∃ r : Curve, (∀ t, r t ^ 2 = (a:ℂ)-γ t) ∧
      ∀ t ∈ parameterInterior, 0 < (r t).re := by
  let g : Parameter → ℂ := fun t => (a:ℂ)-γ t
  have hg : Continuous g := continuous_const.sub γ.continuous
  have hne : ∀ t,g t ≠ 0 := by
    intro t ht
    have he : γ t = (a:ℂ) := (sub_eq_zero.mp ht).symm
    rcases parameter_cases t with rfl | rfl | hti
    · have hre := congrArg Complex.re he
      simp only [Complex.ofReal_re] at hre
      linarith [hfirst.2]
    · have hre := congrArg Complex.re he
      simp only [Complex.ofReal_re] at hre
      linarith [hlast.2]
    · rcases hcut t hti with him | hre
      · exact him (by simp [he])
      · simp [he] at hre
  letI : ContractibleSpace Parameter :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  letI : LocallyPathConnectedSpace Parameter :=
    (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  have hsc : IsSimplyConnected (univ : Set Parameter) :=
    (Homeomorph.Set.univ Parameter).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨r,hr,hsq⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ
    hg.continuousOn (by simpa only [mem_image,mem_univ,true_and,not_exists] using hne)
    (by decide : (2:ℕ) ≠ 0)
  have hrc : Continuous r := continuousOn_univ.mp hr
  have hre_ne : ∀ t ∈ parameterInterior,(r t).re ≠ 0 := by
    intro t ht he
    have hi := congrArg Complex.im (hsq t)
    have hh := congrArg Complex.re (hsq t)
    simp only [g,pow_two,Complex.mul_im,Complex.sub_im,Complex.ofReal_im,he,
      zero_mul,mul_zero,zero_add] at hi
    simp only [g,pow_two,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,he,
      zero_mul] at hh
    rcases hcut t ht with h | h
    · exact h (by linarith)
    · nlinarith [sq_nonneg (r t).im]
  have hconn : IsPreconnected parameterInterior := by
    change IsPreconnected (Ioo initial terminal)
    exact isPreconnected_Ioo
  have hprop : ∀ s ∈ parameterInterior,∀ t ∈ parameterInterior,
      0 < (r s).re → 0 < (r t).re := by
    intro s hs t ht hp
    by_contra hn
    have hneg : (r t).re < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hre_ne t ht)
    obtain ⟨u,hu,he⟩ := hconn.intermediate_value ht hs
      (Complex.continuous_re.comp hrc).continuousOn ⟨hneg.le,hp.le⟩
    exact hre_ne u hu he
  have hm : middle ∈ parameterInterior := by
    change (0:ℝ) < 1/2 ∧ (1/2:ℝ) < 1
    norm_num
  by_cases hp : 0 < (r middle).re
  · exact ⟨⟨r,hrc⟩,hsq,fun t ht => hprop middle hm t ht hp⟩
  · refine ⟨⟨fun t => -r t,hrc.neg⟩,?_,?_⟩
    · intro t
      simpa only [ContinuousMap.coe_mk,neg_sq] using hsq t
    · intro t ht
      have hn : ¬0 < (r t).re := fun h => hp (hprop t ht middle hm h)
      have hneg : (r t).re < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hre_ne t ht)
      simpa using neg_pos.mpr hneg

private theorem initial_mem_closure_interior :
    initial ∈ closure parameterInterior := by
  change initial ∈ closure (Ioo initial terminal : Set Parameter)
  rw [closure_Ioo (by
    intro h
    have he := congrArg (fun t : Parameter => (t:ℝ)) h
    norm_num [initial,terminal] at he : initial ≠ terminal)]
  constructor
  · exact le_rfl
  · norm_num [initial,terminal]

private theorem terminal_mem_closure_interior :
    terminal ∈ closure parameterInterior := by
  change terminal ∈ closure (Ioo initial terminal : Set Parameter)
  rw [closure_Ioo (by
    intro h
    have he := congrArg (fun t : Parameter => (t:ℝ)) h
    norm_num [initial,terminal] at he : initial ≠ terminal)]
  constructor
  · norm_num [initial,terminal]
  · exact le_rfl

/-- The actual physical bank signs fix the two endpoint branches of
every continuous right-half-plane square-root lift. -/
theorem square_root_endpoint_signs {a : ℝ} {γ r : Curve}
    (hfirst : (γ initial).im = 0 ∧ a < (γ initial).re)
    (hlast : (γ terminal).im = 0 ∧ a < (γ terminal).re)
    (hlower : LowerBank γ) (hupper : UpperBank γ)
    (hsq : ∀ t,r t ^ 2 = (a:ℂ)-γ t)
    (hright : ∀ t ∈ parameterInterior,0 < (r t).re) :
    0 < (r initial).im ∧ (r terminal).im < 0 := by
  have him (t : Parameter) : 2*(r t).re*(r t).im = -(γ t).im := by
    have h := congrArg Complex.im (hsq t)
    simp only [pow_two,Complex.mul_im,Complex.sub_im,Complex.ofReal_im,zero_sub] at h
    nlinarith
  have hre (t : Parameter) :
      (r t).re^2-(r t).im^2 = a-(γ t).re := by
    have h := congrArg Complex.re (hsq t)
    simpa [pow_two,Complex.mul_re] using h
  constructor
  · letI : NeBot (𝓝[parameterInterior] initial) :=
      mem_closure_iff_nhdsWithin_neBot.mp initial_mem_closure_interior
    obtain ⟨ε,hε,hbank⟩ := hlower
    have he : ∀ᶠ t : Parameter in 𝓝[parameterInterior] initial,(t:ℝ) < ε :=
      (continuous_subtype_val.continuousAt.eventually (gt_mem_nhds hε)).filter_mono
        nhdsWithin_le_nhds
    have hn : 0 ≤ (r initial).im := by
      have htend : Tendsto (fun t : Parameter => (r t).im)
          (𝓝[parameterInterior] initial) (𝓝 (r initial).im) :=
        ((Complex.continuous_im.comp r.continuous).tendsto initial).mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto htend
      filter_upwards [self_mem_nhdsWithin,he] with t ht hte
      change 0 ≤ (r t).im
      have hp := hright t ht
      have hg := hbank t ht.1 hte
      nlinarith [him t]
    have hne : (r initial).im ≠ 0 := by
      intro h
      have hr := hre initial
      rw [h] at hr
      nlinarith [sq_nonneg (r initial).re,hfirst.2]
    exact lt_of_le_of_ne hn (Ne.symm hne)
  · letI : NeBot (𝓝[parameterInterior] terminal) :=
      mem_closure_iff_nhdsWithin_neBot.mp terminal_mem_closure_interior
    obtain ⟨ε,hε,hbank⟩ := hupper
    have he : ∀ᶠ t : Parameter in 𝓝[parameterInterior] terminal,1-ε < (t:ℝ) :=
      (continuous_subtype_val.continuousAt.eventually (lt_mem_nhds (by
        change 1-ε < 1
        linarith))).filter_mono nhdsWithin_le_nhds
    have hn : (r terminal).im ≤ 0 := by
      have htend : Tendsto (fun t : Parameter => (r t).im)
          (𝓝[parameterInterior] terminal) (𝓝 (r terminal).im) :=
        ((Complex.continuous_im.comp r.continuous).tendsto terminal).mono_left nhdsWithin_le_nhds
      apply le_of_tendsto htend
      filter_upwards [self_mem_nhdsWithin,he] with t ht hte
      change (r t).im ≤ 0
      have hp := hright t ht
      have hg := hbank t hte ht.2
      nlinarith [him t]
    have hne : (r terminal).im ≠ 0 := by
      intro h
      have hr := hre terminal
      rw [h] at hr
      nlinarith [sq_nonneg (r terminal).re,hlast.2]
    exact lt_of_le_of_ne hn hne

/-- Avoiding the full right ray, with the actual two bank accesses,
forces the original relative left class. The proof constructs the
homotopy through a convex square-root coordinate. -/
theorem leftClass_of_avoids_right_ray (M : Marking) (γ : Curve)
    (hfirst : M.ends (γ initial)) (hlast : M.ends (γ terminal))
    (hlower : LowerBank γ) (hupper : UpperBank γ)
    (hcut : ∀ t ∈ parameterInterior,
      (γ t).im ≠ 0 ∨ (γ t).re < M.left) : LeftClass M γ := by
  have hf : (γ initial).im = 0 ∧ M.left < (γ initial).re :=
    ⟨hfirst.1,M.left_lt_first.trans hfirst.2.1⟩
  have hl : (γ terminal).im = 0 ∧ M.left < (γ terminal).re :=
    ⟨hlast.1,M.left_lt_first.trans hlast.2.1⟩
  let η := reference M.left (γ initial).re (γ terminal).re 1
  have hη : ParentLeaf M univ η := reference_parentLeaf M hfirst.2 hlast.2 (by norm_num)
  have href : LeftReference M.left η := reference_leftReference hf.2 hl.2 (by norm_num)
  have he0 : η initial = γ initial := by
    rw [reference_initial]
    apply Complex.ext <;> simp [hfirst.1]
  have he1 : η terminal = γ terminal := by
    rw [reference_terminal]
    apply Complex.ext <;> simp [hlast.1]
  obtain ⟨r,hrsq,hright⟩ := exists_right_square_root M.left γ hf hl hcut
  obtain ⟨v,hvsq,hvright⟩ := exists_right_square_root M.left η
    (by simpa only [he0] using hf) (by simpa only [he1] using hl)
    (leftReference_avoids_right_ray href)
  have hrg := square_root_endpoint_signs hf hl hlower hupper hrsq hright
  have hvg := square_root_endpoint_signs (by simpa only [he0] using hf)
    (by simpa only [he1] using hl) hη.lower hη.upper hvsq hvright
  have hr0 : r initial = v initial := by
    have hs : r initial ^ 2 = v initial ^ 2 := by rw [hrsq,hvsq,he0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact h
    · have hi := congrArg Complex.im h
      simp only [Complex.neg_im] at hi
      linarith [hrg.1,hvg.1]
  have hr1 : r terminal = v terminal := by
    have hs : r terminal ^ 2 = v terminal ^ 2 := by rw [hrsq,hvsq,he1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact h
    · have hi := congrArg Complex.im h
      simp only [Complex.neg_im] at hi
      linarith [hrg.2,hvg.2]
  let u : Parameter × Parameter → ℂ :=
    fun p => (1-(p.1:ℝ):ℝ)*r p.2 + (p.1:ℝ)*v p.2
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hu0 (s : Parameter) : u (s,initial) = r initial := by
    dsimp [u]
    rw [← hr0]
    push_cast
    ring
  have hu1 (s : Parameter) : u (s,terminal) = r terminal := by
    dsimp [u]
    rw [← hr1]
    push_cast
    ring
  have hure (s t : Parameter) : (u (s,t)).re =
      (1-(s:ℝ))*(r t).re+(s:ℝ)*(v t).re := by
    simp [u,Complex.mul_re]
  have hupos (s t : Parameter) (ht : t ∈ parameterInterior) : 0 < (u (s,t)).re := by
    have h := affine_lt (neg_neg_of_pos (hright t ht))
      (neg_neg_of_pos (hvright t ht)) s.2.1 s.2.2
    nlinarith [hure s t]
  let F : C(Parameter × Parameter,ℂ) :=
    ⟨fun p => (M.left:ℂ)-(u p)^2,continuous_const.sub (hu.pow 2)⟩
  refine ⟨η,href,F,?_,?_,?_,?_,?_⟩
  · intro t
    simp [F,u,initial,hrsq]
  · intro t
    simp [F,u,terminal,hvsq]
  · intro s
    change (M.left:ℂ)-(u (s,initial))^2 = γ initial
    rw [hu0,hrsq]
    ring
  · intro s
    change (M.left:ℂ)-(u (s,terminal))^2 = γ terminal
    rw [hu1,hrsq]
    ring
  · intro s t ht hslit
    have hp := hupos s t ht
    have hi := hslit.1
    have hh := hslit.2.1
    change ((M.left:ℂ)-(u (s,t))^2).im = 0 at hi
    change M.left ≤ ((M.left:ℂ)-(u (s,t))^2).re at hh
    simp only [pow_two,Complex.sub_im,Complex.mul_im,Complex.ofReal_im] at hi
    simp only [pow_two,Complex.sub_re,Complex.mul_re,Complex.ofReal_re] at hh
    have hm : 2*(u (s,t)).re*(u (s,t)).im = 0 := by linarith
    have hz : (u (s,t)).im = 0 :=
      (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) hp.ne')
    rw [hz] at hh
    nlinarith [sq_pos_of_pos hp]

end
end ParentWaveCutRay

