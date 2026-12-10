import TelescopeCyclicExhaustion

/-!
# Actual cyclic carriers and arbitrarily localized stage collars

All compact carriers are obtained from the physical trapped root
by taking actual suffix components. The radii at a fixed deep return
level give compatible Jordan collars within prescribed neighborhoods.
No claim about which source virtual block supplies the whole marked
itinerary is made here.
-/

namespace LoopsCyclicCarrierGeometry

open Set Function Metric Topology
open QuadraticEscape LoopsSaturatedTelescope LoopsTelescopeCollar
open LoopsCyclicMargins LoopsCyclicJordan LoopsCyclicExhaustion

noncomputable section

def phaseCarrier (c : ℂ) (n : ℕ) (R : ℝ) (j : ℕ) : Set ℂ :=
  suffixCore c n (returnCarrier c n R) j

/-- Every actual prefix image of the compact root is the entire
selected suffix component, not just a subset of its inverse image. -/
theorem phaseCarrier_eq_image (c : ℂ) {n : ℕ} {r R : ℝ}
    (h : TrappedClosingReturn c n r R) {j : ℕ} (hj : j ≤ n) :
    phaseCarrier c n R j = orbit c j '' returnCarrier c n R := by
  let K := returnCarrier c n R
  have hrR := h.1.2.2.1.le
  obtain ⟨hK,hpre,hmem⟩ := returnCarrier_compact_preconnected c h hrR le_rfl
  obtain ⟨h0,hv,him,hsat⟩ := returnCarrier_saturated c h hrR le_rfl
  have hsub : K ⊆ ball (0:ℂ) R := returnCarrier_inside c h hrR le_rfl 0
  have hsubR : suffixCore c n K j ⊆ suffixCore c n (ball 0 R) j :=
    suffix_mono c n j hsub
  have he : orbit c (n-j) '' (orbit c j '' K) = K := by
    rw [Set.image_image]
    have hcomp : (fun z => orbit c (n-j) (orbit c j z)) = orbit c n := by
      funext z
      rw [← quadratic_orbit_add c j (n-j) z, Nat.add_sub_of_le hj]
    rw [hcomp,him]
  have hinc : orbit c j '' K ⊆ suffixCore c n K j := by
    apply (hpre.image _ (quadratic_orbit_continuous c j).continuousOn).subset_connectedComponentIn
    · exact ⟨0,h0,rfl⟩
    · intro z hz
      change orbit c (n-j) z ∈ K
      rw [← he]
      exact ⟨z,hz,rfl⟩
  by_cases hj0 : j = 0
  · subst j
    change suffixCore c n K 0 = orbit c 0 '' K
    rw [suffix_zero,← hsat]
    exact (image_id K).symm
  · refine Subset.antisymm ?_ hinc
    intro z hz
    have hfz : orbit c (n-j) z ∈ K :=
      connectedComponentIn_subset (orbit c (n-j) ⁻¹' K) (orbit c j 0) hz
    rw [← he] at hfz
    obtain ⟨w,hw,heq⟩ := hfz
    have hinj := suffix_injective_of_signed c (Nat.pos_of_ne_zero hj0) hj
      isOpen_ball (hsub hv) h.1.2.2.2.2.2
    have he' := hinj (hsubR hz) (hsubR (hinc hw)) heq.symm
    exact he'.symm ▸ hw

theorem phaseCarrier_cycle (c : ℂ) {n : ℕ} {r R : ℝ}
    (h : TrappedClosingReturn c n r R) :
    phaseCarrier c n R n = phaseCarrier c n R 0 ∧
    (∀ j ≤ n, IsCompact (phaseCarrier c n R j) ∧
      IsPreconnected (phaseCarrier c n R j) ∧ orbit c j 0 ∈ phaseCarrier c n R j) ∧
    ∀ j < n,
      phaseCarrier c n R j =
        connectedComponentIn (orbit c 1 ⁻¹' phaseCarrier c n R (j+1)) (orbit c j 0) ∧
      orbit c 1 '' phaseCarrier c n R j = phaseCarrier c n R (j+1) := by
  have hrR := h.1.2.2.1.le
  obtain ⟨hK,hpre,hmem⟩ := returnCarrier_compact_preconnected c h hrR le_rfl
  obtain ⟨h0,hv,him,hsat⟩ := returnCarrier_saturated c h hrR le_rfl
  refine ⟨?_,?_,?_⟩
  · rw [phaseCarrier_eq_image c h le_rfl,him,
      phaseCarrier_eq_image c h (Nat.zero_le n)]
    exact (image_id _).symm
  · intro j hj
    exact ⟨suffix_compact c hj hK hv,isPreconnected_connectedComponentIn,
      suffix_anchor_mem c hj hv⟩
  · intro j hj
    refine ⟨suffix_step c hj hv,?_⟩
    rw [phaseCarrier_eq_image c h hj.le,phaseCarrier_eq_image c h (by omega),
      Set.image_image]
    have he : (fun z => orbit c 1 (orbit c j z)) = orbit c (j+1) := by
      funext z
      exact (quadratic_orbit_add c j 1 z).symm
    rw [he]

/-- A strict radial difference at the outer level remains a compact
margin at every deeper selected pullback. -/
theorem returnDisk_radial_closure (c : ℂ) {n : ℕ} {r R ρ σ : ℝ}
    (h : TrappedClosingReturn c n r R) (hrρ : r ≤ ρ) (hρσ : ρ < σ)
    (hσR : σ ≤ R) :
    ∀ k, closure (returnDisk c n ρ k) ⊆ returnDisk c n σ k := by
  have hρR := hρσ.le.trans hσR
  intro k
  induction k with
  | zero =>
    change closure (ball (0:ℂ) ρ) ⊆ ball 0 σ
    rw [closure_ball 0 (ne_of_gt (h.1.2.1.trans_le hrρ))]
    exact closedBall_subset_ball hρσ
  | succ k ih =>
    let C := returnDisk c n ρ (k+1)
    let D := returnDisk c n ρ k
    have hpre : IsPreconnected C := (returnDisk_data c h hrρ hρR (k+1)).2.1
    have h0 : (0:ℂ) ∈ C := by
      simpa [orbit] using (returnDisk_data c h hrρ hρR (k+1)).2.2.2 0
    have hcl : closure C ⊆ orbit c n ⁻¹' closure D :=
      (isClosed_closure.preimage (quadratic_orbit_continuous c n)).closure_subset_iff.mpr
        (fun _ hz => subset_closure (connectedComponentIn_subset (orbit c n ⁻¹' D) 0 hz))
    change closure C ⊆ connectedComponentIn (orbit c n ⁻¹' returnDisk c n σ k) 0
    exact hpre.closure.subset_connectedComponentIn (subset_closure h0)
      (hcl.trans (preimage_mono ih))

/-- Jordan pullback recognition on the actual signed critical spine.
Only the ledger's single-step Jordan dichotomy is an analytic input. -/
theorem suffix_jordan_of_target (J : QuadraticJordanBaseChange)
    (c : ℂ) {n : ℕ} {r R : ℝ} (h : TrappedClosingReturn c n r R)
    {V : Set ℂ} (hV : JordanDisk V) (hcl : closure V ⊆ ball 0 R)
    (hv : orbit c n 0 ∈ V) (k : ℕ) (hk : k ≤ n) :
    JordanDisk (suffixCore c n V (n-k)) := by
  have hvR : orbit c n 0 ∈ ball 0 R := hcl (subset_closure hv)
  induction k with
  | zero =>
    rw [Nat.sub_zero,suffix_terminal c n hV.2.1 hv]
    exact hV
  | succ k ih =>
    let j := n-(k+1)
    have hj : j < n := by dsimp [j]; omega
    have hind : j+1=n-k := by dsimp [j]; omega
    have hjord : JordanDisk (suffixCore c n V (j+1)) := by
      rw [hind]
      exact ih (by omega)
    have havoid : c ∈ suffixCore c n V (j+1) ∨
        c ∉ closure (suffixCore c n V (j+1)) := by
      by_cases hz : j=0
      · left
        have ha := suffix_anchor_mem c (show j+1 ≤ n by omega) hv
        simpa [hz,orbit] using ha
      · right
        have hbig := suffix_later_target_avoids_critical c (Nat.pos_of_ne_zero hz)
          hj isOpen_ball hvR h.1.2.2.2.2.2
        have hs := suffix_closure_subset c (show j+1 ≤ n by omega)
          isClosed_closure subset_closure hv
        exact fun hc => hbig (suffix_mono c n (j+1) hcl (hs hc))
    have ha : orbit c 1 (orbit c j 0) ∈ suffixCore c n V (j+1) := by
      rw [← quadratic_orbit_add c j 1 0]
      exact suffix_anchor_mem c (by omega) hv
    change JordanDisk (suffixCore c n V j)
    rw [suffix_step c hj hv]
    exact J c _ _ hjord havoid ha

theorem returnDisk_jordan (J : QuadraticJordanBaseChange)
    (c : ℂ) {n : ℕ} {r R ρ : ℝ} (h : TrappedClosingReturn c n r R)
    (hrρ : r ≤ ρ) (hρR : ρ < R) :
    ∀ k, JordanDisk (returnDisk c n ρ k) := by
  intro k
  induction k with
  | zero => exact round_jordan_disk (h.1.2.1.trans_le hrρ)
  | succ k ih =>
    have hcl := (returnDisk_radial_closure c h hrρ hρR le_rfl k).trans
      (returnDisk_data c h (hrρ.trans hρR.le) le_rfl k).2.2.1
    have hv : orbit c n 0 ∈ returnDisk c n ρ k := by
      simpa using (returnDisk_data c h hrρ hρR.le k).2.2.2 1
    have H := suffix_jordan_of_target J c h ih hcl hv n le_rfl
    rw [Nat.sub_self,suffix_zero] at H
    exact H

def deepB (c : ℂ) (n : ℕ) (r δ : ℝ) (k j : ℕ) : Set ℂ :=
  if j=0 then returnDisk c n r k
  else suffixCore c n (returnDisk c n (cyclicRadius n r δ j) k) j

def deepA (c : ℂ) (n : ℕ) (r δ : ℝ) (k j : ℕ) : Set ℂ :=
  suffixCore c n (returnDisk c n (cyclicRadius n r δ (j+1)) k) j

/-- Arbitrarily deep cyclic core geometry. The first junction closes
by the interlacing return disks, while every later junction closes
by radial compact containment. Each physical stage contains its
entire compact carrier and its actual marked critical orbit point. -/
theorem deep_cyclic_geometry (J : QuadraticJordanBaseChange)
    (c : ℂ) {n : ℕ} {r R δ : ℝ} (h : TrappedClosingReturn c n r R)
    (hδ : 0 < δ) (hbudget : r+δ*(n:ℝ) < R) (k : ℕ) :
    deepB c n r δ k n = deepB c n r δ k 0 ∧
    (∀ j ≤ n, JordanDisk (deepB c n r δ k j)) ∧
    ∀ j < n,
      JordanDisk (deepA c n r δ k j) ∧
      phaseCarrier c n R j ⊆ deepA c n r δ k j ∧
      closure (deepA c n r δ k j) ⊆ deepB c n r δ k j ∧
      deepA c n r δ k j =
        connectedComponentIn (orbit c 1 ⁻¹' deepB c n r δ k (j+1)) (orbit c j 0) ∧
      orbit c 1 '' deepA c n r δ k j = deepB c n r δ k (j+1) := by
  have hn := h.1.1
  have hrR := h.1.2.2.1
  have hlow (j : ℕ) := cyclic_radius_lower n j (r := r) hδ.le
  have hup (j : ℕ) : cyclicRadius n r δ j < R :=
    (cyclic_radius_upper n j hδ.le).trans_lt hbudget
  have hv (j : ℕ) : orbit c n 0 ∈ returnDisk c n (cyclicRadius n r δ j) k := by
    simpa using (returnDisk_data c h (hlow j) (hup j).le k).2.2.2 1
  have hjord (i j : ℕ) (hi : i ≤ n) :
      JordanDisk (suffixCore c n (returnDisk c n (cyclicRadius n r δ j) k) i) := by
    have hcl := (returnDisk_radial_closure c h (hlow j) (hup j) le_rfl k).trans
      (returnDisk_data c h hrR.le le_rfl k).2.2.1
    have hh := suffix_jordan_of_target J c h
      (returnDisk_jordan J c h (hlow j) (hup j) k) hcl (hv j) (n-i) (Nat.sub_le _ _)
    rwa [show n-(n-i)=i by omega] at hh
  have hB (j : ℕ) (hj : j ≤ n) : JordanDisk (deepB c n r δ k j) := by
    by_cases hz : j=0
    · simp only [deepB,if_pos hz]
      exact returnDisk_jordan J c h le_rfl hrR k
    · simp only [deepB,if_neg hz]
      exact hjord j j hj
  refine ⟨?_,hB,?_⟩
  · simp only [deepB,if_neg hn.ne',if_pos rfl,cyclicRadius,Nat.sub_self,
      Nat.cast_zero,mul_zero,add_zero]
    exact suffix_terminal c n (returnDisk_data c h le_rfl hrR.le k).2.1
      (by simpa using (returnDisk_data c h le_rfl hrR.le k).2.2.2 1)
  · intro j hj
    have hK : returnCarrier c n R ⊆ returnDisk c n (cyclicRadius n r δ (j+1)) k := by
      rw [← returnCarrier_independent_radius c h (hlow (j+1)) (hup (j+1)).le]
      exact returnCarrier_inside c h (hlow (j+1)) (hup (j+1)).le k
    refine ⟨hjord j (j+1) hj.le, suffix_mono c n j hK,?_,?_,?_⟩
    · by_cases hz : j=0
      · subst j
        simp only [deepA,deepB,if_pos rfl,suffix_zero]
        change closure (returnDisk c n (cyclicRadius n r δ 1) (k+1)) ⊆ returnDisk c n r k
        exact (closure_mono (returnDisk_mono_radius c n (hup 1).le (k+1))).trans
          (returnDisk_interlace c h k)
      · simp only [deepA,deepB,if_neg hz]
        exact (suffix_closure_subset c hj.le isClosed_closure subset_closure (hv (j+1))).trans
          (suffix_mono c n j (returnDisk_radial_closure c h (hlow (j+1))
            (cyclic_radius_strict hj hδ) (hup j).le k))
    · simp only [deepA,deepB,if_neg (Nat.succ_ne_zero j)]
      exact suffix_step c hj (hv (j+1))
    · simp only [deepA,deepB,if_neg (Nat.succ_ne_zero j)]
      exact suffix_step_image c hj (returnDisk_data c h (hlow (j+1)) (hup (j+1)).le k).1
        (hv (j+1))

/-- Every finite collection of prescribed open physical neighborhoods
can be met at a common sufficiently deep level, including the root.
In particular these can be chosen disjoint from the actual closed
obstacles of the stage. -/
theorem deep_cyclic_eventually_inside (c : ℂ) {n : ℕ} {r R δ : ℝ}
    (h : TrappedClosingReturn c n r R) (hδ : 0 < δ)
    (hbudget : r+δ*(n:ℝ)<R) (U : ℕ → Set ℂ)
    (ho : ∀ j ≤ n, IsOpen (U j))
    (hK : ∀ j ≤ n, phaseCarrier c n R j ⊆ U j) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ n, closure (deepB c n r δ k j) ⊆ U j := by
  have hrR := h.1.2.2.1.le
  have hU : ∀ j ≤ n, ∃ N, ∀ k ≥ N, closure (deepB c n r δ k j) ⊆ U j := by
    intro j hj
    by_cases hz : j=0
    · subst j
      -- The root target is one return earlier than its selected suffix.
      have hstep := suffix_eventual_margin c h (j:=0) (Nat.zero_le n) (U 0)
        (ho 0 (Nat.zero_le n)) (hK 0 (Nat.zero_le n))
      obtain ⟨M,hM⟩ := hstep
      refine ⟨M+1,fun k hk => ?_⟩
      have hkpos : 0 < k := by omega
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      simp only [deepB,if_pos rfl]
      have he : returnDisk c n r (l+1) =
          suffixCore c n (returnDisk c n r l) 0 := by rw [suffix_zero]; rfl
      rw [he]
      exact (closure_mono (suffix_mono c n 0 (returnDisk_mono_radius c n hrR l))).trans
        (hM l (by omega))
    · obtain ⟨M,hM⟩ := suffix_eventual_margin c h hj (U j) (ho j hj) (hK j hj)
      refine ⟨M,fun k hk => ?_⟩
      simp only [deepB,if_neg hz]
      have hrad : cyclicRadius n r δ j ≤ R :=
        (cyclic_radius_upper n j hδ.le).trans hbudget.le
      exact (closure_mono (suffix_mono c n j (returnDisk_mono_radius c n hrad k))).trans
        (hM k hk)
  classical
  let M : ℕ → ℕ := fun j => if hj : j ≤ n then Classical.choose (hU j hj) else 0
  refine ⟨(Finset.range (n+1)).sup M,?_⟩
  intro k hk j hj
  have hjr : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have hle : M j ≤ k := (Finset.le_sup hjr).trans hk
  have hchosen : Classical.choose (hU j hj) ≤ k := by
    simpa only [M,dif_pos hj] using hle
  exact Classical.choose_spec (hU j hj) k hchosen

end
end LoopsCyclicCarrierGeometry
