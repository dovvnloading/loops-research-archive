import QuadraticInverseGraphMatching

/-! # Coherent actual inverse histories

The paired finite graphs preserve every parent with its two inverse
occurrences. Arbitrary finite-depth histories extend to the compact
space of genuine bounded inverse histories in the original plane.
This is not compactness of normalized analytic carriers. -/

namespace LoopsQuadraticInverseHistoryCompactness

open Set Function Filter
open scoped Topology
open LoopsQuadraticTransversality LoopsQuadraticCylinderCensus
open LoopsQuadraticCriticalFiberCensus LoopsQuadraticInverseGraphMatching

noncomputable section

def pairedParent (c d : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1^2+c,p.2^2+d)

/-- Parent projection keeps exactly two occurrences of each paired
parent, including at a critical collision. -/
theorem pairedLeaves_parent (c d : ℂ) (n : ℕ) (u v : ℂ) :
    (pairedLeaves c d (n+1) u v).map (pairedParent c d) =
      pairedLeaves c d n u v + pairedLeaves c d n u v := by
  induction n generalizing u v with
  | zero =>
    let a := fiberRoot c u
    let b := nearRoot d v a
    have ha : a^2+c = u := fiberRoot_spec c u
    have hb : b^2+d = v := nearRoot_spec d v a
    change (({(a,b)} : Multiset (ℂ × ℂ)) + {(-a,-b)}).map
      (pairedParent c d) = {(u,v)} + {(u,v)}
    simp [Multiset.map_add,pairedParent,ha,hb,neg_sq]
  | succ n ih =>
    let a := fiberRoot c u
    let b := nearRoot d v a
    change (pairedLeaves c d (n+1) a b +
      pairedLeaves c d (n+1) (-a) (-b)).map (pairedParent c d) =
      (pairedLeaves c d n a b + pairedLeaves c d n (-a) (-b)) +
      (pairedLeaves c d n a b + pairedLeaves c d n (-a) (-b))
    rw [Multiset.map_add,ih,ih]
    ac_rfl

/-- The actual complex polynomial iterate is proper. -/
theorem actual_return_proper (c : ℂ) (n : ℕ) :
    IsProperMap (fun z : ℂ => returnOrbit c z n) := by
  simpa only [returnOrbit_eq_iterate] using quadratic_iterate_proper c n

/-- Extend the reverse orbit of a point through its actual finite return;
after that depth, choose additional genuine preimages. -/
def extendHistory (c x : ℂ) : ℕ → ℕ → ℂ
  | 0,k => (fiberRoot c)^[k] x
  | n+1,0 => returnOrbit c x (n+1)
  | n+1,k+1 => extendHistory c x n k

theorem extendHistory_prefix (c x : ℂ) (n k : ℕ) (hk : k ≤ n) :
    extendHistory c x n k = returnOrbit c x (n-k) := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => simp [extendHistory]
    | succ k =>
      have hk' : k ≤ n := by omega
      simpa only [extendHistory, Nat.succ_sub_succ_eq_sub] using ih k hk'

theorem extendHistory_step (c x : ℂ) (n k : ℕ) :
    (extendHistory c x n (k+1))^2+c = extendHistory c x n k := by
  induction n generalizing k with
  | zero =>
    change (((fiberRoot c)^[k+1]) x)^2+c = ((fiberRoot c)^[k]) x
    rw [Function.iterate_succ_apply',fiberRoot_spec]
  | succ n ih =>
    cases k with
    | zero =>
      change (extendHistory c x n 0)^2+c = returnOrbit c x (n+1)
      rw [extendHistory_prefix c x n 0 (Nat.zero_le n),Nat.sub_zero,returnOrbit]
    | succ k => exact ih k

/-- One common disk contains all inverse levels, not just any fixed level. -/
theorem inverse_stays_bounded (c a w : ℂ) (C R : ℝ) (hR : 0 ≤ R)
    (hRC : R+C ≤ R^2) (hc : ‖c‖ ≤ C) (hw : ‖w‖ ≤ R)
    (ha : a^2+c = w) : ‖a‖ ≤ R := by
  have hs : a^2 = w-c := by linear_combination ha
  have hn : ‖a‖^2 ≤ R+C := by
    rw [← norm_pow,hs]
    exact (norm_sub_le _ _).trans (add_le_add hw hc)
  by_contra! hlt
  have hpos : 0 < (‖a‖-R)*(‖a‖+R) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith only [hn,hRC,hpos]

/-- The actual bounded inverse-history space over all parameters
in the specified disk, with no bound on the length of the history. -/
def boundedHistories (C R : ℝ) : Set (ℂ × (ℕ → ℂ)) :=
  {p | ‖p.1‖ ≤ C ∧ ∀ k : ℕ, ‖p.2 k‖ ≤ R ∧ (p.2 (k+1))^2+p.1 = p.2 k}

theorem boundedHistories_closed (C R : ℝ) : IsClosed (boundedHistories C R) := by
  have hc : IsClosed {p : ℂ × (ℕ → ℂ) | ‖p.1‖ ≤ C} :=
    isClosed_le (continuous_norm.comp continuous_fst) continuous_const
  have heval (k : ℕ) : Continuous (fun p : ℂ × (ℕ → ℂ) => p.2 k) :=
    (continuous_apply k).comp continuous_snd
  have hk (k : ℕ) : IsClosed {p : ℂ × (ℕ → ℂ) |
      ‖p.2 k‖ ≤ R ∧ (p.2 (k+1))^2+p.1 = p.2 k} :=
    (isClosed_le (continuous_norm.comp (heval k)) continuous_const).inter
      (isClosed_eq (((heval (k+1)).pow 2).add continuous_fst) (heval k))
  have he : boundedHistories C R =
      {p : ℂ × (ℕ → ℂ) | ‖p.1‖ ≤ C} ∩
        ⋂ k : ℕ, {p : ℂ × (ℕ → ℂ) |
          ‖p.2 k‖ ≤ R ∧ (p.2 (k+1))^2+p.1 = p.2 k} := by
    ext p
    simp [boundedHistories]
  rw [he]
  exact hc.inter (isClosed_iInter hk)

theorem boundedHistories_compact (C R : ℝ) : IsCompact (boundedHistories C R) := by
  have hpi : IsCompact (Set.pi Set.univ (fun _ : ℕ => Metric.closedBall (0:ℂ) R)) :=
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  apply ((isCompact_closedBall (0:ℂ) C).prod hpi).of_isClosed_subset
    (boundedHistories_closed C R)
  intro p hp
  change ‖p.1‖ ≤ C ∧ ∀ k : ℕ, ‖p.2 k‖ ≤ R ∧
    (p.2 (k+1))^2+p.1 = p.2 k at hp
  refine ⟨?_,?_⟩
  · simpa [Metric.mem_closedBall,dist_zero_right] using hp.1
  · apply Set.mem_univ_pi.mpr
    intro k
    simpa [Metric.mem_closedBall,dist_zero_right] using (hp.2 k).1

theorem extendHistory_mem (c x : ℂ) (n : ℕ) (C R : ℝ)
    (hR : 0 ≤ R) (hRC : R+C ≤ R^2) (hc : ‖c‖ ≤ C)
    (hx : ‖returnOrbit c x n‖ ≤ R) :
    (c,extendHistory c x n) ∈ boundedHistories C R := by
  have hb (k : ℕ) : ‖extendHistory c x n k‖ ≤ R := by
    induction k with
    | zero => simpa only [extendHistory_prefix c x n 0 (Nat.zero_le n),Nat.sub_zero]
        using hx
    | succ k ih =>
      exact inverse_stays_bounded c _ _ C R hR hRC hc ih (extendHistory_step c x n k)
  exact ⟨hc, fun k => ⟨hb k,extendHistory_step c x n k⟩⟩

/-- Simultaneous extraction of the actual inverse history and an already
compact side-state encoding, on the same subsequence. No closedness
or realizability of the source's analytic markings is asserted. -/
theorem joint_history_limit {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    (K : Set S) (hK : IsCompact K) (s : ℕ → S) (hs : ∀ j, s j ∈ K)
    (c x : ℕ → ℂ) (n : ℕ → ℕ) (C R : ℝ) (hR : 0 ≤ R)
    (hRC : R+C ≤ R^2) (hc : ∀ j, ‖c j‖ ≤ C)
    (hx : ∀ j, ‖returnOrbit (c j) (x j) (n j)‖ ≤ R) :
    ∃ p ∈ boundedHistories C R ×ˢ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => ((c (φ j),extendHistory (c (φ j)) (x (φ j)) (n (φ j))),
        s (φ j))) atTop (𝓝 p) := by
  let seq : ℕ → (ℂ × (ℕ → ℂ)) × S :=
    fun j => ((c j,extendHistory (c j) (x j) (n j)),s j)
  have hseq (j : ℕ) : seq j ∈ boundedHistories C R ×ˢ K :=
    ⟨extendHistory_mem (c j) (x j) (n j) C R hR hRC (hc j) (hx j),hs j⟩
  exact ((boundedHistories_compact C R).prod hK).tendsto_subseq hseq

/-- If the depths diverge, any fixed coordinate on the extracted sequence
eventually belongs to the original finite return, not its arbitrary extension. -/
theorem eventually_actual_prefix (c x : ℕ → ℂ) (n φ : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hφ : StrictMono φ) (k : ℕ) :
    ∀ᶠ j in atTop,
      extendHistory (c (φ j)) (x (φ j)) (n (φ j)) k =
        returnOrbit (c (φ j)) (x (φ j)) (n (φ j)-k) := by
  have h := (hn.comp hφ.tendsto_atTop).eventually_ge_atTop k
  filter_upwards [h] with j hj
  exact extendHistory_prefix _ _ _ k hj

end
end LoopsQuadraticInverseHistoryCompactness
