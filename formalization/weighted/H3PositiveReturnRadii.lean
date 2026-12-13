import H3PositiveReturnBudget

/-! # Safe actual inverse radii and the positive-coefficient distortion budget

The real inverse at a larger target radius constructs a coherent
family of smaller-root radii. Comparing two such families controls
the sum of the *relative* nonlinear terms, uniformly in depth.
-/

namespace H3PositiveReturnRadii

open Set Function Filter
open scoped Topology
open H3PositiveReturnBudget H3NormalizedOrbitBudget

noncomputable section

/-- Select the small positive inverse root using only an existing
positive preimage bound. The root can be critical at the endpoint. -/
theorem smaller_positive_root (b T v : ℝ)
    (hb : 0 ≤ b) (hT : 0 < T) (hv : 0 < v)
    (h : v ≤ T-b*T^2) :
    ∃ t, 0 < t ∧ t ≤ T ∧ b*t ≤ 1/2 ∧ t-b*t^2=v := by
  by_cases hb0 : b=0
  · subst b
    simp only [zero_mul,sub_zero] at h
    exact ⟨v,hv,h,by norm_num,by ring⟩
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let q : ℝ := 1/(2*b)
  let u : ℝ := min T q
  have hq : 0 < q := by dsimp [q]; positivity
  have hu : 0 < u := lt_min hT hq
  have huT : u ≤ T := min_le_left _ _
  have hbu : b*u ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right T q) hb
    have he : b*q=1/2 := by dsimp [q]; field_simp [hb0] <;> ring
    rwa [he] at hh
  have hfu : v ≤ u-b*u^2 := by
    by_cases hTq : T ≤ q
    · simpa only [u,min_eq_left hTq] using h
    · have huq : u=q := min_eq_right (le_of_not_ge hTq)
      have he : (q-b*q^2)-(T-b*T^2)=b*(T-q)^2 := by
        dsimp [q]
        field_simp [hb0] <;> ring
      rw [huq]
      linarith [mul_nonneg hb (sq_nonneg (T-q))]
  let f : ℝ → ℝ := fun t => t-b*t^2
  have hcont : ContinuousOn f (Icc 0 u) := by
    dsimp [f]
    fun_prop
  have hmem : v ∈ Icc (f 0) (f u) := by
    exact ⟨by simpa [f] using hv.le,hfu⟩
  obtain ⟨t,ht,hf⟩ := intermediate_value_Icc hu.le hcont hmem
  have htpos : 0 < t := by
    by_contra! hn
    have ht0 : t=0 := le_antisymm hn ht.1
    subst t
    simp [f] at hf
    linarith
  exact ⟨t,htpos,ht.2.trans huT,
    (mul_le_mul_of_nonneg_left ht.2 hb).trans hbu,hf⟩

/-- Backward construction of all smaller-root radii, without a
hypothesis on the number of steps or on the original orbit separation. -/
theorem safe_history_below (b T : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (hb : ∀ i < n, 0 ≤ b i) (hT : ∀ i ≤ n, 0 < T i)
    (hrec : ∀ i < n, T (i+1)=T i-b i*(T i)^2)
    (hr : 0 < r) (hrT : r ≤ T n) :
    ∃ t : ℕ → ℝ, t n=r ∧
      (∀ i ≤ n, 0 < t i ∧ t i ≤ T i) ∧
      ∀ i < n, t (i+1)=t i-b i*(t i)^2 ∧ b i*t i≤1/2 := by
  induction n generalizing r with
  | zero =>
    exact ⟨fun _ => r,rfl,fun i hi => by
      have he : i=0 := by omega
      subst i
      exact ⟨hr,hrT⟩,fun i hi => by omega⟩
  | succ n ih =>
    have hlast := hrec n (by omega)
    obtain ⟨s,hs,hsT,hsb,hseq⟩ := smaller_positive_root (b n) (T n) r
      (hb n (by omega)) (hT n (by omega)) hr (by rw [← hlast]; exact hrT)
    obtain ⟨t,ht,htpos,htrec⟩ := ih s
      (fun i hi => hb i (by omega)) (fun i hi => hT i (by omega))
      (fun i hi => hrec i (by omega)) hs hsT
    let u := Function.update t (n+1) r
    have hu (i : ℕ) (hi : i ≤ n) : u i=t i := by
      simp [u,show i ≠ n+1 by omega]
    have hulast : u (n+1)=r := by simp [u]
    refine ⟨u,hulast,?_,?_⟩
    · intro i hi
      by_cases he : i=n+1
      · subst i
        rw [hulast]
        exact ⟨hr,hrT⟩
      · rw [hu i (by omega)]
        exact htpos i (by omega)
    · intro i hi
      by_cases he : i=n
      · subst i
        rw [hulast,hu n (le_refl _),ht]
        exact ⟨hseq.symm,hsb⟩
      · rw [hu i (by omega),hu (i+1) (by omega)]
        exact htrec i (by omega)

/-- An actual selected component supplies a witness for the backward
radius construction at any radius strictly below its full target. -/
theorem selected_safe_history (b : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i < n, 0 ≤ b i)
    (hi : InjOn (perturbIter (fun i => (b i:ℂ)) n)
      (selectedComponent (fun i => (b i:ℂ)) n))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ t : ℕ → ℝ, t n=r ∧ (∀ i ≤ n, 0 < t i) ∧
      ∀ i < n, t (i+1)=t i-b i*(t i)^2 ∧ b i*t i≤1/2 := by
  obtain ⟨x,_,hx⟩ := real_inverse_exists b n r hr hr1 hi
  rw [perturb_ofReal,← Complex.ofReal_neg] at hx
  have he : realPerturb b n x = -r := Complex.ofReal_injective hx
  let T : ℕ → ℝ := fun i => -realPerturb b i x
  have hT (i : ℕ) (hi : i≤n) : 0 < T i := by
    by_contra! hn
    have hh := realPerturb_nonneg_forward b n i x hi hb (by dsimp [T] at hn; linarith)
    rw [he] at hh
    linarith
  have hrec (i : ℕ) (hi : i<n) : T (i+1)=T i-b i*(T i)^2 := by
    dsimp [T]
    rw [realPerturb]
    ring
  have hlast : T n=r := by simp [T,he]
  obtain ⟨t,ht,htpos,htrec⟩ := safe_history_below b T n r hb hT hrec hr hlast.ge
  exact ⟨t,ht,fun i hi => (htpos i hi).1,htrec⟩

def weightedBudget (b t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => weightedBudget b t n+b n*t n

/-- Exact ratio identity between two positive safe histories. -/
theorem safe_ratio_step (b t s : ℕ → ℝ) (i : ℕ)
    (hs : 0 < s i) (hs' : 0 < s (i+1))
    (htrec : t (i+1)=t i-b i*(t i)^2)
    (hsrec : s (i+1)=s i-b i*(s i)^2)
    (hsmall : b i*s i≤1/2) :
    t (i+1)/s (i+1)-t i/s i =
      (b i*t i*(1-t i/s i))/(1-b i*s i) := by
  have hden : 0 < 1-b i*s i := by linarith
  rw [htrec,hsrec]
  have he : s i-b i*(s i)^2=s i*(1-b i*s i) := by ring
  rw [he]
  field_simp [hs.ne',hden.ne'] <;> ring

/-- The real histories force a relative budget uniform in the total
depth, with a strict gap from criticality at the smaller target radius. -/
theorem safe_ratio_budget (b t s : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i<n, 0≤b i)
    (ht : ∀ i≤n, 0 < t i ∧ t i ≤ s i)
    (hs : ∀ i≤n, 0<s i)
    (htrec : ∀ i<n, t (i+1)=t i-b i*(t i)^2)
    (hsrec : ∀ i<n, s (i+1)=s i-b i*(s i)^2 ∧ b i*s i≤1/2)
    (hq : t n/s n < 1) :
    (∀ i<n, 2*b i*t i≤t n/s n) ∧
    weightedBudget b t n≤(t n/s n)/(1-t n/s n) := by
  let u : ℕ → ℝ := fun i => t i/s i
  let q := u n
  have hu (i : ℕ) (hi : i≤n) : 0<u i ∧ u i≤1 :=
    ⟨div_pos (ht i hi).1 (hs i hi),
      (div_le_iff₀ (hs i hi)).mpr (by simpa using (ht i hi).2)⟩
  have hq1 : q<1 := hq
  have hident (i : ℕ) (hi : i<n) :
      u (i+1)-u i = (b i*t i*(1-u i))/(1-b i*s i) :=
    safe_ratio_step b t s i (hs i hi.le) (hs (i+1) (by omega))
      (htrec i hi) (hsrec i hi).1 (hsrec i hi).2
  have hstep (i : ℕ) (hi : i<n) : u i≤u (i+1) := by
    have hden : 0≤1-b i*s i := by linarith [(hsrec i hi).2]
    have hn : 0≤(b i*t i*(1-u i))/(1-b i*s i) :=
      div_nonneg (mul_nonneg (mul_nonneg (hb i hi) (ht i hi.le).1.le)
        (sub_nonneg.mpr (hu i hi.le).2)) hden
    linarith [hident i hi]
  have hmono (j : ℕ) (hj : j≤n) : ∀ i≤j, u i≤u j := by
    induction j with
    | zero =>
      intro i hi
      have he : i=0 := by omega
      simp [he]
    | succ j ih =>
      intro i hi
      by_cases he : i=j+1
      · simp [he]
      · exact (ih (by omega) i (by omega)).trans (hstep j (by omega))
  have hleq (i : ℕ) (hi : i≤n) : u i≤q := hmono n (le_refl _) i hi
  have hcharge (i : ℕ) (hi : i<n) : (1-q)*(b i*t i)≤u (i+1)-u i := by
    have hden : 0<1-b i*s i := by linarith [(hsrec i hi).2]
    have hden1 : 1-b i*s i≤1 := by
      linarith [mul_nonneg (hb i hi) (hs i hi.le).le]
    have hnum : 0≤b i*t i*(1-u i) :=
      mul_nonneg (mul_nonneg (hb i hi) (ht i hi.le).1.le)
        (sub_nonneg.mpr (hu i hi.le).2)
    have h1 : (1-q)*(b i*t i)≤b i*t i*(1-u i) := by
      nlinarith only [mul_le_mul_of_nonneg_left
        (show 1-q≤1-u i by linarith [hleq i hi.le])
        (mul_nonneg (hb i hi) (ht i hi.le).1.le)]
    have h2 : b i*t i*(1-u i)≤(b i*t i*(1-u i))/(1-b i*s i) :=
      (le_div_iff₀ hden).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hden1 hnum])
    rw [hident i hi]
    exact h1.trans h2
  have hsum (j : ℕ) (hj : j≤n) : (1-q)*weightedBudget b t j≤u j := by
    induction j with
    | zero => simpa [weightedBudget] using (hu 0 (by omega)).1.le
    | succ j ih =>
      have hh := ih (by omega)
      have hstep' := hcharge j (by omega)
      rw [weightedBudget,mul_add]
      linarith
  refine ⟨?_,?_⟩
  · intro i hi
    have hmul : t i=u i*s i := by
      dsimp [u]
      field_simp [(hs i hi.le).ne']
    have he : 2*b i*t i=u i*(2*b i*s i) := by rw [hmul]; ring
    rw [he]
    calc
      u i*(2*b i*s i)≤u i*1 :=
        mul_le_mul_of_nonneg_left (by linarith [(hsrec i hi).2]) (hu i hi.le).1.le
      _ = u i := mul_one _
      _ ≤ q := hleq i hi.le
  · apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    have hh := hsum n (le_refl _)
    nlinarith only [hh]

/-- Derive the two coupled safe histories for any two interior
radii of the actual selected return. -/
theorem selected_relative_budget (b : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i<n,0≤b i)
    (hi : InjOn (perturbIter (fun i => (b i:ℂ)) n)
      (selectedComponent (fun i => (b i:ℂ)) n))
    (r R : ℝ) (hr : 0<r) (hrr : r<R) (hR : R<1) :
    ∃ t : ℕ → ℝ, t n=r ∧ (∀ i≤n,0<t i) ∧
      (∀ i<n, t (i+1)=t i-b i*(t i)^2 ∧ 2*b i*t i≤r/R) ∧
      weightedBudget b t n≤(r/R)/(1-r/R) := by
  have hRp : 0<R := hr.trans hrr
  obtain ⟨s,hs,hspos,hsrec⟩ := selected_safe_history b n hb hi R hRp hR
  obtain ⟨t,ht,htpos,htrec⟩ := safe_history_below b s n r hb hspos
    (fun i hi => (hsrec i hi).1) hr (by rw [hs]; exact hrr.le)
  have hq : t n/s n<1 := by rw [ht,hs]; exact (div_lt_one₀ hRp).mpr hrr
  obtain ⟨hsmall,hbudget⟩ := safe_ratio_budget b t s n hb htpos hspos
    (fun i hi => (htrec i hi).1) hsrec hq
  rw [ht,hs] at hsmall hbudget
  exact ⟨t,ht,fun i hi => (htpos i hi).1,
    fun i hi => ⟨(htrec i hi).1,hsmall i hi⟩,hbudget⟩

end
end H3PositiveReturnRadii
