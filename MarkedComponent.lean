/-!
Finite deductions for the marked-component audit. The variables representing
connectedness, cut separation and the return are explicit inputs. No analytic
or topological realization is inferred from the combinatorics.
-/
namespace MarkedComponent

variable {X Y : Type}

def orbit (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (orbit f x n)

/-- Capacity is expressed by the impossibility of choosing b+1 different
occupied phases. The phase labels below may be any cyclic enumeration. -/
def Capacity (occupied : X → Prop) (b : Nat) : Prop :=
  ∀ v : Nat → X, (∀ i j, i ≤ b → j ≤ b → v i = v j → i = j) →
    (∀ i, i ≤ b → occupied (v i)) → False

/-- An orbit in the terminal sheet would use b+1 distinct places. -/
theorem no_anchor {b : Nat} {I : Type} {a : Nat → X} {limb sheet : X → Prop}
    {phase : Nat → I} {occupied : I → Prop}
    (bound : Capacity occupied b)
    (distinct : ∀ n i j, i ≤ b → j ≤ b → phase (n+i) = phase (n+j) → i = j)
    (whole : ∀ n, limb (a n) → occupied (phase n))
    (stay : ∀ n, sheet (a n) → ∀ i, i ≤ b → limb (a (n+i))) :
    ∀ n, ¬ sheet (a n) :=
  fun n h => bound (fun i => phase (n+i)) (distinct n)
    (fun i hi => whole _ (stay n h i hi))

/-- The two successive marks at the fixed image of a root cannot overlap. -/
theorem misses_root {B : Nat → Y → Prop} {G : Y → Y} {r : Y} {m : Nat}
    (push : ∀ n y, B n y → B (n+1) (G y))
    (apart : ∀ n y, B n y → B (n+1) y → False)
    (eventual : G (orbit G r m) = orbit G r m) :
    ∀ n, ¬ B n r := by
  intro n hr
  have follow : ∀ k, B (n+k) (orbit G r k) := by
    intro k
    induction k with
    | zero => exact hr
    | succ k ih => exact push _ _ ih
  have next := push _ _ (follow m)
  rw [eventual] at next
  exact apart _ _ (follow m) next

/-- The intersection of all continua containing the proposed marks. -/
def hull (cont : (Y → Prop) → Prop) (B : Nat → Y → Prop) (y : Y) : Prop :=
  ∀ C, cont C → (∀ n z, B n z → C z) → C y

/-- Only a projection bound on the carrier is used. A connected set
crossing this side must contain the cut point. -/
theorem prune {cont : (Y → Prop) → Prop} {B : Nat → Y → Prop}
    {a : Nat → X} {p : X → Y} {r : Y} {side : Y → Prop} {sheet L T : X → Prop}
    (outside : ∀ n, ¬ sheet (a n))
    (reflects : ∀ x, side (p x) ↔ sheet x)
    (cross : ∀ C, cont C → ∀ u v, C u → C v → side u → ¬ side v → C r)
    (kept : cont (fun y => ¬ side y))
    (connected : ∀ n, cont (B n))
    (anchors : ∀ n, B n (p (a n)))
    (avoid : ∀ n, ¬ B n r)
    (projects : ∀ x, T x → hull cont B (p x))
    (selected : ∀ x, L x → sheet x) :
    ∀ x, L x → T x → False := by
  intro x hx ht
  apply projects x ht _ kept _ ((reflects x).mpr (selected x hx))
  intro n z hz hs
  exact avoid n (cross _ (connected n) z _ hz (anchors n) hs
    (fun h => outside n ((reflects _).mp h)))

/-- A backward step off the central phase only needs injectivity on
the union and surjectivity of the target family A. -/
theorem back_step {A B : Y → Prop} {G : Y → Y}
    (inj : ∀ u v, (A u ∨ B u) → (A v ∨ B v) → G u = G v → u = v)
    {x : Y} (hx : B x) (hit : ∃ y, A y ∧ G y = G x) : A x := by
  obtain ⟨y, hy, eq⟩ := hit
  exact inj y x (.inl hy) (.inr hx) eq ▸ hy

/-- Any positive period P. Unroll the noncentral legs in reverse order.
A P and B P denote the returned marks. -/
theorem backward_cross {P : Nat} (pos : 0 < P)
    {A B : Nat → Y → Prop} {G : Y → Y} {x : Y}
    (central : ∀ y, A 1 (G y) → A 0 y)
    (onto : ∀ i, 0 < i → i < P → ∀ y, A (i+1) y → ∃ z, A i z ∧ G z = y)
    (inj : ∀ i, 0 < i → i < P → ∀ u v,
      (A i u ∨ B i u) → (A i v ∨ B i v) → G u = G v → u = v)
    (path : ∀ i, i < P → B i (orbit G x i))
    (last : A P (orbit G x P)) : A 0 x := by
  have go : ∀ k i, 0 < i → i+k = P → A i (orbit G x i) := by
    intro k
    induction k with
    | zero =>
      intro i _ hi
      have : i = P := hi
      exact this.symm ▸ last
    | succ k ih =>
      intro i hi he
      have lt : i < P := by omega
      exact back_step (inj i hi lt) (path i lt)
        (onto i hi lt _ (ih (i+1) (by omega) (by omega)))
  exact central x (go (P-1) 1 (by omega) (by omega))

/-- Component isolation implies closure under a symmetry of the return.
The reflected continuum meets the original at a fixed point of s. -/
theorem isolated_reflection {cont : (Y → Prop) → Prop} {B : Y → Prop}
    {R s : Y → Y} {d : Y}
    (component : ∀ C, cont C → C d → (∀ y, C y → B (R y)) → ∀ y, C y → B y)
    (image : cont (fun z => ∃ y, B y ∧ s y = z))
    (mark : B d) (fix : s d = d) (symm : ∀ y, R (s y) = R y)
    (forward : ∀ y, B y → B (R y)) : ∀ y, B y → B (s y) := by
  intro y hy
  apply component _ image ⟨d, mark, fix⟩ _ _ ⟨y, hy, rfl⟩
  rintro z ⟨v, hv, rfl⟩
  rw [symm]
  exact forward _ hv

/-- Saturating the central mark under the two-point fibers gives
the central hypothesis of backward_cross for the reverse direction. -/
theorem central_inverse {B V : Y → Prop} {G s : Y → Y}
    (onto : ∀ z, V z → ∃ y, B y ∧ G y = z)
    (pairs : ∀ x y, G y = G x → x = y ∨ x = s y)
    (closed : ∀ y, B y → B (s y)) : ∀ x, V (G x) → B x := by
  intro x hx
  obtain ⟨y, hy, he⟩ := onto _ hx
  rcases pairs x y he with h | h
  · exact h.symm ▸ hy
  · exact h.symm ▸ closed y hy

/-- Induction on the backward tree of the critical mark. -/
theorem backward_tree {A B : Y → Prop} {R : Y → Y} {d : Y}
    (forward : ∀ y, A y → A (R y))
    (back : ∀ y, A y → B (R y) → B y) (mark : B d) :
    ∀ k x, A x → orbit R x k = d → B x := by
  have shift : ∀ k x, orbit R x (k+1) = orbit R (R x) k := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; exact congrArg R (ih x)
  intro k
  induction k with
  | zero =>
    intro x _ h
    change x = d at h
    exact h.symm ▸ mark
  | succ k ih =>
    intro x hx he
    rw [shift] at he
    exact back x hx (ih _ (forward x hx) he)

/-- A cyclic block shorter than one full period cannot repeat a label,
including a block wrapping through zero. -/
theorem cyclic_block {b P : Nat} (short : b < P) (n i j : Nat)
    (hi : i ≤ b) (hj : j ≤ b) (h : (n+i)%P = (n+j)%P) : i = j := by
  have cancel (k : Nat) (hk : k ≤ b) : (P - n%P + (n+k)%P)%P = k := by
    have hn := Nat.mod_lt n (show 0 < P by omega)
    rw [← Nat.mod_add_mod n P k, Nat.add_mod_mod, ← Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_of_lt hn), Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact (cancel i hi).symm.trans ((congrArg (fun r => (P - n%P + r)%P) h).trans (cancel j hj))

/-- Terminal cut argument with actual cyclic phase indices. The geometry
enters through the limb, side, connectedness and projection conditions.
There is no equality hypothesis between the two families of marks. -/
theorem terminal_exclusion {b P : Nat} {occupied : Nat → Prop}
    {cont : (Y → Prop) → Prop} {B : Nat → Y → Prop}
    {a : Nat → X} {p : X → Y} {r : Y} {G : Y → Y}
    {side : Y → Prop} {limb sheet L T : X → Prop}
    (short : b < P) (bound : Capacity occupied b)
    (whole : ∀ n, limb (a n) → occupied (n%P))
    (stay : ∀ n, sheet (a n) → ∀ i, i ≤ b → limb (a (n+i)))
    (reflects : ∀ x, side (p x) ↔ sheet x)
    (cross : ∀ C, cont C → ∀ u v, C u → C v → side u → ¬ side v → C r)
    (kept : cont (fun y => ¬ side y))
    (connected : ∀ n, cont (B n))
    (start : B 0 (p (a 0))) (commutes : ∀ n, G (p (a n)) = p (a (n+1)))
    (push : ∀ n y, B n y → B (n+1) (G y))
    (apart : ∀ n y, B n y → B (n+1) y → False)
    (eventual : G (orbit G r b) = orbit G r b)
    (projects : ∀ x, T x → hull cont B (p x))
    (selected : ∀ x, L x → sheet x) :
    ∀ x, L x → T x → False := by
  have anchors : ∀ n, B n (p (a n)) := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih => rw [← commutes]; exact push n _ ih
  have off := no_anchor (phase := fun k => k%P) bound (cyclic_block short) whole stay
  exact prune off reflects cross kept connected anchors (misses_root push apart eventual)
    projects selected

end MarkedComponent
