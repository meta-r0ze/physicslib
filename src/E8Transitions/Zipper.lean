import E8Transitions.Protocol

/-!
# The zipper: adding a node when each node knows only itself

`Protocol.no_bounded_addition`: no finite repair adds a node to a perfect lattice. `Protocol.one_on_ray`: an endless shift along
a ray does. Here is that shift as a local step. One displaced node is in hand. Each tick it takes the place of
the next node on the ray, which is then in hand. A site is either held by a node or a hole.

* `zip_bijective`: the step only swaps, so nothing is lost. It reads one site.
* `zip_run`: after `n` ticks the new node sits at the start, the nodes passed have moved up by one, and one node is in
  hand. So behind the zipper the row is whole again, and there is always exactly one flaw, which moves.
* `zip_hole`: at a hole the hand comes out empty. The row up to there has gained the new node and lost the hole.
* `no_quiet_heal`: the zipper cannot then simply vanish. If an empty hand leaves everything as it is, filling a hole
  has merged two histories. Conservation asks for a trace of what was healed.

**Allowed, not forced:** that the vacuum starts a zipper, and along which ray.
-/

namespace E8Transitions.Zipper

variable {A : Type*}

/-- Where the zipper is, what it holds, and what each site of the row holds. `none` is a hole or an empty hand. -/
structure State (A : Type*) where
  at_ : ℤ
  hand : Option A
  row : ℤ → Option A

/-- One tick: swap the hand with this site and go on. -/
def zip (s : State A) : State A := ⟨s.at_ + 1, s.row s.at_, Function.update s.row s.at_ s.hand⟩

/-- The tick undone. -/
def unzip (s : State A) : State A :=
  ⟨s.at_ - 1, s.row (s.at_ - 1), Function.update s.row (s.at_ - 1) s.hand⟩

/-- **Nothing is lost.** -/
theorem zip_bijective : Function.Bijective (zip (A := A)) :=
  Function.bijective_iff_has_inverse.2 ⟨unzip, fun s => by simp [zip, unzip], fun s => by simp [zip, unzip]⟩

/-- **The zipper runs and leaves a whole row behind it.** -/
theorem zip_run (new : Option A) (row : ℤ → Option A) (n : ℕ) :
    zip^[n + 1] ⟨0, new, row⟩ =
      ⟨n + 1, row n, fun k => if k = 0 then new else if 0 < k ∧ k ≤ n then row (k - 1) else row k⟩ := by
  induction n with
  | zero =>
    simp only [zip, Function.iterate_succ_apply, Function.iterate_zero, id, Nat.cast_zero, zero_add]
    congr 1
    funext k
    by_cases h : k = 0
    · subst h; simp
    · have : ¬ (0 < k ∧ k ≤ 0) := by omega
      simp [h, this]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [zip]
    push_cast
    have h0 : ¬ ((n : ℤ) + 1 = 0) := by omega
    have h1 : ¬ (0 < (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ n) := by omega
    congr 1
    · simp only [h0, h1, ite_false]
    · funext k
      by_cases hk : k = n + 1
      · subst hk
        have h2 : 0 < (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ n + 1 := by omega
        simp [h0, h2]
      · rw [Function.update_of_ne hk]
        by_cases k0 : k = 0
        · simp [k0]
        · have e : (0 < k ∧ k ≤ (n : ℤ)) ↔ (0 < k ∧ k ≤ (n : ℤ) + 1) := by omega
          simp only [k0, ite_false, e]

/-- **At a hole the hand comes out empty.** Every site up to the hole is then filled. -/
theorem zip_hole (new : A) (row : ℤ → Option A) (n : ℕ) (hole : row n = none)
    (full : ∀ k : ℤ, 0 ≤ k → k < n → row k ≠ none) :
    (zip^[n + 1] ⟨0, some new, row⟩).hand = none ∧
      ∀ k : ℤ, 0 ≤ k → k ≤ n → (zip^[n + 1] ⟨0, some new, row⟩).row k ≠ none := by
  rw [zip_run]
  refine ⟨hole, fun k h0 h1 => ?_⟩
  by_cases k0 : k = 0
  · simp [k0]
  · have h2 : 0 < k ∧ k ≤ (n : ℤ) := by omega
    simpa [k0, h2] using full (k - 1) (by omega) (by omega)

/-- **No quiet healing.** Let an empty hand pass without changing the row, and let a full hand fill a hole and go on empty.
Then two different histories end in the same state. -/
theorem no_quiet_heal (step : State A → State A) (a : A)
    (idle : ∀ (p : ℤ) (row : ℤ → Option A), step ⟨p, none, row⟩ = ⟨p + 1, none, row⟩)
    (fill : ∀ (p : ℤ) (row : ℤ → Option A), row p = none →
      step ⟨p, some a, row⟩ = ⟨p + 1, none, Function.update row p (some a)⟩) : ¬ Function.Injective step := by
  intro h
  have e := h ((fill 0 (fun _ => none) rfl).trans
    (idle 0 (Function.update (fun _ => none) 0 (some a))).symm)
  exact Option.some_ne_none a (congrArg State.hand e)

end E8Transitions.Zipper
