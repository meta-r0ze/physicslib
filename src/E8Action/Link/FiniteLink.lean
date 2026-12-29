import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import E8Action.Link.WholeRate

/-!
# A link with a top

`WholeRate`: the number of a link is any whole number, and a hop changes it by one. PM asks for a finite node (*PM-2*, `4_cap_map_dirac`: "a strictly bounded state space per node"). Can a link have a top and still lose nothing?

**Yes.** Take the numbers `−B, …, B` and a charge at one of the two ends. The hop pairs each state with its partner. Two states have none (`no_partner`), and they stay as they are.

| Statement | Where |
| --- | --- |
| It loses nothing and is its own inverse | `gate_back` |
| Gauss holds in whole numbers, also where nothing moves. No number is cut to a remainder | `gate_law` |
| It moves the charge if there is room for one unit | `gate_moves` |
| It is the free hop where that has room, and for each state from some `B` on | `gate`, `gate_free` |
| **There is no other rule** that keeps Gauss and the range and is the free hop inside | `only_completion` |
| For amplitudes a phase is left at each of the two states | `edge_alone` |

**A number is two stores.** `stores_iff`: a number from `−B` to `B` is the same as `2B` units, some at one end of the link and the rest at the other. `hop_takes_unit`: **a hop takes one unit along**, from the end it leaves to the end it comes to. So the number of a link can be held by its two ends, and nothing has to sit in between. That the units belong to the ends is a way to hold them, and E8 is not shown to do it.

**Fewer than one unit up and one down.** Gauss reads differences, so it does not see a common shift (`shift_gauss`). So the total `N` of units need not be even (`pass`, `pass_back`, `pass_is_gate`). `one_unit`: **one unit on a link is the least that lets a charge pass.** Then the link has two states, the unit is at one end or at the other, and no state is empty: each link points one way. The price is the same for both, so it does nothing.

**What the finite node of PM is about.** The paper counts `ν = 16` channels: the parts of a spinor in one sector. In Lean `ν` counts carriers (`E8Substrate.Channels.nu`). Both are numbers of labels, and neither says how many units a link holds. The paper has a link only as a phase that joins two frames, and gives it no room of its own. So the sentence on the node excludes a number without a top if the link is kept at the nodes, and the count `16` does not give the top.

**Premises.** Those of `WholeRate`, and a top `B`. It has no value here.
-/

namespace E8Action.FiniteLink

/-- A charge at one end of a link (`false` for the start, `true` for the end) and the number of the link. -/
abbrev Link := Bool × ℤ

/-- The number is one of `-B, …, B`. -/
def Fits (B : ℕ) (s : Link) : Prop := -(B : ℤ) ≤ s.2 ∧ s.2 ≤ B

instance (B : ℕ) (s : Link) : Decidable (Fits B s) := inferInstanceAs (Decidable (_ ∧ _))

/-- What Gauss reads at the start of the link: what goes out, less the charge that is there. -/
def law (s : Link) : ℤ := s.2 - if s.1 then 0 else 1

/-- The hop with no bound: `WholeRate.carry` from the start, and back from the end. -/
def free (s : Link) : Link := if s.1 then (false, s.2 + 1) else (true, s.2 - 1)

/-- **The finite hop**: as before if the number has room, and nothing if it has not. -/
def gate (B : ℕ) (s : Link) : Link := if Fits B (free s) then free s else s

theorem free_free (s : Link) : free (free s) = s := by obtain ⟨b, n⟩ := s; cases b <;> simp [free]

/-- **It loses nothing and is its own inverse.** -/
theorem gate_back {B : ℕ} {s : Link} (h : Fits B s) : gate B (gate B s) = s ∧ Fits B (gate B s) := by
  unfold gate
  by_cases k : Fits B (free s)
  · simp only [k, ite_true, free_free, h, and_self]
  · simp only [k, ite_false, h, and_self]

/-- **Gauss holds in whole numbers**, at both ends, also for a hop that does not take place. -/
theorem gate_law (B : ℕ) (s : Link) : law (gate B s) = law s := by
  obtain ⟨b, n⟩ := s
  unfold gate; split_ifs
  · cases b <;> simp [free, law]
  · rfl

/-- **Only two states have no partner**: at the start with the least number, and at the end with the greatest. -/
theorem no_partner {B : ℕ} {s : Link} (h : Fits B s) : ¬Fits B (free s) ↔ s = (false, -(B : ℤ)) ∨ s = (true, (B : ℤ)) := by
  obtain ⟨b, n⟩ := s
  cases b <;> simp only [Fits, free, Prod.mk.injEq, Bool.false_eq_true, ite_false, ite_true, true_and, false_and, or_false, false_or, reduceCtorEq] at h ⊢ <;> omega

/-- One charge and one law leave at most two states. -/
theorem same_law {s t : Link} (h : law s = law t) : t = s ∨ t = free s := by
  obtain ⟨b, n⟩ := s
  obtain ⟨c, m⟩ := t
  cases b <;> cases c <;> simp [law, free] at h ⊢ <;> omega

/-- **There is no other completion.** A rule on the states that fit, which keeps Gauss and agrees with the free hop where that fits, is `gate`. That it loses nothing need not be asked. -/
theorem only_completion {B : ℕ} (f : Link → Link) (fits : ∀ s, Fits B s → Fits B (f s)) (gauss : ∀ s, Fits B s → law (f s) = law s) (inside : ∀ s, Fits B s → Fits B (free s) → f s = free s) :
    ∀ s, Fits B s → f s = gate B s := by
  intro s h
  unfold gate
  split_ifs with k
  · exact inside s h k
  · rcases same_law (gauss s h).symm with e | e
    · exact e
    · exact absurd (e ▸ fits s h) k

/-- **For amplitudes two phases are left**, one at each of the two states: an update that keeps Gauss and the range takes such a state to itself alone. -/
theorem edge_alone {B : ℕ} (M : Link → Link → ℂ) (gauss : ∀ s t, M t s ≠ 0 → law t = law s ∧ Fits B t) {s : Link} (edge : ¬Fits B (free s)) (t : Link) (ts : t ≠ s) : M t s = 0 := by
  by_contra k
  obtain ⟨a, c⟩ := gauss s t k
  rcases same_law a.symm with e | e
  · exact ts e
  · exact edge (e ▸ c)

/-- **It does move the charge**, if there is room for one unit. -/
theorem gate_moves {B : ℕ} (h : 1 ≤ B) : gate B (false, 0) = (true, -1) ∧ gate B (true, -1) = (false, 0) := by
  constructor <;> (unfold gate; rw [ite_eq_left (by simp only [Fits, free, Bool.false_eq_true, ite_false, ite_true]; omega)]; rfl)

/-- **With more room it is the free hop**: for each state there is a bound from which on they agree. -/
theorem gate_free {B : ℕ} {s : Link} (h : |s.2| < B) : gate B s = free s := by
  have := abs_lt.1 h
  unfold gate
  refine ite_eq_left ?_
  obtain ⟨b, n⟩ := s
  cases b <;> simp only [Fits, free, Bool.false_eq_true, ite_false, ite_true] at this ⊢ <;> omega

/-! ## Two stores in place of one number -/

/-- The units at the two ends of the link. -/
def stores (B : ℕ) (n : ℤ) : ℤ × ℤ := (B + n, B - n)

/-- **A number from `-B` to `B` is the same as two stores with `2B` units together**, one at each end. -/
theorem stores_iff (B : ℕ) (n : ℤ) : (0 ≤ (stores B n).1 ∧ 0 ≤ (stores B n).2) ↔ -(B : ℤ) ≤ n ∧ n ≤ B := by simp only [stores]; omega

/-- A hop takes one unit along: out of the store it leaves and into the one it comes to. -/
theorem hop_takes_unit (B : ℕ) (n : ℤ) : stores B (free (false, n)).2 = ((stores B n).1 - 1, (stores B n).2 + 1) ∧ stores B (free (true, n)).2 = ((stores B n).1 + 1, (stores B n).2 - 1) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> simp [stores, free] <;> ring

/-! ## Any number of units -/

/-- **Gauss does not see a common shift of all numbers.** So the numbers of a link may also be halves of odd numbers, and Gauss still reads whole ones. -/
theorem shift_gauss {X : Type*} [AddCommGroup X] (d : Fin 3 → X) (c : ℤ) (n : Fin 3 → X → ℤ) : WholeRate.out d (fun j x => n j x + c) = WholeRate.out d n := by
  funext x; simp [WholeRate.out]

/-- The hop with `N` units on the link, `u` of them at the start. A charge takes one along, if there is one at its end. -/
def pass (N : ℕ) (s : Bool × ℕ) : Bool × ℕ := if s.1 then (if s.2 < N then (false, s.2 + 1) else s) else (if 0 < s.2 then (true, s.2 - 1) else s)

/-- With `2B` units it is `gate`. -/
theorem pass_is_gate (B : ℕ) (b : Bool) (u : ℕ) (h : u ≤ 2 * B) : gate B (b, (u : ℤ) - B) = ((pass (2 * B) (b, u)).1, ((pass (2 * B) (b, u)).2 : ℤ) - B) := by
  unfold gate pass
  cases b <;> simp only [Fits, free, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> simp <;> omega

/-- It is its own inverse for each `N`. -/
theorem pass_back {N : ℕ} {s : Bool × ℕ} (h : s.2 ≤ N) : pass N (pass N s) = s ∧ (pass N s).2 ≤ N := by
  obtain ⟨b, u⟩ := s
  dsimp only at h
  cases b
  · by_cases k : 0 < u
    · have : u - 1 < N := by omega
      simp only [pass, k, this, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, true_and]; omega
    · simp only [pass, k, Bool.false_eq_true, ite_false, true_and]; omega
  · by_cases k : u < N
    · simp only [pass, k, Nat.succ_pos, Bool.false_eq_true, ite_false, ite_true, Nat.add_sub_cancel, true_and]; omega
    · simp only [pass, k, ite_false, ite_true, true_and]; omega

/-- **One unit is enough to move a charge, and none is not.** With one unit the link has two states: the unit is at one end or at the other. The charge brings it along. -/
theorem one_unit : pass 1 (false, 1) = (true, 0) ∧ pass 1 (true, 0) = (false, 1) ∧ pass 1 (false, 0) = (false, 0) ∧ pass 1 (true, 1) = (true, 1) ∧ ∀ b, pass 0 (b, 0) = (b, 0) := by decide

end E8Action.FiniteLink
