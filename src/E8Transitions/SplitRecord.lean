import E8Transitions.Split
import E8Action.Machine.NativeCarrierState

/-!
# What can record a split

A record of the way a message split has to depend on the way and has to leave the two ends as they are.

**The reference update cannot do it.** `only_moves`: it moves values between cells. The number of cells that hold a value never
changes, so it makes no second copy. (`E8Action.ReadoutGateBoundary` shows the same for gates that act on one register each.)

**A meeting can.** Let a third message `p` of the least cost meet both ends, and let each end act on it by the reflection of E8 in its
own address step. That is the root event of `E8Action.SubstrateReflection`, with the root taken from the message that is met.
* `meet_eq`: `p` loses its part along each end. Its cost does not change and the ends do not change.
* `odd_records`: if `p · x` is odd, `p` comes out different for each of the 7 ways. So it holds a full record.
* `one_way_each`: then for each outcome of `p` one split is left, up to interchanging the two ends. Unreachable outcomes have empty support.
* `record_price`: the step that `p` loses is one end of the split. So `p` gives off a copy of that end. This keeps the sum of the
  steps and costs exactly one minimum. The record is this copy.
* `meet_twice`: a second meeting restores the probe. This does not erase a separately emitted copy.
* `empty_records_nothing`: an empty site has no message, and a meeting leaves it empty. This tests the zero vector alone.

**Premise:** a message that meets the ends gives off a copy of the end it overlaps, and so is reflected in that step.
**A free meeting is not enough.** `E8Substrate.Threshold.narrow`, `right_angle`: if two minima meet and keep both the sum of the steps and
the cost, then nothing changes or the two join and split again.
-/

noncomputable section
open Matrix
namespace E8Transitions.SplitRecord
open E8Substrate E8Substrate.E8Unique E8Substrate.Splitting Split

/-- **The reference update makes no copy.** The number of cells that hold `d` stays the same. -/
theorem only_moves {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V] (o : X) (e : Equiv.Perm X)
    (s : E8Action.NativeCarrierState.Config X V) (d : V) (n : ℕ) :
    (∑ q, if (E8Action.NativeCarrierState.tick o e)^[n] s q = d then 1 else 0) = ∑ q, if s q = d then 1 else 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    exact E8Action.NativeCarrierState.conserved o e s fun v => if v = d then 1 else 0

variable {A : Matrix (Fin 8) (Fin 8) ℤ} {x a c p : Fin 8 → ℤ}

/-- A reflection done twice does nothing. -/
theorem flip_twice {r : Fin 8 → ℤ} (hr : B A r r = 2) (y : Fin 8 → ℤ) : flip A r (flip A r y) = y := by
  simp only [Splitting.flip, sub_eq_add_neg, B_add_left, B_neg_left, B_smul_left, hr]
  ext i; simp; ring

/-- `p` meets both ends. -/
def meet (A : Matrix (Fin 8) (Fin 8) ℤ) (a b p : Fin 8 → ℤ) : Fin 8 → ℤ := flip A a (flip A b p)

/-- The two ends of a free split are at right angles. -/
theorem ends (h : Hyp A) (hx : B A x x = 4) (ha : Half A x a) : B A a (x - a) = 0 := by
  obtain ⟨h1, h2⟩ := (half_iff h hx).1 ha
  rw [sub_eq_add_neg, B_add_right, B_neg_right, B_comm h a x]; omega

/-- Two reflections at right angles. -/
theorem flip_flip {a b : Fin 8 → ℤ} (e : B A b a = 0) (y : Fin 8 → ℤ) :
    flip A a (flip A b y) = y - B A y a • a - B A y b • b := by
  simp only [Splitting.flip, sub_eq_add_neg, B_add_left, B_neg_left, B_smul_left, e]
  ext i; simp; ring

theorem meet_eq (h : Hyp A) (hx : B A x x = 4) (ha : Half A x a) :
    meet A a (x - a) p = p - B A p a • a - B A p (x - a) • (x - a) :=
  flip_flip (by rw [B_comm h]; exact ends h hx ha) p

/-- The cost of `p` does not change. -/
theorem meet_cost (h : Hyp A) (ha : Half A x a) : B A (meet A a (x - a) p) (meet A a (x - a) p) = B A p p := by
  rw [meet, flip_keeps h ha.1, flip_keeps h ha.2]

/-- **A second meeting undoes it.** -/
theorem meet_twice (h : Hyp A) (hx : B A x x = 4) (ha : Half A x a) :
    meet A a (x - a) (meet A a (x - a) p) = p := by
  have e := ends h hx ha
  have comm (y) : flip A a (flip A (x - a) y) = flip A (x - a) (flip A a y) := by
    rw [flip_flip (by rw [B_comm h]; exact e), flip_flip e]; abel
  rw [meet, meet, ← comm, flip_twice ha.1, flip_twice ha.2]

/-- **An empty site records nothing.** -/
theorem empty_records_nothing (b : Fin 8 → ℤ) : meet A a b 0 = 0 := by simp [meet, Splitting.flip, B]

/-- Two messages of the least cost meet at `1`, `0` or `-1`, unless they are the same or opposite. -/
theorem small (h : Hyp A) (hp : B A p p = 2) (ha : B A a a = 2) (n1 : p ≠ a) (n2 : p ≠ -a) :
    -1 ≤ B A p a ∧ B A p a ≤ 1 := by
  have s := Q_sub h p a
  have t := Q_add h p a
  have hs := least h (sub_ne_zero.2 n1)
  have ht := least h (fun e => n2 (eq_neg_of_add_eq_zero_left e) : p + a ≠ 0)
  constructor <;> omega

/-- With `p · x = ±1`, exactly one end acts on `p`. -/
theorem one_end (h : Hyp A) (hx : B A x x = 4) (hp : B A p p = 2) (ha : Half A x a) {k : ℤ} (hk : k = 1 ∨ k = -1)
    (hpx : B A p x = k) :
    (B A p a = k ∧ B A p (x - a) = 0) ∨ (B A p a = 0 ∧ B A p (x - a) = k) := by
  obtain ⟨h1, h2⟩ := (half_iff h hx).1 ha
  obtain ⟨h3, h4⟩ := (half_iff h hx).1 ha.rest
  have s : B A p a + B A p (x - a) = k := by rw [← B_add_right, add_sub_cancel, hpx]
  have bound {c} (c1 : B A c c = 2) (c2 : B A x c = 2) := small h hp c1
    (fun e => by rw [e, B_comm h, c2] at hpx; omega) (fun e => by rw [e, B_neg_left, B_comm h, c2] at hpx; omega)
  have b1 := bound h1 h2
  have b2 := bound h3 h4
  omega

/-- **An odd message records the way.** If `p` comes out the same for two ways, they are the same split. -/
theorem odd_records (h : Hyp A) (hx : B A x x = 4) (hp : B A p p = 2) (odd : B A p x = 1 ∨ B A p x = -1)
    (ha : Half A x a) (hc : Half A x c) (same : meet A a (x - a) p = meet A c (x - c) p) : a = c ∨ a = x - c := by
  have k0 : B A p x ≠ 0 := by omega
  rw [meet_eq h hx ha, meet_eq h hx hc] at same
  have pull {u v : Fin 8 → ℤ} (e : B A p x • u = B A p x • v) : u = v := smul_right_injective _ k0 e
  rcases one_end h hx hp ha odd rfl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases one_end h hx hp hc odd rfl with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1, e2, e3, e4] at same <;>
    simp only [zero_smul, sub_zero, sub_right_inj] at same
  · exact .inl (pull same)
  · exact .inr (pull same)
  · exact .inr (by rw [← pull same, sub_sub_cancel])
  · exact .inl (sub_right_injective (pull same))

/-- **A record costs one minimum.** The step that `p` loses is one end of the split, or its opposite. So `p` comes apart into its new
step and a copy `g` of that end. The sum of the steps is kept, and the cost goes up by exactly one minimum. -/
theorem record_price (h : Hyp A) (hx : B A x x = 4) (hp : B A p p = 2) (odd : B A p x = 1 ∨ B A p x = -1) (ha : Half A x a) :
    ∃ g, (g = a ∨ g = x - a ∨ g = -a ∨ g = -(x - a)) ∧ meet A a (x - a) p + g = p ∧
      B A (meet A a (x - a) p) (meet A a (x - a) p) + B A g g = B A p p + 2 := by
  have c := meet_cost (p := p) h ha
  have m := meet_eq (p := p) h hx ha
  have qa := ha.1
  have qb := ha.2
  rcases one_end h hx hp ha odd rfl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases odd with k | k <;> rw [e1, e2, k] at m
  · exact ⟨a, by simp, by rw [m]; simp, by rw [c, qa]⟩
  · exact ⟨-a, by simp, by rw [m]; simp, by rw [c, Q_neg, qa]⟩
  · exact ⟨x - a, by simp, by rw [m]; simp, by rw [c, qb]⟩
  · exact ⟨-(x - a), by simp, by rw [m]; simp, by rw [c, Q_neg, qb]⟩

open Classical in
/-- **One split for each outcome.** Let `p` meet a free split with `p · x` odd. For each outcome `q` of `p`, one split is
left: the ends are at `c` and `x - c`, in either order. -/
theorem one_way_each (h : Hyp A) (hx : B A x x = 4) (hp : B A p p = 2) (odd : B A p x = 1 ∨ B A p x = -1)
    (ψ : (Fin 8 → ℤ) → ℂ) (q : Fin 8 → ℤ) :
    ∃ c, ∀ a b, (if meet A a (x - a) p = q then pair A x ψ a b else 0) ≠ 0 → (a = c ∧ b = x - c) ∨ (a = x - c ∧ b = c) := by
  by_cases w : ∃ c, Half A x c ∧ meet A c (x - c) p = q
  · obtain ⟨c, hc, hq⟩ := w
    refine ⟨c, fun a b hne => ?_⟩
    have m : meet A a (x - a) p = q := by by_contra n; simp [n] at hne
    have r : Half A x a ∧ b = x - a := by by_contra n; simp [pair, n] at hne
    rcases odd_records h hx hp odd r.1 hc (m.trans hq.symm) with e | e
    · exact .inl ⟨e, by rw [r.2, e]⟩
    · exact .inr ⟨e, by rw [r.2, e, sub_sub_cancel]⟩
  · refine ⟨0, fun a b hne => ?_⟩
    have m : meet A a (x - a) p = q := by by_contra n; simp [n] at hne
    have r : Half A x a ∧ b = x - a := by by_contra n; simp [pair, n] at hne
    exact absurd ⟨a, r.1, m⟩ w

end E8Transitions.SplitRecord
