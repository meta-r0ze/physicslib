import E8Transitions.Relative

/-!
# What a meeting does to two nodes

Two nodes take the steps `r` and `s` of the least cost, and meet. The sum of the steps is kept.

**They stay two.**
* `kept_overlap`, `kept_rate`: if two steps of the least cost come out, they overlap as much as before. So the relative step has the same norm
  in E8. Its direction can change. In space the same holds if ticks go in and come out (`Space.rate_kept`), but not for every forward
  message (`Space.rate_can_change`).
* `never_in_step`: so two nodes that are out of step never fall in step by themselves.
* `in_step_price`: if they do fall in step, a third message carries the difference away, and at least one more minimum is paid. A record is
  this event: `TickRecord.the_record`.

**They become one.**
* `fuse_iff`: two steps join into one message of the least cost exactly if they overlap by `-1`. This gives back one minimum. The one message
  then holds the ticks of both, and nothing is left to part.
* `spacetime_never_fuses`: two ticks in spacetime never overlap by `-1`.
* `fuse_needs_bridge`: if two ticks join, at least one of them is a step across both D₄s.

So two nodes that step in spacetime alone never join, and a meeting leaves their relative step as large as it was. This does not say that their
distance goes on growing: a turn can bring them back (`Space.swing_returns`). A step across both D₄s can join two nodes. To part them again
costs at least one minimum.

**Premises:** those of `Relative`. A meeting keeps the sum of the steps. Two nodes that join count as one.
**Not derived:** which nodes meet, and that nodes which can join do.
-/

noncomputable section
open Matrix
namespace E8Transitions.Meeting
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Substrate.Splitting E8Action.ClockRing E8Action.ClockAlignment

variable {A : Matrix (Fin 8) (Fin 8) ℤ} {r s c d u : Fin 8 → ℤ}

/-- **The overlap is kept.** -/
theorem kept_overlap (h : Hyp A) (hr : B A r r = 2) (hs : B A s s = 2) (hc : B A c c = 2) (hd : B A d d = 2)
    (sum : c + d = r + s) : B A c d = B A r s := by
  have a := Q_add h c d
  rw [sum, Q_add h] at a
  omega

/-- **They part as fast as before.** -/
theorem kept_rate (h : Hyp A) (hr : B A r r = 2) (hs : B A s s = 2) (hc : B A c c = 2) (hd : B A d d = 2)
    (sum : c + d = r + s) : B A (c - d) (c - d) = B A (r - s) (r - s) := by
  rw [Q_sub h, Q_sub h, kept_overlap h hr hs hc hd sum]; omega

/-- **Two nodes never fall in step by themselves.** -/
theorem never_in_step (h : Hyp A) (hr : B A r r = 2) (hs : B A s s = 2) (hc : B A c c = 2) (hd : B A d d = 2)
    (sum : c + d = r + s) (ne : r ≠ s) : c ≠ d := fun e => by
  have k := kept_rate h hr hs hc hd sum
  rw [e, sub_self] at k
  exact ne (sub_eq_zero.1 (Q_eq_zero h (k.symm.trans (by simp [B]))))

/-- **The price of falling in step.** Both take the step `c`, and `u` carries the rest away. -/
theorem in_step_price (h : Hyp A) (hr : B A r r = 2) (hs : B A s s = 2) (hc : c ≠ 0) (sum : c + c + u = r + s) (ne : r ≠ s) :
    B A r r + B A s s + 2 ≤ B A c c + B A c c + B A u u := by
  have lc := least h hc
  by_cases hu : u = 0
  · exfalso
    rw [hu, add_zero] at sum
    have a := Q_add h c c
    rw [sum, Q_add h] at a
    have b := Q_nonneg h (r - s)
    rw [Q_sub h] at b
    exact ne (sub_eq_zero.1 (Q_eq_zero h (by rw [Q_sub h]; omega)))
  · have lu := least h hu
    omega

/-- **When two join.** -/
theorem fuse_iff (h : Hyp A) (hr : B A r r = 2) (hs : B A s s = 2) :
    (B A (r + s) (r + s) = 2 ↔ B A r s = -1) ∧ (B A r s = -1 → B A (r + s) (r + s) + 2 = B A r r + B A s s) := by
  rw [Q_add h]; constructor
  · omega
  · omega

/-- **Nodes in spacetime alone never join.** -/
theorem spacetime_never_fuses : ∀ r ∈ RestTicks.spacetimeTicks, ∀ s ∈ RestTicks.spacetimeTicks, 0 ≤ pairing r s := by decide +kernel

/-- **Joining needs a step across both D₄s.** One of the two lies neither in spacetime alone nor in the internal D₄ alone. -/
theorem fuse_needs_bridge : ∀ r ∈ rootList, clockReading r = 1 → ∀ s ∈ rootList, clockReading s = 1 → pairing r s = -1 →
    (r ∉ spacetimeRoots ∧ r ∉ internalRoots) ∨ (s ∉ spacetimeRoots ∧ s ∉ internalRoots) := by decide +kernel

/-- There are ticks that can join. -/
theorem some_fuse : ∃ r ∈ rootList, clockReading r = 1 ∧ ∃ s ∈ rootList, clockReading s = 1 ∧ pairing r s = -1 := by decide +kernel

end E8Transitions.Meeting
