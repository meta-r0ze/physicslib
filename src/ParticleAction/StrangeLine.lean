import ParticleAction.MassHop

/-!
# What the strange quark can do in one refresh

The strange quark hops between its left and its right packets, as each massive quark (`MassHop`). A step here is one hop to the right and one back, with a forward clock. The muon has the same link.

**It has two kinds of packet**, four of each (`kinds`). They have opposite parts along the axis of time.

| Kind | Part along time | Long branches | Branch along time | Branches along space |
| --- | --- | --- | --- | --- |
| A | `−` | one | long, `43` ticks | close, `1` tick |
| B | `+` | three | closes, `0` ticks | long, `42` ticks |

**Where a step leads** (`steps`):

| From, to | Ticks |
| --- | --- |
| A to A | `43` |
| A to B | `1` or `44` |
| B to A | `42` |
| B to B | `0` or `43` |

* `short_leaves`: **each short step from A ends at B.** So "closes" in `MassHop.closing_pattern` says that a left packet is reached, and not the same one.
* `round`: **from A to B and back takes `43` ticks at least, and `43` is reached.** This is one refresh. So s can go through both parts of time in one refresh, and not in less.
* `one_time_each`: no packet closes on both time directions.

**What it means for the cover.** `HadronAction.HadronForm.cover` says that a part that moves covers both orientations of time. This was a definition. For s both can be visited in one refresh. No single packet has both.
**It is not forced.** A packet of kind B can stay, with a silent hop and the same hop back. All such ways take the same ticks in all (`QuarkRoutine.least`). So that a moving s covers both is a reading still.

**What it does not give.** The two parts share one refresh, `1 + 42`. They are not two refreshes. So this gives no reason to pay the line of s, `D Δ`, twice. `QuarkRoutine.strange_least` gives `D Δ` once for all eight packets together.
-/

namespace ParticleAction.StrangeLine
open MassHop E8Action.ClockRing E8Action.ClockAlignment ParticleSubstrate.ClockSymmetry E8Constants.PacketGaugeActions

/-- The left packets of s. -/
abbrev lefts (c : Fin 3) : List V := packets 0 (.inl (c, 1))

/-- The part along the axis of time, in the chart. -/
def time (p : V) : ℤ := chart p 0

/-- **Two kinds.** One long branch and the part `−1`, or three and the part `1`. -/
theorem kinds : ∀ c : Fin 3, ((lefts c).map fun p => (time p, longBranchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) p)).Perm
    [(-1, 1), (-1, 1), (-1, 1), (-1, 1), (1, 3), (1, 3), (1, 3), (1, 3)] := by decide +kernel

/-- The ticks of a step: `r` to the right and `r'` back. -/
def ticks (r r' : V) : ℕ := (clockReading r).val + (-clockReading r').val

/-- **Where each step leads, and how long it takes.** -/
theorem steps : ∀ c : Fin 3, ∀ p ∈ lefts c, ∀ r ∈ branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) p, ∀ r' ∈ linkRoots 0 (.inl (c, 1)) (.inr (.inl (c, 1))), p + r - r' ∈ lefts c →
    (time p, time (p + r - r'), ticks r r') ∈ [((-1 : ℤ), (-1 : ℤ), 43), (-1, 1, 1), (-1, 1, 44), (1, -1, 42), (1, 1, 0), (1, 1, 43)] := by decide +kernel

/-- A step of s from `p` to `q` that takes `n` ticks. -/
def Step (c : Fin 3) (p q : V) (n : ℕ) : Prop :=
  p ∈ lefts c ∧ q ∈ lefts c ∧ ∃ r ∈ branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) p, ∃ r' ∈ linkRoots 0 (.inl (c, 1)) (.inr (.inl (c, 1))), q = p + r - r' ∧ n = ticks r r'

theorem Step.row {c : Fin 3} {p q : V} {n : ℕ} (h : Step c p q n) : (time p, time q, n) ∈ [((-1 : ℤ), (-1 : ℤ), 43), (-1, 1, 1), (-1, 1, 44), (1, -1, 42), (1, 1, 0), (1, 1, 43)] := by
  obtain ⟨hp, hq, r, hr, r', hr', rfl, rfl⟩ := h
  exact steps c p hp r hr r' hr' hq

/-- **A short step from A ends at B.** -/
theorem short_leaves {c : Fin 3} {p q : V} {n : ℕ} (h : Step c p q n) (a : time p = -1) (short : n < 42) : time q = 1 ∧ n = 1 := by
  have := h.row
  rw [a] at this
  norm_num at this
  rcases this with ⟨_, h⟩ | ⟨h, k⟩ | ⟨_, h⟩ <;> omega

/-- **From A to B and back takes one refresh at least.** -/
theorem round {c : Fin 3} {p q s : V} {m n : ℕ} (h : Step c p q m) (g : Step c q s n) (a : time p = -1) (b : time q = 1) (d : time s = -1) : 43 ≤ m + n := by
  have x := h.row
  have y := g.row
  rw [a, b] at x
  rw [b, d] at y
  norm_num at x y
  omega

/-- **And one refresh is reached**, back to the same packet. -/
theorem round_reached : ∀ c : Fin 3, ∃ p ∈ lefts c, time p = -1 ∧ ∃ r ∈ branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) p, ∃ r' ∈ linkRoots 0 (.inl (c, 1)) (.inr (.inl (c, 1))),
    p + r - r' ∈ lefts c ∧ time (p + r - r') = 1 ∧ ticks r r' = 1 ∧
      ∃ t ∈ branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) (p + r - r'), ∃ t' ∈ linkRoots 0 (.inl (c, 1)) (.inr (.inl (c, 1))), p + r - r' + t - t' = p ∧ ticks t t' = 42 := by decide +kernel

/-- **No packet closes on both directions of time.** In A no closing branch runs along time, and in B just one. -/
theorem one_time_each : ∀ c : Fin 3, ((lefts c).map fun p => (time p, ((branchesC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) p).filter fun r =>
    decide (bestReturnC 0 (.inl (c, 1)) (.inr (.inl (c, 1))) p r < 42) && (decide (direction r = some 0) || decide (direction r = some 1))).length)).Perm
    [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (1, 1), (1, 1), (1, 1), (1, 1)] := by decide +kernel

end ParticleAction.StrangeLine
