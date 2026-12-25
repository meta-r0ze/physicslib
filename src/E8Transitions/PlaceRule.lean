import E8Transitions.LinkPillars

/-!
# What a place does with the messages that meet in it

A link is a wire (`LinkPillars`). A place is where wires meet. A message is a direction `r` and a link `m` across it, and 24 of them can be in one place (`words`). Which rules does a place need?

**Map: a place must tell its messages apart.**
* `reversed`: for each message there is one with the same `m` that goes the opposite way. So **a place that knows only the sum of `m` could reverse a message and leave no trace.** Two states would merge, and Conservation forbids this.
* `label`: `m` and `r × m` together are different for all 24. So the second total tells the two ways apart. These are the electric and the magnetic part. This is the reason to keep the second total, and it was put in by hand in `LinkMeeting`.

**Closure: why `r × m` and not another reading.** The symmetric part `rᵢ mⱼ + rⱼ mᵢ` also changes sign with the way and with the end. `no_diagonal`: its diagonal is zero for each message along the three axes of the lattice. `diagonal_turned`: along a direction between two axes it is not. So a place that keeps it prefers the axes. `r × m` is a vector and prefers nothing.

**Toll.** `opposite_pair`: two messages with the same `r` and opposite `m` have both totals zero. Without a price such pairs come from nothing. Each message costs one minimum as a tick, so the number is kept in each meeting of equal cost.

**Governor: pass or turn.** Two messages that meet can go on, and in two cases there is another outcome with the same two totals and the same number:
* `crossing`: a left one and a right one cross at a right angle. Then both turn back, each with the direction of the other.
* `head_on`: they meet head-on. Then they leave head-on along another axis.

`same_price`: both outcomes cost the same. **So neither a budget nor the totals choose between pass and turn.** If they always pass, each message keeps its direction for ever, and the count for each axis is kept too, so the lattice axes show. Closure asks that some meetings turn. It does not say how many.

**It does not matter how many.** `moments`: the sums over the 24 messages of the products of `r`, `m` and `r × m`. The two totals `E` and `B` have equal weight in all directions, the flow of `E` is given by `B` and that of `B` by `E`, each through the sign of an orientation, and nothing else. For long waves this is the form of Maxwell's equations with the speed `√(128/64 · 128/256) = 1` in units of half a hop for each two ticks: **a quarter of a hop for each tick, in all directions**, half of the speed of a message by itself. Numerical (`tools/place_meetings.py`): this holds if only crossings turn, if only head-on meetings turn, or both.

**What this needs.** Messages that meet. One message in an empty place goes straight on. So a wave of this kind is a wave in a vacuum that holds messages, or the amplitudes of one message mix. Neither is derived.

**The six pillars of a place.** Map, Protocol (the sign of a reading, from the link), Toll and Margin (all labels differ) have a mechanism here. Governor has the two outcomes and no rule for how often. **Capacity is not found:** a limit of one message for each word changes nothing in the kept totals (numerical).
-/

noncomputable section
open Matrix
namespace E8Transitions.PlaceRule
open E8Substrate E8Substrate.Lattices E8Action.ClockRing TickSpeeds Space LinkMessage

/-- The messages of a place: a direction and a link across it. -/
def words : List (V × V) := lights.flatMap fun r => (messages r).map fun m => (r, m)

/-- The electric part of a message, and the magnetic part. -/
def el (w : V × V) : Fin 3 → ℤ := place w.2
def mag (w : V × V) : Fin 3 → ℤ := crossProduct (place w.1) (place w.2)

theorem count : words.length = 24 := by decide +kernel

/-! ## Map -/

/-- **The electric part does not tell the way.** -/
theorem reversed : ∀ w ∈ words, ∃ u ∈ words, u ≠ w ∧ el u = el w ∧ place u.1 = -place w.1 := by decide +kernel

/-- **Both parts tell all messages apart.** -/
theorem label : ∀ w ∈ words, ∀ u ∈ words, el u = el w → mag u = mag w → u = w := by decide +kernel

/-! ## Closure -/

/-- The symmetric part, read along `n`. -/
def sym (w : V × V) (n : Fin 3 → ℤ) : ℤ := 2 * (place w.1 ⬝ᵥ n) * (place w.2 ⬝ᵥ n)

theorem no_diagonal : ∀ w ∈ words, ∀ i : Fin 3, sym w (Pi.single i 1) = 0 := by decide +kernel

theorem diagonal_turned : ∃ w ∈ words, sym w ![1, 1, 0] ≠ 0 := by decide +kernel

/-! ## Toll -/

theorem opposite_pair : ∀ w ∈ words, ∃ u ∈ words, u.1 = w.1 ∧ el w + el u = 0 ∧ mag w + mag u = 0 := by decide +kernel

/-! ## Governor -/

/-- Two pairs of messages with the same two totals. -/
def Same (w u w' u' : V × V) : Prop := el w' + el u' = el w + el u ∧ mag w' + mag u' = mag w + mag u
instance (w u w' u' : V × V) : Decidable (Same w u w' u') := inferInstanceAs (Decidable (_ ∧ _))

/-- **A left and a right message that cross can both turn back**, each with the direction of the other. -/
theorem crossing : ∀ w ∈ words, ∀ u ∈ words, place w.1 ⬝ᵥ place u.1 = 0 → el w ⬝ᵥ el u = -4 → LinkMeeting.hand u.1 u.2 = -LinkMeeting.hand w.1 w.2 →
    ∃ w' ∈ words, place w'.1 = -place u.1 ∧ ∃ u' ∈ words, place u'.1 = -place w.1 ∧ Same w u w' u' := by decide +kernel

/-- **Two messages that meet head-on can leave along another axis.** -/
theorem head_on : ∀ w ∈ words, ∀ u ∈ words, place u.1 = -place w.1 → el w ⬝ᵥ el u = 0 →
    ∃ w' ∈ words, place w'.1 ⬝ᵥ place w.1 = 0 ∧ ∃ u' ∈ words, place u'.1 = -place w'.1 ∧ Same w u w' u' := by decide +kernel

/-- **The price does not choose.** -/
theorem same_price : ∀ w ∈ words, pairing w.1 w.1 = 2 ∧ pairing w.2 w.2 = 2 := by decide +kernel

/-! ## The flow of the two totals -/

/-- The sign of an orientation. -/
def eps3 (i j k : Fin 3) : ℤ := (Pi.single i (1 : ℤ) : Fin 3 → ℤ) ⬝ᵥ crossProduct (Pi.single j 1) (Pi.single k 1)

/-- **The sums that make the equations of light.** Equal weight in all directions, and each total flows through the other. -/
theorem moments : (∀ i j, (words.map fun w => el w i * el w j).sum = if i = j then 64 else 0) ∧ (∀ i j, (words.map fun w => mag w i * mag w j).sum = if i = j then 256 else 0) ∧
    (∀ i j, (words.map fun w => el w i * mag w j).sum = 0) ∧ (∀ i j k, (words.map fun w => place w.1 i * el w j * mag w k).sum = 128 * eps3 i j k) ∧
    (∀ i j k, (words.map fun w => place w.1 i * el w j * el w k).sum = 0) ∧ ∀ i j k, (words.map fun w => place w.1 i * mag w j * mag w k).sum = 0 := by decide +kernel

end E8Transitions.PlaceRule
