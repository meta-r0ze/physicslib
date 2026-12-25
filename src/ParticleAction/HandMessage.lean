import ParticleAction.EndSpin

/-!
# What holds the message between the hands?

`EndSpin.bridge`: all matter changes hand by one internal message, `h` or `−h`. Can the vacuum hold it for nothing, or does it cancel?

**It is never alone.** `sixteen`: 16 roots of E8 carry `h` or `−h`, eight each. `no_bare`: each of them also has a unit of place or of rest. So a place cannot hold `h` by itself, and what holds it costs one minimum.

**One of them takes no tick and no place.** `free_of_time`: of the 16 only `cu` and `−cu` have the clock reading zero, and they do not move. `cu` is one of the two vectors of the clock plane (`E8Substrate.ClockPlane`), and it is the hidden label of a tick (`E8Transitions.Still.hidden_iff`: two ticks with one place differ by nothing or by `±cu`). **So the label that the repo has known since `Still` is the change of hand.** `label_is_hand`: `cu` is half of a unit of rest less half of `h`.

**It cancels in two steps.** Let `up` be the other root with a unit of rest and with `h`. `two_make_rest`: `cu + up` is one unit of rest, with no `h` left. It counts two ticks, and it does not move.
* `jump_up`, `jump_down`: a pair of light is a carrier of one hand and the empty line of the other hand of the same particle. Jumps to the left use `up` for the up kind and `cu` for the down kind. Jumps to the right use them the other way round.
* So a pair that changes its hand at each step uses `up` and `cu` in turn. **After two steps the `h` is gone, and what is left is two ticks of rest.** The mixing of light changes the hand at each step (`E8Transitions.LinkMeeting.other_hand` for a message of its own), and it takes two ticks. So light needs no store of `h` in the vacuum.

**A mass uses ticks.** `six_ticks`: the six ticks that go along an axis with an internal part all carry `h`. `mass_step`: such a tick takes a forward carrier of one hand to a forward carrier of the other hand of the same particle: to the left for the up kind, to the right for the down kind. So for matter that stays in one direction of time the change of hand is a tick by itself, and the way back is that tick reversed.

| Change of hand | By | Ticks | Goes |
| --- | --- | --- | --- |
| Carrier and empty line (light) | `cu`, `up` in turn | 0 and 2 | Stays |
| Carrier to carrier (mass) | One of six ticks | 1, and 1 back | One hop along an axis |

**Not derived:** that light changes hand at each step, and the rate at which a mass uses its ticks.
-/

noncomputable section
open Matrix Finset
namespace ParticleAction.HandMessage
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment ChannelPlacement DarkStep MatterStep EndSpin E8Transitions E8Transitions.Space E8Transitions.TickSpeeds E8Transitions.TickCount

/-- The root carries `z h` inside, with `z = 1` or `−1`. `h` is twice the message, as `channelE8` is. -/
def Holds (z : ℤ) (a : V) : Prop := ∀ d ∈ internalRoots, 2 * pairing a d = z * pairing h d
instance (z : ℤ) (a : V) : Decidable (Holds z a) := inferInstanceAs (Decidable (∀ d ∈ internalRoots, _))

/-- The root with a unit of rest and with `h`. -/
def up : V := ![1, 1, 2, 2, 1, 0, 0, 0]

theorem sixteen : (rootList.filter fun a => Holds 1 a).length = 8 ∧ (rootList.filter fun a => Holds (-1) a).length = 8 := by decide +kernel

/-- **`h` is never alone.** -/
theorem no_bare : ∀ a ∈ rootList, Holds 1 a ∨ Holds (-1) a → place a ≠ 0 ∨ pairing a RestTicks.rest ≠ 0 := by decide +kernel

/-- **Only the label of the clock holds it with no tick.** -/
theorem free_of_time : ∀ a ∈ rootList, Holds 1 a ∨ Holds (-1) a → (clockReading a = 0 ↔ a = ClockPlane.cu ∨ a = -ClockPlane.cu) := by decide +kernel

/-- **The label is the change of hand.** -/
theorem label_is_hand : (2 : ℤ) • ClockPlane.cu = RestTicks.rest - h ∧ (2 : ℤ) • up = RestTicks.rest + h ∧ Holds (-1) ClockPlane.cu ∧ Holds 1 up ∧ up ∈ rootList := by decide +kernel

/-- **Two changes make rest**, with no `h` left. -/
theorem two_make_rest : ClockPlane.cu + up = RestTicks.rest ∧ pairing ClockPlane.cu count = 0 ∧ pairing up count = 2 ∧ pairing ClockPlane.cu up = 0 ∧ place ClockPlane.cu = 0 ∧ place up = 0 := by decide +kernel

/-- The root of a jump, by the kind of the particle: to the left hand. To the right hand the two kinds change places. -/
def jump (k : Fin 2) : V := if k = 0 then up else ClockPlane.cu

/-- **To the left**: from a line of the right hand that goes back to a line of the left hand that goes forward, at the same corner. -/
theorem jump_up : ∀ p, ∀ a ∈ steps (left p), pairing a RestTicks.rest = 1 → a - jump (kind p) ∈ steps (right p) ∧ place (a - jump (kind p)) = place a ∧ pairing (a - jump (kind p)) RestTicks.rest = -1 := by decide +kernel

/-- **To the right**, with the other root. -/
theorem jump_down : ∀ p, ∀ a ∈ steps (right p), pairing a RestTicks.rest = 1 → a - jump (1 - kind p) ∈ steps (left p) ∧ place (a - jump (1 - kind p)) = place a ∧ pairing (a - jump (1 - kind p)) RestTicks.rest = -1 := by decide +kernel

/-- The ticks that carry `h`. -/
def handTicks : List V := ticks.filter fun t => Holds 1 t ∨ Holds (-1) t

theorem six_ticks : handTicks.length = 6 ∧ ∀ t ∈ handTicks, Holds 1 t ∧ place t ⬝ᵥ place t = 4 ∧ pairing t RestTicks.rest = 0 := by decide +kernel

/-- **A tick changes the hand of a carrier.** To the left for the up kind, to the right for the down kind. There are three such ticks for each step. -/
theorem mass_step : ∀ p, ∀ a ∈ steps (if kind p = 0 then right p else left p), pairing a RestTicks.rest = 1 →
    (handTicks.filter fun t => pairing a t = -1).length = 3 ∧ ∀ t ∈ handTicks, pairing a t = -1 → a + t ∈ steps (if kind p = 0 then left p else right p) ∧ pairing (a + t) RestTicks.rest = 1 := by decide +kernel

end ParticleAction.HandMessage
