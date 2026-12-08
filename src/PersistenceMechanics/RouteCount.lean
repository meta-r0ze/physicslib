import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Counting the events on a route inside one event

Toll counts transitions: each transition is one event of toll `c₀` (`EventCount`). An event `e` and
its conjugate `ē` (the same change run backward) are distinct transitions. A route inside one
event is a word of changes, each from `e` (`true`) or from `ē` (`false`); its operator is the
ordered product of the event's change `fwd` and the conjugate's change `rev`.

* `eventCount`: the route counts the event once, plus one conjugate event per backward change.
* `one_event_iff`: a route is inside one counted event exactly when it has no backward change.
* `one_event_route`: then its operator is `fwd ^ length`; at second order, `fwd * fwd`
  (`one_event_second_order`).

So inside one counted event, any amplitude the conjugate event carries enters only through what
unitarity forces (the depletion of the source), never as a backward change on a route. Substrate
independent: `fwd` and `rev` are any elements of a monoid.
-/

namespace PersistenceMechanics.RouteCount

/-- A route: each step from the event (`true`) or its conjugate (`false`). -/
abbrev Route := List Bool

/-- **Toll's count of a route**: the event once, plus one conjugate event per backward change. -/
def eventCount (r : Route) : ℕ := 1 + r.count false

/-- **A route is inside one event exactly when it has no backward change.** -/
theorem one_event_iff (r : Route) : eventCount r = 1 ↔ ∀ b ∈ r, b = true := by
  unfold eventCount
  constructor
  · intro h b hb
    cases b
    · have := List.count_pos_iff.2 hb
      omega
    · rfl
  · intro h
    have : r.count false = 0 := List.count_eq_zero.2 (fun hf => by simpa using h false hf)
    omega

variable {M : Type*} [Monoid M]

/-- The operator of a route: the ordered product of the steps. -/
def routeOp (fwd rev : M) (r : Route) : M := (r.map fun b => if b then fwd else rev).prod

/-- **A one-event route is a power of the event's change.** -/
theorem one_event_route (fwd rev : M) (r : Route) (h : eventCount r = 1) :
    routeOp fwd rev r = fwd ^ r.length := by
  have hall := (one_event_iff r).1 h
  have hmap : r.map (fun b => if b then fwd else rev) = List.replicate r.length fwd := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    simp [hall b hb]
  unfold routeOp
  rw [hmap, List.prod_replicate]

/-- **At second order one event has the single route `fwd * fwd`.** -/
theorem one_event_second_order (fwd rev : M) (r : Route) (hl : r.length = 2)
    (h : eventCount r = 1) : routeOp fwd rev r = fwd * fwd := by
  rw [one_event_route fwd rev r h, hl, pow_two]

end PersistenceMechanics.RouteCount
