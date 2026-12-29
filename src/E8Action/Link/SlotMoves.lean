import E8Action.Link.UnitStock
import E8Action.Machine.NativeCarrierState

/-!
# Which moves of units can routing do?

`UnitStock` needs three acts: a unit goes to the other end of its link, a square turns, and a charge hops if there is a unit. A machine of E8 as in `NativeCarrierState` has slots at each place, one for each carrier label, that are full or empty. Its tick is a routing: it moves the contents of slots and never looks at them. **Is that enough?**

| Act | By routing? | Why |
| --- | --- | --- |
| A unit goes to the other end | Yes: exchange two slots | `routing`. It still needs someone who chooses the link |
| All links of the world turn at once | Yes: go one hop, then take the opposite label | `stream_turn` |
| Each carrier goes its own way and keeps its label | It breaks the share: a link can then hold two units or none | `stream_breaks` |
| **A square turns if it goes round** | **No** | `square_not_even` |
| **A charge that is a thing of its own hops if a unit is there** | **No** | `carried_not_even` |

**The proof.** `Even`: a rule keeps the sum up to two of any three states. `routing` and `tick_even`: each routing does. `two_even`: **so does each rule that acts on two slots and loses nothing**, and so does each chain of them (`Even.comp`). The two acts do not. So they need a rule that looks at three slots or more at once.

**What this does not say.** It is about slots that are full or empty and rules that take one such state to one such state. With amplitudes a chain of rules for two slots can do more. A meeting (`E8Transitions.Meeting`) acts on steps of the lattice and not on such slots.
-/

namespace E8Action.SlotMoves
open JointStep PortRegister

/-! ## Moves that read no more than two slots -/

/-- The rule keeps sums of three states, slot by slot and up to two. -/
def Even {ι κ : Type*} (f : (ι → Bool) → κ → Bool) : Prop := ∀ a b c, f (fun i => a i ^^ b i ^^ c i) = fun k => f a k ^^ f b k ^^ f c k

theorem Even.comp {ι κ μ : Type*} {f : (ι → Bool) → κ → Bool} {g : (κ → Bool) → μ → Bool} (hg : Even g) (hf : Even f) : Even (g ∘ f) := fun a b c => by
  simp only [Function.comp_apply, hf a b c, hg (f a) (f b) (f c)]

/-- **Each routing of slots is of this kind.** -/
theorem routing {ι κ : Type*} (e : κ → ι) : Even fun s : ι → Bool => s ∘ e := fun _ _ _ => rfl

/-- So is the tick of the native carriers. -/
theorem tick_even {X : Type*} [Fintype X] [DecidableEq X] (o : X) (e : Equiv.Perm X) : Even (NativeCarrierState.tick (A := Bool) o e) := routing _

/-- Use a rule for two slots on the slots `p` and `q`, and leave the rest. -/
def onTwo {ι : Type*} [DecidableEq ι] (g : Bool × Bool → Bool × Bool) (p q : ι) (s : ι → Bool) : ι → Bool := fun i => if i = p then (g (s p, s q)).1 else if i = q then (g (s p, s q)).2 else s i

/-- **Each rule for two slots that loses nothing is of this kind too.** -/
theorem two_even {ι : Type*} [DecidableEq ι] (g : Equiv.Perm (Bool × Bool)) (p q : ι) : Even (onTwo g p q) := by
  have key : ∀ g : Equiv.Perm (Bool × Bool), ∀ a b c : Bool × Bool, g (a.1 ^^ b.1 ^^ c.1, a.2 ^^ b.2 ^^ c.2) = ((g a).1 ^^ (g b).1 ^^ (g c).1, (g a).2 ^^ (g b).2 ^^ (g c).2) := by decide +kernel
  intro a b c
  funext i
  have := key g (a p, a q) (b p, b q) (c p, c q)
  simp only [onTwo]
  split_ifs
  · exact congrArg Prod.fst this
  · exact congrArg Prod.snd this
  · rfl

/-! ## The square and the charge -/

/-- The turn of a square on its four links, each with one unit: `true` if the unit is behind. -/
def square (s : Fin 4 → Bool) : Fin 4 → Bool := if (∀ i, s i = true) ∨ ∀ i, s i = false then fun i => !s i else s

theorem square_back : ∀ s, square (square s) = s := by decide

/-- **The turn of a square is not of this kind.** So no routing of slots, and no chain of rules for two slots, does it. -/
theorem square_not_even : ¬Even square := fun h => absurd (congrFun (h (fun _ => true) (fun i => i = 0) (fun i => i = 1)) 2) (by decide)

/-- A charge that is a thing of its own, and one unit: slots `0` and `1` are the charge at the two ends, and slot `2` says that the unit is at the start. -/
def carried (s : Fin 3 → Bool) : Fin 3 → Bool := if s = ![true, false, true] then ![false, true, false] else if s = ![false, true, false] then ![true, false, true] else s

/-- **Nor is the hop of a charge that is kept next to the unit.** It has to look if the unit is there. -/
theorem carried_not_even : (∀ s, carried (carried s) = s) ∧ ¬Even carried :=
  ⟨by decide, fun h => absurd (congrFun (h ![true, false, true] ![true, false, false] ![false, false, true]) 0) (by decide)⟩

/-! ## The slots at the two ends of the links -/

variable {X : Type*} [AddCommGroup X] (d : Fin 3 → X)

/-- Slots at each place, one for each way. On each link just one of the two ends is full. -/
def Shared (s : X × Way → Bool) : Prop := ∀ x a, s (x + hop d a, JointStep.flip a) = !s (x, a)

/-- Each full slot goes one hop its own way and keeps its label. Written as a lookup. -/
def stream (s : X × Way → Bool) : X × Way → Bool := fun p => s (p.1 - hop d p.2, p.2)

/-- Each label becomes its opposite, at its place. -/
def turn (s : X × Way → Bool) : X × Way → Bool := fun p => s (p.1, JointStep.flip p.2)

/-- **To go the own way with the own label breaks the share of the links.** -/
theorem stream_breaks : ∃ s : ZMod 4 × Way → Bool, Shared (fun _ => 1) s ∧ ¬Shared (fun _ => 1) (stream (fun _ => 1) s) := by
  refine ⟨fun p => if p.2.2 then p.1 = 0 else p.1 ≠ 1, ?_, ?_⟩ <;> (unfold Shared; decide +kernel)

/-- **Go and then turn.** This keeps the share. It turns all links of the world at once, so each surplus changes its sign. -/
theorem stream_turn {s : X × Way → Bool} (h : Shared d s) : turn (stream d s) = (fun p => !s p) ∧ Shared d (turn (stream d s)) := by
  have e : turn (stream d s) = fun p => !s p := by
    funext ⟨x, a⟩
    simp only [turn, stream, hop_flip, sub_neg_eq_add]
    exact h x a
  exact ⟨e, by rw [e]; intro x a; simp only [h x a]⟩

end E8Action.SlotMoves
