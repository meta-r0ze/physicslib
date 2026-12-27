import E8Transitions.Birth
import E8Action.Machine.InBandRootReadout
import PersistenceMechanics.Turning

/-!
# To copy a value is not to make a node

**The root event copies.** `root_writes`: the reflection of E8 in one root, on an address with the coordinates `(a, 0, 0)` at the places `0, 3, 2`, gives `(a, 0, a)`. It is the event of the machine (`E8Action.SubstrateReflection.reflect`), it costs nothing (`root_free`), and on odd and even it does
what `ParityReadoutCircuit.prepared_read` does with six gates (`matched_root_update` there).

**But the three wires are three coordinates of one address.** Before and after there is one address, with one norm. So this moves information inside one node. `Birth.native_cannot_copy` is about cells that hold values, one for each carrier. There the same reflection exchanges cells. Both are true.

**Across two addresses it cannot be free.** `copy_has_price`: an update that keeps the sum of the norms does not take `(x, 0)` to `(x, x)`, unless `x = 0`. So a second address that is not empty has to be paid for, at least one minimum (`Birth.birth_price`).

**The three-leg vertex.** `E8Substrate.Arity.vertex` exchanges `000` and `111`. `vertex_alone`: alone it does not copy. With flips and an exchange it does (`ParityReadoutCircuit`). It shows that an update with three legs that interact exists. That E8 executes it on three separate nodes is not derived.

**Does PM ask for a kept sum of steps?** `more_nodes_obey`: no. There is an update that obeys the three requirements and has one node more at each tick. Conservation says that two histories do not merge. It does not fix the number of nodes or the sum of their ticks. So `Birth.number_kept` rests on the premise of `Meeting`, that the sum is kept,
and that premise is about nodes that meet. For a birth it is not derived.

| Quantity | Kept by |
| --- | --- |
| Which history this is | Conservation |
| Elapsed ticks of one node | its own forward ticks, one for each |
| Sum of the ticks of all nodes at one tick | the premise of a meeting. With `N` nodes it is `N`. It is not a time |

**Does a new node need the Map of the old one?**
* The form of E8 is fixed by the requirements with no free bit (`E8Substrate.Vacuum.geometric_selects_e8`). So nothing about it has to be copied.
* `known_setup`: a value that is the same for all can be put into a blank cell with no copy. No cell reads two.
* What differs from node to node is its address, its step and its reference. The first two are the relation to the old node. Only a reference that is not fixed in advance has to be handed over.

| Part | What it asks | Status |
| --- | --- | --- |
| Provision | a new address, one minimum | who pays is open |
| Activation | a forward tick of its own | a stored tick (`Birth.rest_splits`), or a birth that does not keep the sum. Not derived |
| Setup of what is common | `known_setup` | possible with changes of single cells |
| Copy of what is not common | a cell that reads two, across two nodes | open |
| Independent persistence | its own relation to a reference | not built |

**Growth does not need any of it.** Distance and volume grow with a fixed number of nodes (`Volume.volume_law`).
-/

noncomputable section
open Matrix
namespace E8Transitions.Reproduction
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Action.ClockRing PersistenceMechanics

/-- **The root event writes** coordinate `0` into the blank coordinate `2`. -/
theorem root_writes (z : V) (h3 : z 3 = 0) (h2 : z 2 = 0) : E8Action.SubstrateReflection.reflect z 2 = z 0 ∧ ∀ i, i ≠ 2 → E8Action.SubstrateReflection.reflect z i = z i := by
  rw [E8Action.SubstrateReflection.reflect_coordinates]
  exact ⟨by simp [h3, h2], fun i hi => by simp [hi]⟩

theorem root_free (z : V) : pairing (E8Action.SubstrateReflection.reflect z) (E8Action.SubstrateReflection.reflect z) = pairing z z := E8Action.SubstrateReflection.preserves_norm z

/-- **A copy on a second address has a price.** -/
theorem copy_has_price (f : V × V → V × V) (keep : ∀ p, pairing (f p).1 (f p).1 + pairing (f p).2 (f p).2 = pairing p.1 p.1 + pairing p.2 p.2) {x : V} (h : f (x, 0) = (x, x)) : x = 0 := by
  by_contra c
  have k := keep (x, 0)
  rw [h] at k
  have l := Splitting.least hyp_gram c
  have z : pairing (0 : V) 0 = 0 := by simp [pairing]
  change 2 ≤ pairing x x at l
  simp only [z] at k
  omega

theorem vertex_alone : ¬ ∀ a : Bool, Arity.vertex (a, false, false) = (a, false, a) := by decide

/-- **PM allows more nodes at each tick.** The first number is the number of nodes. -/
theorem more_nodes_obey : ∃ r : Requirements.PMRequirements (ℕ × Bool), ∀ n, r.step (n, true) = (n + 1, true) :=
  ⟨Turning.requirements (g := Nat.succ) Nat.succ_injective (fun n => (n : ℝ)) fun c => (Set.finite_le_nat ⌊c⌋₊).subset fun _ hn => Nat.le_floor hn, fun n => Turning.turn_forward _ n⟩

/-- **What is common needs no copy.** A blank cell `q` gets the value `r`, and all others stay. -/
theorem known_setup {X A : Type*} [DecidableEq X] [DecidableEq A] (q : X) (b r : A) :
    ∃ step : (X → A) → X → A, Replication.Routed step ∧ Function.Bijective step ∧ ∀ s, s q = b → step s q = r ∧ ∀ p, p ≠ q → step s p = s p := by
  let g : X → Equiv.Perm A := fun x => if x = q then Equiv.swap b r else 1
  refine ⟨fun s x => g x (s x), ⟨1, fun x => g x, fun _ _ => rfl⟩, ?_, fun s h => ⟨by simp [g, h], fun p hp => by simp [g, hp]⟩⟩
  exact (Equiv.piCongrRight g).bijective

end E8Transitions.Reproduction
