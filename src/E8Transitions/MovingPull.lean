import E8Transitions.Neighbours
import E8Transitions.OneLaw

/-!
# How a node that moves pulls

`OneLaw` uses the pull of a load at rest (`E8Action.CapacityMetric`) for nodes that move. Is this right?

**The load does not depend on the motion.** `same_load`: each of the 22 ticks costs one minimum, whether it stays, goes to a corner or goes along an axis. So a node uses the same capacity in each tick, at rest or in motion.

**A field that is there at once moves with its load.** Let `lap φ = s` hold at each tick, as for a load at rest.
* `field_moves`: shift the load, and the shifted field is the field of the shifted load. The rule at a site has no place to prefer.
* `only_between`: so if two nodes take steps `u` and `w`, the pull of one on the other after `n` ticks depends only on what is between them, `z + n (w − u)`. **A common motion does not show.** At each tick the pull is that of a load at rest at the place where the node is now.

**A field that travels.** Changes go with the speed `c` of the messages: `D² φ = c² (−lap φ + s)`, with `D²` the second difference in time (`Travels`).
* `steady`: the field of a load that keeps its step `u` is a fixed shape that moves along. This shape obeys the law of a load at rest with one extra part: `lap f + (1/c²) D_u² f = s`, with `D_u²` the second difference along the step. **So the only correction is this part, and `c` enters only as `1/c²`.**
* For a shape that is wide against the step, `D_u² f` goes as the square of the step. So the correction goes as `(speed / c)²`. For a load that moves slowly the law of `OneLaw` stays.

**In an even sky.** `sky`: with nothing left over (`E = 0`) the law of nodes that pull at once is `3H² = ρ + Λ`. This is also what the rule at a site gives with no slow motion assumed (`Growth.expansion_law`). So there the static law has no correction at all.

**Electric pull and push.** The static law of a charge has the same form (`E8Action.DipoleProbe.dipole_energy`), with charges of both signs.
* `charge_cancels`: a closed lattice has a field only for a total charge of zero. An even mix of both signs has no field at any site. **So the electric force does not act on the growth of the whole.** It holds small things together, and there it is far stronger.
* A load is never negative, so loads add up. That is why the pull of loads is what is left at large distances.

**Premises:** that the field of a load obeys `Travels`, and its speed `c`. The speed of the messages is open (`E8Action` TODO).
-/

noncomputable section
open Finset
namespace E8Transitions.MovingPull
open E8Substrate E8Substrate.Lattices TickSpeeds E8Action

theorem same_load : ∀ r ∈ ticks, pairing r r = 2 := by decide +kernel

variable {X : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X]

/-- The three steps along the axes, as shifts by `d j`. -/
def axes (d : Fin 3 → X) (j : Fin 3) : Equiv.Perm X := Equiv.addRight (d j)

omit [Fintype X] [DecidableEq X] in
theorem weight_shift (d : Fin 3 → X) (u x y : X) : ResponseLaw.w (axes d) (x + u) (y + u) = ResponseLaw.w (axes d) x y := by
  have n (j : Fin 3) : SplitUpdate.Near (axes d j) (x + u) (y + u) ↔ SplitUpdate.Near (axes d j) x y := by
    have e (z : X) : (Equiv.addRight (d j)).symm z = z - d j := by simp [sub_eq_add_neg]
    simp only [SplitUpdate.Near, axes, Equiv.coe_addRight, e, add_right_comm _ u, add_sub_right_comm _ u, add_left_inj]
  have a : ResponseLaw.Adj (axes d) (x + u) (y + u) ↔ ResponseLaw.Adj (axes d) x y := or_congr (n 0) (or_congr (n 1) (n 2))
  unfold ResponseLaw.w
  by_cases h : ResponseLaw.Adj (axes d) x y
  · simp [h, a.2 h]
  · simp [h, mt a.1 h]

omit [DecidableEq X] in
theorem lap_shift (d : Fin 3 → X) (φ : X → ℝ) (u x : X) : ResponseLaw.lap (axes d) (fun y => φ (y - u)) x = ResponseLaw.lap (axes d) φ (x - u) := by
  simp only [ResponseLaw.lap, ResponseLaw.summand]
  rw [← Equiv.sum_comp (Equiv.addRight u)]
  refine sum_congr rfl fun y _ => ?_
  have := weight_shift d u (x - u) y
  rw [sub_add_cancel] at this
  simp only [Equiv.coe_addRight, add_sub_cancel_right, this]

omit [DecidableEq X] in
/-- **The field moves with its load.** -/
theorem field_moves (d : Fin 3 → X) {φ s : X → ℝ} (h : ∀ x, ResponseLaw.lap (axes d) φ x = s x) (u x : X) : ResponseLaw.lap (axes d) (fun y => φ (y - u)) x = s (x - u) := by
  rw [lap_shift, h]

omit [Fintype X] [DecidableEq X] in
/-- **Only what is between two nodes counts.** `φ` is the field of the first at its start, at zero. The second starts at `z`. -/
theorem only_between (φ : X → ℝ) (z u w : X) (n : ℕ) : (fun y => φ (y - n • u)) (z + n • w) = φ (z + n • (w - u)) := by
  simp only [smul_sub, add_sub_assoc]

/-- A field whose changes go with the speed `c`. The sign of `lap` is that of a sum of differences to the neighbours, `6 φ − Σ φ`. -/
def Travels (d : Fin 3 → X) (c : ℝ) (φ s : ℤ → X → ℝ) : Prop := ∀ t x, φ (t + 1) x - 2 * φ t x + φ (t - 1) x = c ^ 2 * (s t x - ResponseLaw.lap (axes d) (φ t) x)

omit [DecidableEq X] in
/-- **A load that keeps its step carries a fixed shape.** The shape obeys the law of a load at rest with one extra part, of size `1/c²`. -/
theorem steady (d : Fin 3 → X) {c : ℝ} (hc : c ≠ 0) (f s : X → ℝ) (u : X) : Travels d c (fun t x => f (x - t • u)) (fun t x => s (x - t • u)) ↔
    ∀ x, ResponseLaw.lap (axes d) f x + 1 / c ^ 2 * (f (x - u) - 2 * f x + f (x + u)) = s x := by
  have c2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have k (t : ℤ) (x : X) : x - (t + 1) • u = x - t • u - u ∧ x - (t - 1) • u = x - t • u + u := by constructor <;> (simp only [add_smul, sub_smul, one_smul]; abel)
  simp only [Travels, lap_shift, (k _ _).1, (k _ _).2]
  constructor
  · intro h x
    have := h 0 x
    simp only [zero_smul, sub_zero] at this
    field_simp
    linarith
  · intro h t x
    have := h (x - t • u)
    field_simp at this
    linarith

/-- **An even sky.** -/
theorem sky {x v : ℝ} (hx : x ≠ 0) (N Λ : ℝ) : OneLaw.energy N Λ x v = 0 ↔ 3 * (v / x) ^ 2 = N / x ^ 3 + Λ := OneLaw.only_stretch hx N Λ

omit [AddCommGroup X] in
/-- **Charge cancels on the whole.** A field exists only for a total of zero, and an even charge has none. -/
theorem charge_cancels [Nonempty X] (e : Fin 3 → Equiv.Perm X) (conn : CoulombKernel.Connected e) (q φ : X → ℝ) (h : ∀ x, ResponseLaw.lap e φ x = q x) :
    ∑ x, q x = 0 ∧ ((∀ x y, q x = q y) → ∀ x y, φ x = φ y) := by
  have z := ResponseLaw.response_source_neutral e φ q h
  refine ⟨z, fun even => ?_⟩
  obtain ⟨o⟩ := ‹Nonempty X›
  exact Pull.even_is_flat e conn φ (q o) 0 fun x => by rw [h, even x o, sub_zero]

end E8Transitions.MovingPull
