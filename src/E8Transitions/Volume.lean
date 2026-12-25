import E8Transitions.Spread
import E8Transitions.TwoAccounts
import E8Transitions.Birth

/-!
# Volume between a few nodes

Four nodes are the fewest with a volume between them. `vol` is that volume, from differences alone: `48` times the simplex in cubic hops.

**The smallest frames.**
* `four`: four forward ticks that go to the corners of a tetrahedron. `RestTicks.spacetimeTicks`: the six forward ticks of spacetime. For both the steps in space add up to zero, no direction is preferred (`four_even`, `six_even`), and there is a volume (`frames_open`).
* `six_one_orbit`, `four_one_orbit`: the slice reflections, which keep the clock, take each tick of a frame to each other one. So a collection with this symmetry that has one tick of the frame has the whole frame.
* `not_forced`: the tick that stays is alone in its orbit. So a collection with the full symmetry can have no extent at all. **Symmetry allows the frames and does not force them.** That the nodes start in a frame is a premise.

**Growth.**
* `vol_grows`: nodes that start together and keep their steps have the volume `n³` times that of their steps.
* `volume_law`: the same for each history of `Spread` that starts at one place. That the steps are kept is then a result.
* `from_distances`: the volume is fixed by the six distances. So nodes that can measure distances can measure it (`Redshift.echo_law` gives distance by echo, on its premise).

**What it needs.** The number of nodes does not change, and each step costs the same at each tick.
* `empty_inside`: at tick `n` there are addresses between the centre and each node with no node at them. No theorem here uses a record there. **A point does not need a record because it lies between nodes.**
* `address_there`: but the address is there, for each whole number of hops. An address is a possible difference and not a thing.

**Volume counts events?**
* The premise is in `E8Action.CountedEvents`: the measure `√|g|` of a cell of spacetime is its number of events. Paper II reads the measure as the count of the nodes of a lattice (section on Toll and Margin). So it counts the sites of a filled lattice, over time.
* `events_thin`: a fixed number `N` of nodes has `N n` events in `n` ticks. The spacetime between them grows as `n⁴`. So the events for each unit of it go to zero. **The volume here does not count events.** It counts addresses, which are possible events.
* It does not contradict the premise, if that is read for addresses: the measure of `Relative` is one for each cell at all times (`TwoAccounts.relative_is_still`). It contradicts it if "event" means one that takes place.
* A factor other than one in `Growth` asks for more: the number of addresses in a cell would change. E8 does not change. So `Growth` needs a premise beyond the differences of E8 nodes.

So growing distance and volume need no more nodes.
-/

noncomputable section
open Matrix Finset Filter Topology
namespace E8Transitions.Volume
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space

/-- The volume between four nodes. -/
def vol (a b c d : V) : ℤ := (Matrix.of ![place (b - a), place (c - a), place (d - a)]).det

def four : List V := [![-1, -2, -3, -4, -3, -3, -2, -1], ![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 1, 1, 0], ![1, 1, 1, 2, 2, 1, 1, 1]]

/-- The reflection in a root. -/
abbrev mirror (a v : V) : V := Splitting.flip Lattices.gram a v

/-! ## The frames -/

theorem six_even : RestTicks.spacetimeTicks.length = 6 ∧ (∀ r ∈ RestTicks.spacetimeTicks, r ∈ ticks) ∧ (∀ i : Fin 3, (RestTicks.spacetimeTicks.map fun r => place r i).sum = 0) ∧ ∀ i j : Fin 3, (RestTicks.spacetimeTicks.map fun r => place r i * place r j).sum = if i = j then 8 else 0 := by decide +kernel

theorem four_even : four.length = 4 ∧ (∀ r ∈ four, r ∈ ticks) ∧ (∀ i : Fin 3, (four.map fun r => place r i).sum = 0) ∧ ∀ i j : Fin 3, (four.map fun r => place r i * place r j).sum = if i = j then 4 else 0 := by decide +kernel

/-- **Both frames have a volume.** -/
theorem frames_open : (∃ a ∈ RestTicks.spacetimeTicks, ∃ b ∈ RestTicks.spacetimeTicks, ∃ c ∈ RestTicks.spacetimeTicks, ∃ d ∈ RestTicks.spacetimeTicks, vol a b c d ≠ 0) ∧ ∃ a ∈ four, ∃ b ∈ four, ∃ c ∈ four, ∃ d ∈ four, |vol a b c d| = 16 := by decide +kernel

theorem six_one_orbit : (∀ a ∈ sliceRoots, ∀ r ∈ RestTicks.spacetimeTicks, mirror a r ∈ RestTicks.spacetimeTicks) ∧ ∀ r ∈ RestTicks.spacetimeTicks, ∀ s ∈ RestTicks.spacetimeTicks, ∃ a ∈ sliceRoots, ∃ b ∈ sliceRoots, mirror b (mirror a r) = s := by decide +kernel

theorem four_one_orbit : (∀ a ∈ sliceRoots, ∀ r ∈ four, mirror a r ∈ four) ∧ ∀ r ∈ four, ∀ s ∈ four, ∃ a ∈ sliceRoots, ∃ b ∈ sliceRoots, mirror b (mirror a r) = s := by decide +kernel

/-- **A symmetric collection need not have an extent.** -/
theorem not_forced : ∃ r ∈ ticks, place r = 0 ∧ ∀ a ∈ sliceRoots, mirror a r = r := by decide +kernel

/-! ## Growth -/

theorem vol_grows (z a b c d : V) (n : ℕ) : vol (z + n • a) (z + n • b) (z + n • c) (z + n • d) = n ^ 3 * vol a b c d := by
  have e (x y : V) : place (z + n • y - (z + n • x)) = (n : ℤ) • place (y - x) := by rw [add_sub_add_left_eq_sub, ← smul_sub, place_nsmul]
  simp only [vol, e, det_fin_three]
  simp
  ring

/-- **The volume is read from the distances.** -/
theorem from_distances (p : Fin 3 → V) : 8 * (Matrix.of fun i => place (p i)).det ^ 2 = (Matrix.of fun i j => far (p i) + far (p j) - far (p i - p j)).det := by
  have e : (Matrix.of fun i j => far (p i) + far (p j) - far (p i - p j)) = (2 : ℤ) • ((Matrix.of fun i => place (p i)) * (Matrix.of fun i => place (p i))ᵀ) := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, mul_apply, transpose_apply, Fin.sum_univ_three, far, place_sub, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, det_smul, det_mul, det_transpose, Fintype.card_fin]; ring

/-- The volume of four points of space, `6` times the simplex. -/
def span (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ := (Matrix.of fun i j => (x (Fin.succ i) - x 0) j : Matrix (Fin 3) (Fin 3) ℝ).det

/-- **The volume between any four nodes of a history that starts at one place.** -/
theorem volume_law {ι : Type*} [Fintype ι] {x v : ℕ → ι → EuclideanSpace ℝ (Fin 3)} (h : Spread.History x v) (start : ∀ i j, x 0 i = x 0 j) (q : Fin 4 → ι) (n : ℕ) :
    span (fun a => x n (q a)) = n ^ 3 * span fun a => v 0 (q a) := by
  have e : (Matrix.of fun i j => (x n (q (Fin.succ i)) - x n (q 0)) j : Matrix (Fin 3) (Fin 3) ℝ) = (n : ℝ) • Matrix.of fun i j => (v 0 (q (Fin.succ i)) - v 0 (q 0)) j := by
    ext i j
    rw [of_apply, Spread.from_one_place h start, Spread.never_again h start]
    rfl
  rw [span, e, det_smul, Fintype.card_fin]; rfl

/-! ## What lies between -/

theorem address_there (p : Fin 3 → ℤ) : ∃ d, place d = 2 • p := (space_points _).2 ⟨⟨p 0 - p 1, by simp; ring⟩, ⟨p 0 - p 2, by simp; ring⟩⟩

/-- **No node is there.** -/
theorem empty_inside {a b : V} (ha : a ∈ RestTicks.spacetimeTicks) (hb : b ∈ RestTicks.spacetimeTicks) {k n : ℕ} (h : k < n) : place (k • a) ≠ place (n • b) := by
  have f : ∀ r ∈ RestTicks.spacetimeTicks, far r = 4 := by decide +kernel
  intro e
  have : far (k • a) = far (n • b) := by unfold far; rw [e]
  have g (m : ℕ) (r : V) : far (m • r) = m ^ 2 * far r := by simp only [far, place_nsmul, Pi.smul_apply, smul_eq_mul]; ring
  rw [g, g, f a ha, f b hb] at this
  have h' : (k : ℤ) < n := by exact_mod_cast h
  nlinarith [Int.natCast_nonneg k]

/-- **The events do not fill the spacetime between the nodes.** `C n⁴` is its measure. -/
theorem events_thin (N C : ℝ) : Tendsto (fun n : ℕ => N * n / (C * n ^ 4)) atTop (𝓝 0) := by
  have i := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t : Tendsto (fun n : ℕ => N / C * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹))) atTop (𝓝 (N / C * (0 * (0 * 0)))) := (i.mul (i.mul i)).const_mul _
  simp only [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  by_cases c : C = 0
  · simp [c]
  · field_simp

end E8Transitions.Volume
