import E8Action.Link.OnePulse
import E8Action.SixWays
import E8Transitions.PortRoots
import E8Transitions.OwnRoute

/-!
# Does a tick have to take exactly one root?

`E8Action.OnePulse`: a step that must hop at each tick has no kept bill, and one pulse of one total has one. This module asks what the clock of E8 allows.

**Answer: no.** The clock asks that its reading goes on by one at each tick. It does not ask that this is done by a hop, nor that only one root acts.

**1. Two kinds of moves in space.**

| | By a forward root | By a silent root |
| --- | --- | --- |
| Which | Six in spacetime, one for each way along an axis | The twelve slice roots (`silent_moves`) |
| Clock | Goes on by one | Does not move |
| Way back | By another forward root. The two together are two ticks and not nothing (`forward_no_return`) | By the opposite root, to the same address |
| Can it be left out? | Only for a tick that stands still, and this goes to another address (`ParticleSubstrate.ForwardTicks.only_hops_return`) | Yes |

So a hop by a forward root is a tick itself, and then it is forced. A hop by a silent root is not a tick. The turns of the six ways are silent already: they are the reflections of these roots (`PortRoots.port_reflections`).

**2. Both at once** (`ticked`). Let `T` be one forward step that all take, and let `H` be a total of silent moves. The step is `T · exp(−i H)`.
* `ticked_kept`: `H` is kept, exactly.
* `ticked_unitary`: nothing is lost.
* `ticked_clock`: the reading of the clock goes on by exactly one, in each part of the state.
* `on_addresses`: moves on addresses are of this kind, for each way to turn at a move that is the same for the root and its opposite. `on_e8`: so with `stillTick` as the common step and the twelve slice roots as the silent moves, E8 has such a step.

The common step costs nothing: nodes that take the same tick have no distinction in it (`TickCount.in_step`).

**3. The order of the reflections** (`only_idle`). A word of slice reflections that commutes with each of them does nothing. So no order of them is the same for all of space, but for the one that does nothing. **If nothing from outside may choose an order, the reflections act at once.** This holds for the reflections. It does not say that the prices of the links act at the same time.

**4. The new hops prefer no direction to second order** (`round`).

**Matter on the silent hops**, by number (`tools/silent_hops.py`). With the spin matrix of each root the rate is a round cone at long waves, `4√2` times the price of one root. This is the part of `ParticleSubstrate.WilsonRoots` with the silent roots alone. The rate is also zero on whole lines of short waves, so an even term has to lift them. With the reflection of the three axes in place of the spin matrix there is no cone.

**What is not shown.** That E8 takes the silent hops. This module shows that the clock allows them. What speaks for them is that a vacuum lasts: with the forced hop no bill is kept (`WhichHop.no_bill`). What speaks against them is `Space.one_hop`: the strict limit of one hop for each tick is a result on forward roots, and a silent root moves by `√2` hops with no tick (`Space.tickless_faster`). In a pulse the speed is a rate, and there is no strict edge.

**Premises.** `on_e8` is on the addresses modulo 43, so that there are finitely many. The clock is the reading of `E8Action.ClockRing`.
-/

noncomputable section
namespace E8Transitions.ClockStep
open Matrix E8Action E8Action.ClockRing E8Action.ClockAlignment E8Substrate.Lattices E8Substrate.ThetaE8 Space E8Action.SixWays

/-! ## 1. Silent moves -/

/-- **The twelve slice roots move in space and do not move the clock**, and each has its opposite with it. -/
theorem silent_moves : sliceRoots.length = 12 ∧ ∀ r ∈ sliceRoots, r ∈ rootList ∧ clockReading r = 0 ∧ pairing r TickCount.count = 0 ∧ Space.place r ≠ 0 ∧ -r ∈ sliceRoots := by decide +kernel

/-- **Two forward roots never undo each other.** -/
theorem forward_no_return : ∀ r ∈ rootList, clockReading r = 1 → ∀ s ∈ rootList, clockReading s = 1 → r + s ≠ 0 := fun r _ hr s _ hs e => by
  have := clockReading_add r s
  rw [e, hr, hs] at this
  exact absurd this (by decide)

/-- **To second order the twelve prefer no direction.** -/
theorem round : ∀ i j : Fin 3, (sliceRoots.map fun r => Space.place r i * Space.place r j).sum = if i = j then 32 else 0 := by decide +kernel

/-! ## 2. A common tick and a pulse of silent moves -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One forward step that all take, and one pulse of the total `H`. -/
def ticked (T H : Matrix ι ι ℂ) : Matrix ι ι ℂ := T * OnePulse.pulse H

/-- **The total is kept.** -/
theorem ticked_kept {T H : Matrix ι ι ℂ} (c : H * T = T * H) : H * ticked T H = ticked T H * H := by
  rw [ticked, ← Matrix.mul_assoc, c, Matrix.mul_assoc, OnePulse.pulse_keeps, Matrix.mul_assoc]

theorem ticked_unitary {T H : Matrix ι ι ℂ} (t : Tᴴ * T = 1) (h : Hᴴ = H) : (ticked T H)ᴴ * ticked T H = 1 := by
  rw [ticked, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, t, Matrix.one_mul, OnePulse.pulse_unitary h]

/-- **The clock goes on by exactly one.** `C` is the reading of the clock as a phase, and `w` is the phase of one tick. -/
theorem ticked_clock {T H C : Matrix ι ι ℂ} {w : ℂ} (t : C * T = w • (T * C)) (h : C * H = H * C) : C * ticked T H = w • (ticked T H * C) := by
  have p : C * OnePulse.pulse H = OnePulse.pulse H * C := ((show Commute C H from h).smul_right (-Complex.I)).exp_right.eq
  rw [ticked, ← Matrix.mul_assoc, t, Matrix.smul_mul, Matrix.mul_assoc, p, Matrix.mul_assoc]
end

section
variable {G W : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype W] [DecidableEq W]

/-- A move by `d` that acts on the ways by `S`. -/
def move (d : G) (S : Matrix W W ℂ) : Matrix (G × W) (G × W) ℂ := fun x y => if x.1 = y.1 + d then S x.2 y.2 else 0

omit [DecidableEq W] in
theorem move_mul (d e : G) (S R : Matrix W W ℂ) : move d S * move e R = move (d + e) (S * R) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [move]
  rw [Finset.sum_eq_single (y + e)]
  · by_cases h : x = y + e + d
    · rw [ite_eq_left (show x = y + (d + e) by rw [h]; abel)]; simp [h, Matrix.mul_apply]
    · rw [ite_eq_right (show ¬x = y + (d + e) from fun q => h (by rw [q]; abel))]; simp [h]
  · intro z _ hz; simp [hz]
  · simp

omit [Fintype G] [Fintype W] [DecidableEq W] in
theorem move_back (d : G) (S : Matrix W W ℂ) : (move d S)ᴴ = move (-d) Sᴴ := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [move, conjTranspose_apply]
  by_cases h : y = x + d
  · rw [ite_eq_left h, ite_eq_left (show x = y + -d by rw [h]; abel)]
  · rw [ite_eq_right h, ite_eq_right (show ¬x = y + -d from fun q => h (by rw [q]; abel)), star_zero]

/-- The reading `c` of an address, as a phase. -/
def reading (c : G → ℂ) : Matrix (G × W) (G × W) ℂ := diagonal fun x => c x.1

theorem reading_move {c : G → ℂ} {w : ℂ} {d : G} (h : ∀ x, c (x + d) = w * c x) (S : Matrix W W ℂ) : reading c * move d S = w • (move d S * reading c) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [reading, diagonal_mul, Matrix.smul_apply, mul_diagonal]
  simp only [move, smul_eq_mul]
  split_ifs with q
  · rw [q, h]; ring
  · ring

/-- **Moves on addresses.** All take the forward step `f`. `D` is a list of silent moves with their turns, and the list with each move turned about is the same total. Then the total is kept, nothing is lost, and the clock goes on by one. -/
theorem on_addresses {c : G → ℂ} {w : ℂ} {f : G} (tick : ∀ x, c (x + f) = w * c x) {D : Finset G} (silent : ∀ d ∈ D, ∀ x, c (x + d) = c x) (back : ∀ d ∈ D, -d ∈ D) {S : G → Matrix W W ℂ} (same : ∀ d ∈ D, (S d)ᴴ = S (-d)) :
    let H := ∑ d ∈ D, move d (S d); let U := ticked (move f 1) H
    H * U = U * H ∧ Uᴴ * U = 1 ∧ reading c * U = w • (U * reading c) := by
  intro H U
  have com : H * move f 1 = move f 1 * H := by
    simp only [H, Finset.sum_mul, Finset.mul_sum, move_mul, Matrix.mul_one, Matrix.one_mul, add_comm f]
  have herm : Hᴴ = H := by
    simp only [H, conjTranspose_sum, move_back]
    refine Finset.sum_nbij' (fun d => -d) (fun d => -d) back back (by simp) (by simp) fun d hd => ?_
    rw [same d hd]
  have one : (move f (1 : Matrix W W ℂ))ᴴ * move f 1 = 1 := by
    rw [move_back, move_mul, conjTranspose_one, Matrix.mul_one, neg_add_cancel]
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [move, add_zero, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  refine ⟨ticked_kept com, ticked_unitary one herm, ticked_clock (reading_move tick 1) ?_⟩
  simp only [H, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := reading_move (w := 1) (fun x => by rw [silent d hd x, one_mul]) (S d) (c := c)
  rwa [one_smul] at this
end

/-! ## On E8 -/

/-- Addresses modulo the clock. -/
abbrev Address := Fin 8 → ZMod 43

/-- An address of E8, modulo 43. -/
def cut (r : V) : Address := fun i => (r i : ZMod 43)

/-- The clock on these addresses. -/
def clock (x : Address) : ZMod 43 := ∑ i, clockReading (Pi.single i 1) * x i

theorem clock_add (x y : Address) : clock (x + y) = clock x + clock y := by
  simp only [clock, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- It is the clock of E8 on the moves that are used. -/
theorem clock_is : clock (cut RestTicks.stillTick) = 1 ∧ ∀ r ∈ sliceRoots, clock (cut r) = 0 := by decide +kernel

/-- The silent moves. -/
def silent : Finset Address := (sliceRoots.map cut).toFinset

theorem silent_back : ∀ d ∈ silent, -d ∈ silent := fun d h => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  refine List.mem_toFinset.2 (List.mem_map.2 ⟨-r, (silent_moves.2 r hr).2.2.2.2, ?_⟩)
  funext i; simp [cut]

theorem silent_clock {d : Address} (h : d ∈ silent) : clock d = 0 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  exact clock_is.2 r hr

/-- The clock as a phase. `w` is the phase of one tick. -/
def phase (w : ℂ) (x : Address) : ℂ := w ^ (clock x).val

theorem phase_add {w : ℂ} (hw : w ^ 43 = 1) (x d : Address) : phase w (x + d) = w ^ (clock d).val * phase w x := by
  have m (n : ℕ) : w ^ (n % 43) = w ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n 43, pow_add, pow_mul, hw, one_pow, mul_one]
  rw [phase, phase, clock_add, ZMod.val_add, m, pow_add, mul_comm]

/-- **E8 has a step with a kept bill in which the clock goes on by one at each tick.** `S` is any turn that goes with a move, if the way back undoes it. -/
theorem on_e8 {W : Type} [Fintype W] [DecidableEq W] (w : ℂ) (hw : w ^ 43 = 1) {S : Address → Matrix W W ℂ} (same : ∀ d ∈ silent, (S d)ᴴ = S (-d)) :
    let H := ∑ d ∈ silent, move d (S d); let U := ticked (move (cut RestTicks.stillTick) 1) H
    H * U = U * H ∧ Uᴴ * U = 1 ∧ reading (phase w) * U = w • (U * reading (phase w)) :=
  on_addresses (fun x => by rw [phase_add hw, clock_is.1, show (1 : ZMod 43).val = 1 from rfl, pow_one]) (fun d hd x => by rw [phase_add hw, silent_clock hd, ZMod.val_zero, pow_zero, one_mul]) silent_back same

/-! ## 3. The order of the reflections -/

/-- A word of slice reflections, on the six ways. -/
def word (L : List (Fin 3 × Bool)) (a : Way) : Way := L.foldr (fun r => mir (some r)) a

/-- What each word keeps: opposite ways stay opposite, the axes stay apart, and an even number of them is turned about. -/
theorem word_even (L : List (Fin 3 × Bool)) : (∀ a, word L (SixWays.flip a) = SixWays.flip (word L a)) ∧
    ((word L (0, true)).1 ≠ (word L (1, true)).1 ∧ (word L (0, true)).1 ≠ (word L (2, true)).1 ∧ (word L (1, true)).1 ≠ (word L (2, true)).1) ∧
    xor (word L (0, true)).2 (xor (word L (1, true)).2 (word L (2, true)).2) = true := by
  have step : ∀ (r : Fin 3 × Bool) (x y z : Way), (x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1) → xor x.2 (xor y.2 z.2) = true →
      ((mir (some r) x).1 ≠ (mir (some r) y).1 ∧ (mir (some r) x).1 ≠ (mir (some r) z).1 ∧ (mir (some r) y).1 ≠ (mir (some r) z).1) ∧ xor (mir (some r) x).2 (xor (mir (some r) y).2 (mir (some r) z).2) = true := by decide +kernel
  induction L with
  | nil => exact ⟨fun _ => rfl, by decide, by decide⟩
  | cons r L ih =>
    have t := step r _ _ _ ih.2.1 ih.2.2
    refine ⟨fun a => ?_, t.1, t.2⟩
    change mir (some r) (word L (SixWays.flip a)) = SixWays.flip (mir (some r) (word L a))
    rw [ih.1, mir_flip]

/-- **A word that commutes with each slice reflection does nothing.** So no order of the reflections is the same for all of them, but for the idle one. -/
theorem only_idle (L : List (Fin 3 × Bool)) (fair : ∀ r a, word L (mir (some r) a) = mir (some r) (word L a)) (a : Way) : word L a = a := by
  have start : ∀ x : Way, mir (some (0, false)) x = x → x = (0, true) ∨ x = (0, false) := by decide +kernel
  have reach : ∀ a : Way, ∃ r s t, mir (some r) (mir (some s) (mir (some t) (0, true))) = a ∧ mir (some r) (mir (some s) (mir (some t) (0, false))) = SixWays.flip a := by decide +kernel
  have g (r s t) : word L (mir (some r) (mir (some s) (mir (some t) (0, true)))) = mir (some r) (mir (some s) (mir (some t) (word L (0, true)))) := by rw [fair, fair, fair]
  have fix : mir (some (0, false)) (0, true) = (0, true) := by decide
  rcases start (word L (0, true)) (by rw [← fair, fix]) with h | h
  · obtain ⟨r, s, t, e, _⟩ := reach a
    rw [← e, g, h]
  · have all (b : Way) : word L b = SixWays.flip b := by
      obtain ⟨r, s, t, e, f⟩ := reach b
      rw [← f, ← h, ← g, e]
    have := (word_even L).2.2
    rw [all, all, all] at this
    exact absurd this (by decide)

/-- The word is not alone in this: one reflection by itself is not fair. -/
theorem one_not_fair : ∀ r : Fin 3 × Bool, ∃ s a, word [r] (mir (some s) a) ≠ mir (some s) (word [r] a) := by decide +kernel

end E8Transitions.ClockStep
