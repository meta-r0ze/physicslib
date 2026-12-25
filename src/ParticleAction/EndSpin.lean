import ParticleAction.MatterPlace

/-!
# The spin of the two ends: light or sound?

`MatterPlace` gives light the speed of matter, if the spins of both ends are along their steps. Does E8 fix this?

**The line of the spin: yes.** The step to the corner `i` is also a turn of the spin (`turn`), by a third of a full turn about the step itself. It is lossless, and three times it is `−1` (`turn_facts`). `turn_along`: the spin along the step is a state that this turn keeps. So the lattice gives the axis. **The internal part does not enter, so a label does not flip the spin.** The sense along the axis is one choice for one hand, and a mirror gives the other hand.

**But what is the second end?** A message is a root `a` and the rest `b`. There are two ways to read `b`.

| The second end is | Charge of the pair | The wave | |
| --- | --- | --- | --- |
| A forward carrier with the opposite internal message | **Not zero** (`opposite_charged`): the opposite of an up quark is a down quark, and of a neutrino an electron | Across | Not light |
| The empty line that `a` has left (`E8Transitions.PlaceRoom.jump`), in the same channel | Zero | **Along its direction** (`same_hand`): an empty line has the opposite spin (`empty_flips`) | Sound, not light |

**So a pair in one channel is never light**, and the premise of `MatterPlace` fails for it.

**A pair across the two hands is.** Let the carrier jump from a line of the right hand to a line of the left hand of the same particle. The charge is the same, so the pair has none.
* `other_hand`: the empty line of the right hand moves with its spin along, as the left carrier does. So by `MatterPlace.pair_up` the wave goes across its direction with the speed of matter.
* `bridge`: **what such a jump carries inside is one message for all matter.** It is `h` for each up quark and the neutrino, and `−h` for each down quark and the electron, for all colours. `bridge_least`: `h` is one of the least internal messages. It is the same message that a mass needs, because a mass exchanges the hands.

So light on this road is an up jump and a down jump with opposite `h`, or the vacuum holds `h`. Neither is derived.

**The candidates for light now:** this pair across the hands, with the speed of matter; and the message of its own (`E8Transitions.PlaceWave`), which is slower than matter.

**Premises:** the placement of the channels and their charges, that an empty line is read as the conjugate of its carrier, and that a mirror keeps the spin and turns the step.
-/

noncomputable section
open Matrix Finset
namespace ParticleAction.EndSpin
open MatterStep MatterPlace DarkStep ChannelPlacement E8Constants E8Substrate.Lattices E8Action.CornerStep

/-! ## The axis -/

/-- The step to the corner `i` as a turn of the spin: a third of a full turn about the step. -/
def turn (i : Fin 4) : Two := (1 / 2 : ℂ) • (1 + Complex.I • ∑ j, (tetra i j : ℂ) • sigma j)

theorem root_square : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The square of the direction of a step. -/
theorem step_square (i : Fin 4) : (∑ j, (tetra i j : ℂ) • sigma j) * (∑ j, (tetra i j : ℂ) • sigma j) = (3 : ℂ) • (1 : Two) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, tetra, sigma, Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem step_self (i : Fin 4) : (∑ j, (tetra i j : ℂ) • sigma j)ᴴ = ∑ j, (tetra i j : ℂ) • sigma j := by
  simp only [conjTranspose_sum, conjTranspose_smul, (sigma_facts _).2, star_intCast]

/-- The turn is lossless, and three times it is `−1`. -/
theorem turn_facts (i : Fin 4) : (turn i)ᴴ * turn i = 1 ∧ turn i * turn i * turn i = -1 := by
  have q := step_square i
  have a : (turn i)ᴴ = (1 / 2 : ℂ) • (1 - Complex.I • ∑ j, (tetra i j : ℂ) • sigma j) := by
    rw [turn, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, step_self, conjTranspose_one]
    simp [sub_eq_add_neg]
  rw [a, turn]
  set S := ∑ j, (tetra i j : ℂ) • sigma j
  constructor
  · simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, q, smul_add, smul_sub, smul_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(3 / 4) * (1 : Two) x y) * Complex.I_sq
  · simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, q, smul_add, smul_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    linear_combination ((9 / 8) * (1 : Two) x y + (3 / 8) * Complex.I * S x y) * Complex.I_sq

/-- **The spin along the step is a state that the turn keeps**, up to a phase. -/
theorem turn_along (i : Fin 4) : turn i * along i = ((1 + Complex.I * ((√3 : ℝ) : ℂ)) / 2) • along i := by
  have q := step_square i
  have ne : ((√3 : ℝ) : ℂ) ≠ 0 := fun h => by have := root_square; rw [h] at this; norm_num at this
  have u : ((√3 : ℝ) : ℂ)⁻¹ * 3 = ((√3 : ℝ) : ℂ) := by rw [← root_square]; field_simp
  rw [turn, along]
  set S := ∑ j, (tetra i j : ℂ) • sigma j
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, q, smul_add, smul_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have v : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ne
  linear_combination (Complex.I / 4 * (1 : Two) a b) * u - (Complex.I / 4 * S a b) * v

/-! ## The second end as a carrier -/

/-- **The opposite internal message belongs to another particle, and the pair is charged.** -/
theorem opposite_charged : ∀ c d : Channel, channelE8 d = -channelE8 c → CarrierChannels.electric c + CarrierChannels.electric d ≠ 0 := by decide +kernel

/-! ## The second end as an empty line -/

/-- The conjugate state, written as a spin again with the metric `eps`. -/
def empty (P : Two) : Two := eps * P.map (starRingEnd ℂ) * epsᵀ

theorem empty_apply (P : Two) : empty P = !![(starRingEnd ℂ) (P 1 1), -(starRingEnd ℂ) (P 1 0); -(starRingEnd ℂ) (P 0 1), (starRingEnd ℂ) (P 0 0)] := by
  ext a b
  rw [empty, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.transpose_apply]
  fin_cases a <;> fin_cases b <;> simp [eps]

/-- **An empty line has the opposite spin.** -/
theorem empty_flips (i : Fin 4) : empty (along i) = 1 - along i := by
  have two : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
  rw [empty_apply]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [along, Fin.sum_univ_three, tetra, sigma, two] <;> ring

/-- **In one channel the empty line moves against its spin**, and the carrier along it. So the two motions cancel for equal spins, and the pair moves only as a wave along its direction. -/
theorem same_hand (j : Fin 3) : (1 / 2 : ℂ) • ∑ i, (tetra i j : ℂ) • empty (along i) = -(((√3 : ℝ) : ℂ)⁻¹ • sigma j) := by
  simp only [empty_flips]
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [along, Fin.sum_univ_four, Fin.sum_univ_three, tetra, sigma] <;> ring

/-- **In the other hand the empty line moves along its spin**, as the carrier of the first hand does. The right hand goes to `−tetra i`, and a mirror keeps the spin. -/
theorem other_hand (j : Fin 3) : (1 / 2 : ℂ) • ∑ i, ((-tetra i j : ℤ) : ℂ) • empty (along i) = ((√3 : ℝ) : ℂ)⁻¹ • sigma j := by
  have h := same_hand j
  simp only [Int.cast_neg, neg_smul, sum_neg_distrib, smul_neg, h, neg_neg]

/-! ## The bridge -/

/-- The internal message between the two hands, twice, as `channelE8` is. -/
def h : Fin 8 → ℤ := ![0, 1, 2, 2, 1, 0, 0, 0]

/-- The same particle in the right hand. -/
def right : Fin 3 × Fin 2 ⊕ Fin 2 → Channel
  | .inl q => .inr (.inl q)
  | .inr l => .inr (.inr (.inr l))

def left : Fin 3 × Fin 2 ⊕ Fin 2 → Channel
  | .inl q => .inl q
  | .inr l => .inr (.inr (.inl l))

/-- Up quark or neutrino, down quark or electron. -/
def kind : Fin 3 × Fin 2 ⊕ Fin 2 → Fin 2
  | .inl q => q.2
  | .inr l => l

/-- **One message for all matter.** -/
theorem bridge : ∀ p, channelE8 (left p) - channelE8 (right p) = (if kind p = 0 then h else -h) ∧ CarrierChannels.electric (left p) = CarrierChannels.electric (right p) := by decide +kernel

/-- `channelE8` is twice a least vector, of norm `4`, and so is `h`. -/
theorem bridge_least : pairing h h = 4 ∧ ∀ c : Channel, pairing (channelE8 c) (channelE8 c) = 4 := by decide +kernel

end ParticleAction.EndSpin
