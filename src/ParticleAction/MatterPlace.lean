import ParticleAction.MatterStep
import E8Action.CornerStep
import E8Transitions.PlaceWave

/-!
# What a place does with matter

`E8Transitions.PlaceRule` asks what a place must keep to tell its messages apart. Now the same for the carriers of a matter channel. In one hand there are four, one for each corner of a tetrahedron (`MatterStep.tetra`).

**Counted, matter cannot turn.** The number of carriers and the sum of their steps are four numbers, and there are four carriers. `all_kept`: so a place that keeps both keeps each of the four numbers by itself. A carrier then goes straight on for ever.

**With a spin it can.** A spinor carrier has a direction, its step, and a spin has two states. Let the place read the sum of the spins, each along its step (`along`). This is two complex numbers for four carriers.
* `told_apart`: the four spins are four different states, so the place can tell its carriers apart. `frame`: they have equal weight in all directions.
* `velocity`: **what is read moves with `σ/√3`, in units of half a hop.** So its speed is `1/(2√3) = 0.289` of a hop for each tick, the same in all directions. No angle and no mixing is chosen. In the script of `MatterStep` this number came from a mixing that was put in by hand, for each angle the same. This is why.

**So the comparison is fair now, and light as in `PlaceWave` is too slow.** `slower`: there light has `1/2` in the same units, and matter has `1/√3`. Both follow from what a place reads. A carrier of matter would overtake light. So one of the two readings is not right.

**One rule for all carriers.** `PlaceWave` treats a message as a thing of its own. But its two ends are spinor carriers, like matter. A place cannot tell the end of a message from a lone carrier with the same step and label. So let each end follow the rule of matter.
* `pair_velocity`: the speed of two carriers together is the mean of the two. `pair_up`: if both spins are along the wave it is the speed of matter. `pair_down`: the same the other way. `pair_flat`: with one of each it is zero.
* **So a pair has the speed of matter exactly, and it moves only with its spin `±1` along the wave.** This is a transverse wave. A pair has one such wave for each direction, and its mirror has the other. So there are two polarizations.

**What had to give way.** `LinkPillars` let the two ends never take one corner, for two reasons. Both are too strong.
* *The cost.* `one_bill`: two carriers cost two minima, whether they take two corners or one. The square of the sum is different, but PM does not ask to keep that (`E8Transitions.Release`).
* *The sign of the reading.* Seen from the other end a message has the opposite sign. But then the labels of the ends change places too. If the sign goes with the labels, the reading of two ends at one corner is not zero. So such a light changes sign when all charges do.

**Which pair?** `EndSpin`: a pair in one channel has its second spin the other way, so it is sound and not light. A pair of two forward carriers with opposite labels is charged. A pair across the two hands of one particle is neutral and has both spins along the wave.

**Premises.** That the place reads the spin along the step. That the ends stay together (`LinkPillars.held` is proved for ends of one hand at two corners). That a place mixes at every second tick, when the ends are together.
-/

noncomputable section
open Matrix Finset
namespace ParticleAction.MatterPlace
open MatterStep E8Action.CornerStep

/-! ## Counted -/

/-- **The number and the sum of the steps fix all four.** `f` is a change of the four numbers. -/
theorem all_kept (f : Fin 4 → ℤ) (number : ∑ i, f i = 0) (steps : ∀ j, ∑ i, f i * tetra i j = 0) : f = 0 := by
  have h0 := steps 0
  have h1 := steps 1
  have h2 := steps 2
  simp [Fin.sum_univ_four, tetra] at number h0 h1 h2
  funext i
  fin_cases i <;> simp <;> omega

/-! ## With a spin -/

/-- The spin along the step to the corner `i`. -/
def along (i : Fin 4) : Two := (1 / 2 : ℂ) • (1 + ((√3 : ℝ) : ℂ)⁻¹ • ∑ j, (tetra i j : ℂ) • sigma j)

theorem root3 : ((√3 : ℝ) : ℂ)⁻¹ * ((√3 : ℝ) : ℂ)⁻¹ = 1 / 3 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- **Equal weight in all directions.** -/
theorem frame : ∑ i, along i = (2 : ℂ) • (1 : Two) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [along, Fin.sum_univ_four, Fin.sum_univ_three, tetra, sigma] <;> ring

/-- **Four different states.** The share of one spin in another is `1/3`, and in itself it is one. -/
theorem told_apart : ∀ i j, (along i * along j).trace = if i = j then 1 else 1 / 3 := by
  have r := root3
  intro i j
  fin_cases i <;> fin_cases j <;> simp [along, Fin.sum_univ_three, tetra, sigma, Matrix.trace_fin_two, Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf at r ⊢ <;> rw [r] <;> norm_num

/-- **What is read moves with `σ/√3`**, in units of half a hop. The half is the weight of `frame`. -/
theorem velocity (j : Fin 3) : (1 / 2 : ℂ) • ∑ i, (tetra i j : ℂ) • along i = ((√3 : ℝ) : ℂ)⁻¹ • sigma j := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [along, Fin.sum_univ_four, Fin.sum_univ_three, tetra, sigma] <;> ring

/-- **Light as a thing of its own is slower.** -/
theorem slower : (1 / 2 : ℝ) < 1 / √3 := by
  have : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact one_div_lt_one_div_of_lt (by positivity) this

/-! ## Two ends -/

/-- The motion of a pair along axis `j`: the mean of its two ends. A pair is a record `M`, with one index for each end. -/
def pairMotion (j : Fin 3) (M : Two) : Two := (1 / 2 : ℂ) • (((√3 : ℝ) : ℂ)⁻¹ • sigma j * M + M * (((√3 : ℝ) : ℂ)⁻¹ • sigma j)ᵀ)

/-- Two spins `v` with the speed `z` each have the speed `z` together. -/
theorem pair_velocity (j : Fin 3) {v u : Fin 2 → ℂ} {z w : ℂ} (hv : sigma j *ᵥ v = z • v) (hu : sigma j *ᵥ u = w • u) :
    pairMotion j (vecMulVec v u) = (((√3 : ℝ) : ℂ)⁻¹ * ((z + w) / 2)) • vecMulVec v u := by
  rw [pairMotion, transpose_smul, smul_mul_assoc, mul_smul_comm, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hv, hu, smul_vecMulVec, vecMulVec_smul, ← smul_add, ← add_smul, smul_smul, smul_smul]
  congr 1; ring

theorem up_down : sigma 2 *ᵥ ![1, 0] = (1 : ℂ) • ![1, 0] ∧ sigma 2 *ᵥ ![0, 1] = (-1 : ℂ) • ![0, 1] := by
  constructor <;> (ext a; fin_cases a <;> simp [sigma, Matrix.mulVec, dotProduct])

/-- **Both spins along the wave: the speed of matter.** -/
theorem pair_up : pairMotion 2 (vecMulVec ![1, 0] ![1, 0]) = ((√3 : ℝ) : ℂ)⁻¹ • vecMulVec ![1, 0] ![1, 0] := by
  rw [pair_velocity 2 up_down.1 up_down.1]; norm_num

theorem pair_down : pairMotion 2 (vecMulVec ![0, 1] ![0, 1]) = (-((√3 : ℝ) : ℂ)⁻¹) • vecMulVec ![0, 1] ![0, 1] := by
  rw [pair_velocity 2 up_down.2 up_down.2]; congr 1; ring

/-- **One of each: it stands still.** So no wave along its direction. -/
theorem pair_flat : pairMotion 2 (vecMulVec ![1, 0] ![0, 1]) = 0 ∧ pairMotion 2 (vecMulVec ![0, 1] ![1, 0]) = 0 := by
  constructor
  · rw [pair_velocity 2 up_down.1 up_down.2]; simp
  · rw [pair_velocity 2 up_down.2 up_down.1]; simp

open E8Substrate.Lattices in
/-- **One bill.** Each step that carries a channel costs one minimum. So two carriers cost two, at one corner or at two. -/
theorem one_bill : ∀ c : DarkStep.Channel, ∀ a ∈ steps c, pairing a a = 2 := by decide +kernel

end ParticleAction.MatterPlace
