import E8Action.CarrierPair
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The sixteen numbers of a record of light

`CarrierPair`: light is one record `N` on a link, and it goes to `U N Uᵀ`. `N` has 16 numbers. What are they?

**One frame makes it plain.** Write `N = F C` with the fixed matrix `C` (`frame`). `law`: then the law is **`F → U F U`**. The step is `U = m + i T`, with `T` its turn (`ForwardStep.turn`).
* `goes`: what commutes with `T` takes two steps at once, `U² F`. This is all that moves.
* `stays`: what anticommutes with `T` **stands still**, exactly.
* `kept`: so each record has a part that never changes, `s² F − T F T`.

**Light is six of the numbers.** `field E B` is a pair of vectors.
* `maxwell`: in long waves its change is `E → E + (i/√3) K × B`, `B → B − (i/√3) K × E`, with `K` the momentum of the record. **These are Maxwell's equations** in empty space, with the speed `1/√3` of a hop for each tick. No field equation was put in.
* `gauss`: the part that stands still is the part of `E` and `B` along `K`. **This is the law of Gauss:** the divergence of each field stays as it is. So a charge has one place to enter, and without one a divergence never starts.
* `joins_hands`: these six change the hand, and the other numbers with the same exchange of sides do not. Long waves keep this (`hands_kept`).

**The other ten.**

| Numbers | What they do in long waves | Exchange of the two sides |
| --- | --- | --- |
| `E`, `B` (6) | Maxwell | Same (`field_same`) |
| `γ` and the spin `γ αⱼ` (4) | A number and a vector along `K` that change into each other (`spin_sound`) | Same |
| `1` and `αⱼ` (4) | The same (`sound`) | Opposite (`sound_opposite`) |
| `β`, `side` (2) | Stand still (`two_still`) | Opposite |

**So the two waves with opposite spins are not light.** They go along `K` and have no part across. A vector that is the slope of a number is what a change of frame gives to a link (`GaugeTransport`). That these are such changes is a lead and not shown.

**Exact and not exact.** `sides_kept`: a record that is the same or opposite under exchange of its sides stays so, at each wave. The split of the ten that are the same into `E`, `B` and spin holds for long waves only: the parts of the step with `β` and `side` mix them, and these go as `K²`.

**Not derived.** Why only the six are filled. How a charge changes the part that stands still. That `E` is the rate of the link phase, and not `B`: the six treat them alike.
-/

noncomputable section
open Matrix
namespace E8Action.LinkField
open ConcreteFermion ForwardStep CarrierPair

/-! ## The law in the frame -/

/-- The frame. It reads the second side of the record as the first. -/
def frame : Spin := gamma * CarrierPair.flip

theorem frame_inverse : frame * (CarrierPair.flip * gamma) = 1 ∧ (CarrierPair.flip * gamma) * frame = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [frame, CarrierPair.flip, gamma, Matrix.mul_apply, Fin.sum_univ_four])

theorem frame_walk (k : Fin 3 → ℝ) : frame * (walk k)ᵀ = walk k * frame := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, CarrierPair.flip, gamma, walk, turn, five, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **The law of light.** -/
theorem law (k : Fin 3 → ℝ) (F : Spin) : walk k * (F * frame) * (walk k)ᵀ = (walk k * F * walk k) * frame := by
  simp only [mul_assoc, frame_walk]

section still
variable {n : Type*} [Fintype n] [DecidableEq n] {T F : Matrix n n ℂ} {m s : ℂ}

theorem expand (m : ℂ) (T F : Matrix n n ℂ) : (m • 1 + Complex.I • T) * F * (m • 1 + Complex.I • T) = m ^ 2 • F + (m * Complex.I) • (T * F + F * T) - T * F * T := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  rw [mul_comm Complex.I m, sq]; abel

/-- **What anticommutes with the turn stands still.** -/
theorem stays (sq : T * T = s • 1) (one : m ^ 2 + s = 1) (h : T * F = -(F * T)) : (m • 1 + Complex.I • T) * F * (m • 1 + Complex.I • T) = F := by
  rw [expand, h, neg_add_cancel, smul_zero, add_zero, neg_mul, sub_neg_eq_add, mul_assoc, sq, mul_smul_comm, mul_one, ← add_smul, one, one_smul]

/-- **What commutes with it takes two steps.** -/
theorem goes (h : T * F = F * T) : (m • 1 + Complex.I • T) * F * (m • 1 + Complex.I • T) = (m • 1 + Complex.I • T) * (m • 1 + Complex.I • T) * F := by
  rw [mul_assoc, mul_assoc]
  congr 1
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]

/-- **The part that never changes.** -/
theorem kept (sq : T * T = s • 1) (one : m ^ 2 + s = 1) : let F' := (m • 1 + Complex.I • T) * F * (m • 1 + Complex.I • T)
    s • F' - T * F' * T = s • F - T * F * T := by
  intro F'
  have a : T * (s • F - T * F * T) = -((s • F - T * F * T) * T) := by
    have l : T * (T * F * T) = s • (F * T) := by rw [← mul_assoc, ← mul_assoc, sq, smul_mul_assoc, one_mul, smul_mul_assoc]
    have r : T * F * T * T = s • (T * F) := by rw [mul_assoc, sq, mul_smul_comm, mul_one]
    rw [mul_sub, sub_mul, l, r, mul_smul_comm, smul_mul_assoc]; abel
  have c : T * (m • 1 + Complex.I • T) = (m • 1 + Complex.I • T) * T := by simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have e : s • F' - T * F' * T = (m • 1 + Complex.I • T) * (s • F - T * F * T) * (m • 1 + Complex.I • T) := by
    have : T * F' * T = (m • 1 + Complex.I • T) * (T * F * T) * (m • 1 + Complex.I • T) := by
      calc T * F' * T = (T * (m • 1 + Complex.I • T)) * F * ((m • 1 + Complex.I • T) * T) := by simp only [F', mul_assoc]
        _ = ((m • 1 + Complex.I • T) * T) * F * (T * (m • 1 + Complex.I • T)) := by rw [c]
        _ = _ := by simp only [mul_assoc]
    rw [this, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [e, stays sq one a]
end still

/-- The part that stands still, for the step of the repo. -/
theorem walk_kept (k : Fin 3 → ℝ) (F : Spin) : let F' := walk k * F * walk k
    ((1 - mean k ^ 2 : ℝ) : ℂ) • F' - turn k * F' * turn k = ((1 - mean k ^ 2 : ℝ) : ℂ) • F - turn k * F * turn k :=
  kept (turn_square k) (by push_cast; ring)

/-- **The two sides are kept**, at each wave: `ε = 1` for the same and `ε = −1` for opposite. -/
theorem sides_kept (k : Fin 3 → ℝ) {N : Spin} {ε : ℂ} (h : Nᵀ = ε • N) : (walk k * N * (walk k)ᵀ)ᵀ = ε • (walk k * N * (walk k)ᵀ) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, h, smul_mul_assoc, mul_smul_comm, mul_assoc]

/-! ## The field -/

/-- Two vectors as a record. -/
def field (E B : Fin 3 → ℂ) : Spin := ∑ j, (E j • (alpha j * beta) + B j • (alpha j * side))

/-- The turn in long waves, without `1/√3`. -/
def along (p : Fin 3 → ℂ) : Spin := ∑ j, p j • alpha j

theorem along_eq (p : Fin 3 → ℂ) : along p = !![p 2, p 0 - Complex.I * p 1, 0, 0; p 0 + Complex.I * p 1, -p 2, 0, 0; 0, 0, -p 2, -p 0 + Complex.I * p 1; 0, 0, -p 0 - Complex.I * p 1, p 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [along, alpha, Fin.sum_univ_three] <;> ring

theorem field_eq (E B : Fin 3 → ℂ) : field E B = !![0, 0, E 2 - Complex.I * B 2, E 0 - Complex.I * B 0 - Complex.I * E 1 - B 1;
    0, 0, E 0 - Complex.I * B 0 + Complex.I * E 1 + B 1, -E 2 + Complex.I * B 2;
    -E 2 - Complex.I * B 2, -E 0 - Complex.I * B 0 + Complex.I * E 1 - B 1, 0, 0;
    -E 0 - Complex.I * B 0 - Complex.I * E 1 + B 1, E 2 + Complex.I * B 2, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [field, side, alpha, beta, gamma, Fin.sum_univ_three] <;> ring_nf

theorem gamma_eq : (gamma : Spin) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := rfl

theorem along_square (p : Fin 3 → ℂ) : along p * along p = (p ⬝ᵥ p) • 1 := by
  rw [along_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, dotProduct, Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq]

set_option maxHeartbeats 1000000 in
/-- **Maxwell's equations.** The change of the record in one tick is `i (T F + F T)`, to first order in the momentum `p = K/2` of the step. -/
theorem maxwell (p E B : Fin 3 → ℂ) : Complex.I • (along p * field E B + field E B * along p) = field ((2 * Complex.I) • crossProduct p B) (-(2 * Complex.I) • crossProduct p E) := by
  rw [along_eq, field_eq, field_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [crossProduct] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

set_option maxHeartbeats 1000000 in
/-- **Gauss.** The part that stands still is the part along the momentum. -/
theorem gauss (p E B : Fin 3 → ℂ) : (p ⬝ᵥ p) • field E B - along p * field E B * along p = (2 : ℂ) • field ((p ⬝ᵥ E) • p) ((p ⬝ᵥ B) • p) := by
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [along_eq, field_eq, field_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq, h3] <;> ring

/-- The field changes the hand. -/
theorem joins_hands (E B : Fin 3 → ℂ) : gamma * field E B = -(field E B * gamma) := by
  rw [field_eq, gamma_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem hands_kept (p : Fin 3 → ℂ) : gamma * along p = along p * gamma := by
  rw [along_eq, gamma_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- **The field is the same from both sides.** -/
theorem field_same (E B : Fin 3 → ℂ) : (field E B * frame)ᵀ = field E B * frame := by
  rw [field_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, CarrierPair.flip, gamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-! ## The other ten -/

/-- A number and a vector. -/
def loose (a : ℂ) (v : Fin 3 → ℂ) : Spin := a • 1 + along v

theorem loose_eq (a : ℂ) (p : Fin 3 → ℂ) : loose a p = !![a + p 2, p 0 - Complex.I * p 1, 0, 0; p 0 + Complex.I * p 1, a - p 2, 0, 0; 0, 0, a - p 2, -p 0 + Complex.I * p 1; 0, 0, -p 0 - Complex.I * p 1, a + p 2] := by
  rw [loose, along_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **They go along the momentum.** -/
theorem sound (p v : Fin 3 → ℂ) (a : ℂ) : along p * loose a v + loose a v * along p = loose (2 * p ⬝ᵥ v) ((2 * a) • p) := by
  rw [along_eq, loose_eq, loose_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq]

theorem spin_sound (p v : Fin 3 → ℂ) (a : ℂ) : along p * (gamma * loose a v) + gamma * loose a v * along p = gamma * loose (2 * p ⬝ᵥ v) ((2 * a) • p) := by
  rw [← sound, mul_add, ← mul_assoc, ← hands_kept, mul_assoc, mul_assoc]

theorem sound_opposite (a : ℂ) (v : Fin 3 → ℂ) : (loose a v * frame)ᵀ = -(loose a v * frame) ∧ (gamma * loose a v * frame)ᵀ = gamma * loose a v * frame := by
  rw [loose_eq]
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [frame, CarrierPair.flip, gamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring)

theorem two_still (p : Fin 3 → ℂ) : along p * beta = -(beta * along p) ∧ along p * side = -(side * along p) := by
  rw [along_eq]
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [side, beta, gamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring)

/-- **These are all sixteen.** -/
theorem all (F : Spin) : ∃ E B v w : Fin 3 → ℂ, ∃ a b c d : ℂ, F = field E B + loose a v + gamma * loose b w + c • beta + d • side := by
  refine ⟨![(F 0 3 + F 1 2 - F 2 1 - F 3 0) / 4, Complex.I * (F 0 3 - F 1 2 - F 2 1 + F 3 0) / 4, (F 0 2 - F 1 3 - F 2 0 + F 3 1) / 4],
    ![Complex.I * (F 0 3 + F 1 2 + F 2 1 + F 3 0) / 4, (-F 0 3 + F 1 2 - F 2 1 + F 3 0) / 4, Complex.I * (F 0 2 - F 1 3 + F 2 0 - F 3 1) / 4],
    ![(F 0 1 + F 1 0 - F 2 3 - F 3 2) / 4, Complex.I * (F 0 1 - F 1 0 - F 2 3 + F 3 2) / 4, (F 0 0 - F 1 1 - F 2 2 + F 3 3) / 4],
    ![(F 0 1 + F 1 0 + F 2 3 + F 3 2) / 4, Complex.I * (F 0 1 - F 1 0 + F 2 3 - F 3 2) / 4, (F 0 0 - F 1 1 + F 2 2 - F 3 3) / 4],
    (F 0 0 + F 1 1 + F 2 2 + F 3 3) / 4, (F 0 0 + F 1 1 - F 2 2 - F 3 3) / 4, (F 0 2 + F 1 3 + F 2 0 + F 3 1) / 4, Complex.I * (F 0 2 + F 1 3 - F 2 0 - F 3 1) / 4, ?_⟩
  rw [field_eq, loose_eq, loose_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [side, beta, gamma] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end E8Action.LinkField
