import PersistenceMechanics.HeldRecord
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Which way does an exchange go?

Two parts exchange by a step that loses nothing. The step does not prefer a way. So what decides if the first part gives or takes? `a` and `b` are the amplitudes of the two parts, and `θ` is the angle of one step (`next`).

**What the second part gains** (`gain`) is a sum of two terms.

| Term | Size | It reads |
| --- | --- | --- |
| **Phase** | `θ`, first order | The relative phase of the two parts |
| **Room** | `θ²`, second order | Which part has more |

* `opposite`: turn one part by half a turn, and the phase term changes its sign. **With equal weights the phase alone decides the way** (`even_weights`).
* `no_phase`: the mean over the two opposite phases has only the room term. So with no phase to go by, the net flow is from the fuller part to the emptier one.
* `from_empty`: an empty part has no phase. So it can only gain, and the first step is of second order.

**Many neighbours.** The drive on one part is the sum of the amplitudes of its neighbours. `in_step`: `n` neighbours in step drive it with `n²` times the weight of one. `out_of_step`: two that are half a turn apart do nothing. So neighbours force a way if they are in step **with each other**, and which way depends on their phase **to the part**.

**Going on, or back and forth.** Two parts alone always go back and forth, with no end. To go on in one way needs room that was not used before: `DecayRoom.one_slot_each_tick`, `finite_no_law`.

**Back and forth is no record.** The weights of a held record do not change (`HeldRecord.never_moves`). `mix_held`: what is held is the even mix of the two parts, at one rate, and in it nothing goes either way (`mix_still`).

**The pillars.** What stays in step is Protocol. Room is Capacity. That the way back is lost is Margin. This is a reading. The equations are the theorems.

No substrate is assumed here. Both parts are amplitudes. For carriers a place that is taken lets no other in, and this is not in the drive of many neighbours.
-/

noncomputable section
namespace PersistenceMechanics.Direction
open Matrix HeldRecord

/-- The exchange of two parts by the angle `θ`. -/
def swap (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.cos θ : ℂ), -(Complex.I * Real.sin θ); -(Complex.I * Real.sin θ), (Real.cos θ : ℂ)]

/-- The second part after one step. -/
def next (θ : ℝ) (a b : ℂ) : ℂ := (swap θ *ᵥ ![a, b]) 1

theorem next_eq (θ : ℝ) (a b : ℂ) : next θ a b = -(Complex.I * Real.sin θ) * a + Real.cos θ * b := by
  simp [next, swap, mulVec, dotProduct, Fin.sum_univ_two]

/-- **What the second part gains**: a term of the phase and a term of the room. -/
theorem gain (θ : ℝ) (a b : ℂ) : Complex.normSq (next θ a b) - Complex.normSq b = Real.sin (2 * θ) * (a * star b).im + Real.sin θ ^ 2 * (Complex.normSq a - Complex.normSq b) := by
  rw [next_eq, Real.sin_two_mul]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination (b.re ^ 2 + b.im ^ 2) * Real.sin_sq_add_cos_sq θ

/-- **Half a turn of one part turns the phase term about.** -/
theorem opposite (a b : ℂ) : ((-a) * star b).im = -(a * star b).im := by simp

/-- **With equal weights the phase alone decides.** -/
theorem even_weights (θ : ℝ) {a b : ℂ} (h : Complex.normSq a = Complex.normSq b) : Complex.normSq (next θ a b) - Complex.normSq b = Real.sin (2 * θ) * (a * star b).im ∧
    Complex.normSq (next θ (-a) b) - Complex.normSq b = -(Real.sin (2 * θ) * (a * star b).im) := by
  constructor
  · rw [gain, h]; ring
  · rw [gain, opposite, Complex.normSq_neg, h]; ring

/-- Both ways are there: with a quarter turn between the parts one of them takes, and with the other quarter turn it gives. -/
theorem both_ways {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : Complex.normSq 1 < Complex.normSq (next θ Complex.I 1) ∧ Complex.normSq (next θ (-Complex.I) 1) < Complex.normSq 1 := by
  have p : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e := even_weights θ (a := Complex.I) (b := 1) (by simp)
  simp only [star_one, mul_one, Complex.I_im] at e
  constructor <;> linarith [e.1, e.2]

/-- **With no phase to go by only the room is left**: the net flow is from the fuller part to the emptier one. -/
theorem no_phase (θ : ℝ) (a b : ℂ) : ((Complex.normSq (next θ a b) - Complex.normSq b) + (Complex.normSq (next θ (-a) b) - Complex.normSq b)) / 2 = Real.sin θ ^ 2 * (Complex.normSq a - Complex.normSq b) := by
  rw [gain, gain, opposite, Complex.normSq_neg]; ring

/-- **An empty part can only gain**, and in second order. -/
theorem from_empty (θ : ℝ) (a : ℂ) : Complex.normSq (next θ a 0) = Real.sin θ ^ 2 * Complex.normSq a := by
  have := gain θ a 0
  simpa using this

/-- **Neighbours in step**: `n` of them drive with `n²` times the weight of one. -/
theorem in_step (n : ℕ) (a : ℂ) : Complex.normSq (∑ _j : Fin n, a) = n ^ 2 * Complex.normSq a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.normSq_mul, Complex.normSq_natCast]; ring

/-- **Two neighbours half a turn apart do nothing.** -/
theorem out_of_step (a : ℂ) : Complex.normSq (a + -a) = 0 := by simp

/-- **The even mix is a held record**, if the two parts exchange at all. -/
theorem mix_held {θ : ℝ} (h : Real.sin θ ≠ 0) : Held (swap θ) (Real.cos θ - Complex.I * Real.sin θ) ![1, 1] (fun i => i = 0) where
  there := fun e => one_ne_zero (congrFun e 0)
  turns := by ext i; fin_cases i <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  joined := fun e => by
    have := congrFun e 1
    simp [swap, mulVec, dotProduct, cut] at this
    exact h (by exact_mod_cast this)

/-- In the even mix nothing goes either way. -/
theorem mix_still (θ : ℝ) : Complex.normSq (next θ 1 1) = Complex.normSq 1 := by
  have := gain θ 1 1
  simp at this
  simpa using sub_eq_zero.1 this

end PersistenceMechanics.Direction
