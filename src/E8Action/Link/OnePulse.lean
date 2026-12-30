import PersistenceMechanics.KeptMove
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Which law keeps the bill?

A tick keeps a phase only up to a whole turn, so an event could gain a whole turn of the bill, or lose one, and the clock would not show it. This module says what keeps the bill, and so has no such slip.

**1. A step that must hop can not** (`forced_or_kept`). Let each tick move each carrier by one hop. Then the sign of its place changes at each tick, `Γ U = −U Γ`, and each event has a mirror. Let a bill be kept, let it be equal on the two sides of an event, and let it differ by whole turns on the two sides of the mirror. **Then the event does not happen.** So with the phases of the waves as the bill, three things do not go together: a hop at each tick, light that goes over to a pair, and a kept bill. One has to go, and it is the hop at each tick.

**2. All at once** (`pulse`). Let the turn, the hop and the prices act together, as one pulse `exp(−i H)` of one total `H`, and not one after the other.
* `pulse_keeps`: `H` is kept exactly. It has the work of the hop in it, and not only the bills of the parts.
* `pulse_unitary`: nothing is lost.
* `no_whole_turn`: so an event that gains or loses whole turns of `H` has the amplitude zero (`full_turn_zero`).
* `field_refuses`: let `H = W + M` with `W` the price of the field. Then the mean of `W` never changes by more than twice the bound of `M`, for all time. **So the field can refuse.** A step that does the turn, the hop and the prices one after the other has no such bound (git: `PulseBalance.no_balance` at `d30e8b61`).
* The same line with `W` the bills of the free parts and `M` the interaction: the bills of the parts move back and forth by at most `2B`, and **they never build up to a whole turn** if the interaction is small.
* Two waves of light go over to a pair in it (`E8Transitions.PulseShare.some_tick`).

**What speaks for it.** The reflections of E8 do not commute, and no order of them is fair (`E8Transitions.ClockStep.only_idle`). One pulse needs no order. **This is no proof that E8 has it.**

**What it costs.** One pulse can go more than one place in a tick. So the speed limit of one hop is not strict, but what is past it falls off fast (`E8Transitions.Reach.far_pulse`).

**What E8 has to say** (`E8Transitions.ClockStep`). A hop by a forward root is a tick itself. It goes on by one, and only opposite hops come back (`ParticleSubstrate.ForwardTicks.only_hops_return`), so it is forced and 1 applies. But E8 has twelve roots that move in space and do not move the clock. A pulse of these, with one forward step that all take, keeps the total and lets the clock go on by exactly one.

**3. Go only if it is paid** (`PersistenceMechanics.KeptMove`). A step may also try a hop and do it only if a sharp bill stays the same. This is strict and local, and it closes the slip too.
* `hop_is_odd`: but one hop changes `Σ n²` by an odd number, and a square changes it by an even one (`square_is_even`). **So squares alone never pay for a hop.** A single charge then needs a store of its own.
* `two_hops_pay`: two hops can pay for each other, exactly if one goes up from `n` and the other from `−n − 1`. So a neutral pair can move where a single charge can not.
* A bill that is sharp on the numbers of the links has no room for the phases of the loops, and so none for light.

**Premises.** Finitely many states. The numbers of the links have no end, so for them this is about each finite range.
-/

noncomputable section
namespace E8Action.OnePulse
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. A step that must hop -/

/-- **A forced hop, an event and a kept bill do not go together.** `a` goes over to `b`, and `Γ` is the sign of the place. -/
theorem forced_or_kept {H U Γ : Matrix ι ι ℂ} (kept : H * U = U * H) (unit : Γᴴ * Γ = 1) (forced : Γ * U = -(U * Γ)) {a b : ι → ℂ} {F : ℝ} {m : ℤ} (hm : m ≠ 0)
    (before : H *ᵥ (Γ *ᵥ a) = (F : ℂ) • (Γ *ᵥ a)) (after : star (Γ *ᵥ b) ᵥ* H = ((F + 2 * Real.pi * m : ℝ) : ℂ) • star (Γ *ᵥ b)) : star b ⬝ᵥ (U *ᵥ a) = 0 := by
  have h : star (Γ *ᵥ b) ⬝ᵥ ((H * U) *ᵥ (Γ *ᵥ a)) = star (Γ *ᵥ b) ⬝ᵥ ((U * H) *ᵥ (Γ *ᵥ a)) := by rw [kept]
  rw [← mulVec_mulVec, ← mulVec_mulVec, before, mulVec_smul, dotProduct_smul, dotProduct_mulVec, after, smul_dotProduct] at h
  have z : (2 * Real.pi * m : ℂ) * (star (Γ *ᵥ b) ⬝ᵥ (U *ᵥ (Γ *ᵥ a))) = 0 := by
    push_cast at h; simp only [smul_eq_mul] at h; linear_combination h
  have p : (2 * Real.pi * m : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) (Int.cast_ne_zero.2 hm)
  have y := (mul_eq_zero.1 z).resolve_left p
  have e : star (Γ *ᵥ b) ⬝ᵥ (U *ᵥ (Γ *ᵥ a)) = -(star b ⬝ᵥ (U *ᵥ a)) := by
    have : U * Γ = -(Γ * U) := by rw [forced, neg_neg]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, this, Matrix.mul_neg, ← Matrix.mul_assoc, unit, Matrix.one_mul, neg_mulVec, dotProduct_neg]
  rw [e] at y
  exact neg_eq_zero.1 y

/-! ## 2. All at once -/

/-- **An event that gains a whole turn of a kept bill has the amplitude zero.** The bill has all the work of links and matter in it. -/
theorem full_turn_zero {ι : Type*} [Fintype ι] (H U : Matrix ι ι ℂ)
    (bra ket : ι → ℂ) (E : ℝ) (comm : H * U = U * H)
    (initial : H *ᵥ ket = (E : ℂ) • ket)
    (final : bra ᵥ* H = ((E + 2 * Real.pi : ℝ) : ℂ) • bra) :
    bra ⬝ᵥ (U *ᵥ ket) = 0 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => bra ⬝ᵥ (M *ᵥ ket)) comm
  change bra ⬝ᵥ ((H * U) *ᵥ ket) = bra ⬝ᵥ ((U * H) *ᵥ ket) at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, initial, mulVec_smul, dotProduct_smul,
      dotProduct_mulVec, final, smul_dotProduct] at h
  push_cast at h
  apply (mul_eq_zero.mp (show (2 * (Real.pi : ℂ)) * (bra ⬝ᵥ (U *ᵥ ket)) = 0 by
    linear_combination h)).resolve_left
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)


/-- One tick as one pulse of the total `H`. -/
def pulse (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := NormedSpace.exp ((-Complex.I) • H)

/-- **The total is kept.** -/
theorem pulse_keeps (H : Matrix ι ι ℂ) : H * pulse H = pulse H * H :=
  (((Commute.refl H).smul_right (-Complex.I)).exp_right).eq

/-- **Nothing is lost.** -/
theorem pulse_unitary {H : Matrix ι ι ℂ} (h : Hᴴ = H) : (pulse H)ᴴ * pulse H = 1 := by
  have a : (pulse H)ᴴ = NormedSpace.exp (Complex.I • H) := by
    rw [pulse, ← Matrix.exp_conjTranspose, conjTranspose_smul, h]; simp
  rw [a, pulse, ← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _), ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- **No whole turn.** `full_turn_zero` holds for one pulse, with the total itself as the bill. -/
theorem no_whole_turn (H : Matrix ι ι ℂ) : Commute H (pulse H) := pulse_keeps H

/-- The mean of a bill in a state. -/
def mean (A : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ := star ψ ⬝ᵥ (A *ᵥ ψ)

/-- The mean of the total is the same after each number of ticks. -/
theorem mean_kept {H : Matrix ι ι ℂ} (h : Hᴴ = H) (ψ : ι → ℂ) (n : ℕ) : mean H ((pulse H ^ n) *ᵥ ψ) = mean H ψ := by
  have c : H * pulse H ^ n = pulse H ^ n * H := (Commute.pow_right (pulse_keeps H) n).eq
  have u : (pulse H ^ n)ᴴ * pulse H ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have c' : H * pulse H ^ n = pulse H ^ n * H := (Commute.pow_right (pulse_keeps H) n).eq
      rw [pow_succ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (pulse H ^ n), ih c', Matrix.one_mul, pulse_unitary h]
  rw [mean, mean, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, c, ← Matrix.mul_assoc, u, Matrix.one_mul]

/-- **The field can refuse.** `W` is the price of the field and `M` all the rest, with a mean of at most `B`. Then the work of the field is never more than `2B`, for all time and for each price of the field. -/
theorem field_refuses {W M : Matrix ι ι ℂ} (h : (W + M)ᴴ = W + M) {ψ : ι → ℂ} {B : ℝ} (small : ∀ n : ℕ, ‖mean M ((pulse (W + M) ^ n) *ᵥ ψ)‖ ≤ B) (n : ℕ) :
    ‖mean W ((pulse (W + M) ^ n) *ᵥ ψ) - mean W ψ‖ ≤ 2 * B := by
  have k := mean_kept h ψ n
  have s (φ : ι → ℂ) : mean (W + M) φ = mean W φ + mean M φ := by simp only [mean, add_mulVec, dotProduct_add]
  rw [s, s] at k
  have e : mean W ((pulse (W + M) ^ n) *ᵥ ψ) - mean W ψ = mean M ψ - mean M ((pulse (W + M) ^ n) *ᵥ ψ) := by linear_combination k
  have z := small 0
  rw [pow_zero, one_mulVec] at z
  rw [e]
  linarith [norm_sub_le (mean M ψ) (mean M ((pulse (W + M) ^ n) *ᵥ ψ)), small n]

/-! ## 3. Go only if it is paid -/

/-- **One hop changes the squares of the numbers by an odd amount.** -/
theorem hop_is_odd (n : ℤ) : Odd ((n + 1) ^ 2 - n ^ 2) ∧ Odd ((n - 1) ^ 2 - n ^ 2) := ⟨⟨n, by ring⟩, ⟨-n, by ring⟩⟩

/-- **A square changes them by an even amount.** It takes one unit up on two links and down on two. -/
theorem square_is_even (a b c e : ℤ) : Even ((a + 1) ^ 2 - a ^ 2 + ((b + 1) ^ 2 - b ^ 2) + ((c - 1) ^ 2 - c ^ 2) + ((e - 1) ^ 2 - e ^ 2)) := ⟨a + b - c - e + 2, by ring⟩

/-- **Two hops pay for each other** exactly if the one goes up from `n` and the other from `−n − 1`. -/
theorem two_hops_pay (n m : ℤ) : (n + 1) ^ 2 - n ^ 2 + ((m + 1) ^ 2 - m ^ 2) = 0 ↔ m = -n - 1 := by
  constructor
  · intro h; linarith
  · rintro rfl; ring

end E8Action.OnePulse
