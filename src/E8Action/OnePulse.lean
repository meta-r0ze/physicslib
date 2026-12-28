import E8Action.PulseBalance
import E8Action.Circulation
import PersistenceMechanics.KeptMove
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Which law keeps the bill?

`E8Transitions.WholeTurnSlip`: a vacuum that lasts asks for a law that closes the whole-turn slip. `PulseBalance`: the step in ordered parts (turn, hop, prices) keeps no additive bill. This module says what can keep one.

**1. A step that must hop can not** (`forced_or_kept`). Let each tick move each carrier by one hop. Then the sign of its place changes at each tick, `Γ U = −U Γ`, and each event has a mirror. Let a bill be kept, let it be equal on the two sides of an event, and let it differ by whole turns on the two sides of the mirror. **Then the event does not happen.** So with the phases of the waves as the bill, three things do not go together: a hop at each tick, light that goes over to a pair, and a kept bill. One has to go, and it is the hop at each tick.

**2. All at once** (`pulse`). Let the turn, the hop and the prices act together, as one pulse `exp(−i H)` of one total `H`, and not one after the other.
* `pulse_keeps`: `H` is kept exactly. It has the work of the hop in it, and not only the bills of the parts.
* `pulse_unitary`: nothing is lost.
* `no_whole_turn`: so an event that gains or loses whole turns of `H` has the amplitude zero (`PulseBalance.full_turn_zero`).
* `field_refuses`: let `H = W + M` with `W` the price of the field. Then the mean of `W` never changes by more than twice the bound of `M`, for all time. **So the field can refuse.** This is what `PulseBalance.no_balance` shows to be missing in the ordered step.
* The same line with `W` the bills of the free parts and `M` the interaction: the bills of the parts move back and forth by at most `2B`, and **they never build up to a whole turn** if the interaction is small.
* `at_rest`: matter lives in it. With the six reflections at the price `t` and the hop at the price `s`, the states at rest have the rates `6t + s`, `s` and `2t − s`. The sum and the odd ones meet at `s = −2t`. Near this, by number (`tools/one_pulse.py`), there is matter with the mass `|2t + s|` and a round cone at long waves.
* By number, two waves of light go over to a pair in it.

**What speaks for it.** The six reflections of the pulse of E8 do not commute, and `PortCoin.pulse` takes them all at one price at once. The ordered step then puts the hop and the prices after it, and this order is a choice (`PulseBalance`). One pulse needs no order. **This is no proof that E8 has it.**

**What it costs.** One pulse can go more than one place in a tick. A hop done twice comes back, so there must be a turn between: two places have an amplitude of the order `s² t/6`. So the speed limit of one hop is not strict, but what is past it falls off fast. The cone of matter has the speed `|s|/√3` and not `1/√3`. So the price of light has a new window, and what is read from the speed `1/√3` has to be read again. `α` is not touched here. The odd states across the way of the wave stay slow, as in the pulse of E8 before.

**What E8 has to say.** Each root that a tick can take moves the clock by one, and only opposite hops come back (`ParticleSubstrate.ForwardTicks.only_hops_return`). That forbids a stay in a step of one hop (`StayStep.addressed_iff`). One pulse is reversible with any addresses, since `pulse_unitary` asks only that each hop has its way back. But in it the number of hops in a tick is not fixed. **So the clock of E8 can not be the count of hops.** If each tick must take exactly one root that hops, no bill is kept, by 1.

**3. Go only if it is paid** (`PersistenceMechanics.KeptMove`). A step may also try a hop and do it only if a sharp bill stays the same. This is strict and local, and it closes the slip too.
* `hop_is_odd`: but one hop changes `Σ n²` by an odd number, and a square changes it by an even one (`square_is_even`). **So squares alone never pay for a hop.** A single charge then needs a store of its own.
* `two_hops_pay`: two hops can pay for each other, exactly if one goes up from `n` and the other from `−n − 1`. So a neutral pair can move where a single charge can not.
* A bill that is sharp on the numbers of the links has no room for the phases of the squares. So the light of `TickLight` is not in it.

**Premises.** Finitely many states. The numbers of the links have no end, so for them this is about each finite range (`E8Action.FiniteLink`).
-/

noncomputable section
namespace E8Action.OnePulse
open Matrix JointStep PortCoin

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

/-- **No whole turn.** `PulseBalance.full_turn_zero` holds for one pulse, with the total itself as the bill. -/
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

/-- The total of the six ways at the momentum zero: the reflections at the price `t` and the hop at the price `s`. -/
def rest (t s : ℝ) : Matrix Way Way ℂ := (t : ℂ) • PortCoin.gram + (s : ℂ) • hopDir 0

/-- **The rates at rest**: the sum of the ways, what is even with the sum zero, and what is odd. -/
theorem at_rest (t s : ℝ) : rest t s = coin ((6 * t + s : ℝ) : ℂ) (s : ℂ) ((2 * t - s : ℝ) : ℂ) := by
  have f : hopDir 0 = coin 1 1 (-1) := by
    rw [← onward_is]
    ext a b
    simp [hopDir, onward, ph]
  ext a b
  rw [rest, gram_is, f, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  change (t : ℂ) * ((6 - 0) / 6 + (if a = b then (0 + 2) / 2 else 0) + if a = JointStep.flip b then (0 - 2) / 2 else 0) + (s : ℂ) * ((1 - 1) / 6 + (if a = b then (1 + -1) / 2 else 0) + if a = JointStep.flip b then (1 - -1) / 2 else 0) = (((6 * t + s : ℝ) : ℂ) - s) / 6 + (if a = b then ((s : ℂ) + ((2 * t - s : ℝ) : ℂ)) / 2 else 0) + if a = JointStep.flip b then ((s : ℂ) - ((2 * t - s : ℝ) : ℂ)) / 2 else 0
  push_cast
  split_ifs <;> ring

/-- The sum and the odd states have the same rate exactly at `s = −2t`. The half of the difference is the mass. -/
theorem no_mass_iff (t s : ℝ) : 6 * t + s = 2 * t - s ↔ s = -(2 * t) := by constructor <;> intro h <;> linarith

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
