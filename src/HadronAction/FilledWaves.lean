import HadronAction.TurnedVacuum
import E8Transitions.Filling
import E8Action.Link.HalfRate

/-!
# The filled waves are a system: where all hold comes from, and what a pion is of it

A line gives a quark no hold (`E8Action.LineWeight.no_join`). So hold comes from the filled lower waves, or from the small hold that a quark has of its own.

| Pillar | A. The room: the lower waves | B. The record: the hold, with an angle | C. The interface: a turn of the angle |
| --- | --- | --- | --- |
| Protocol | One carrier in each wave (`E8Transitions.Filling`) | The waves are filled in their own bill, all together (`VacuumRoom.seen`) | One turn at all places takes a filled wave to an empty one (`TurnedVacuum.is_a_pair`) |
| Map | Exactly the lower ones (`Filling.only_filling`) | `size`: how much the two walls are joined, for all places | It has no colour and no spin (`TurnedVacuum.no_spin`) |
| Margin | The gap over the filled waves (`VacuumRoom.least_cost`) | **Each angle costs the same, if a quark has no hold of its own** (`alike`) | **A turn is held by the own hold, and by this alone** (`turn_price`) |
| Toll | The rates of the waves | — how much hold the lines make | The own hold times the size, times `1 − cos` (`turn_price`). A slope costs its square with the decay constant |
| Governor | From the state of least phase no event goes lower (`Filling.least_filling`) | The bill of the lines does not see the angle (`TurnedVacuum.lines_same`) | **It swings at a rate whose square is this price over the stiffness** (`swings`) |
| Capacity | One half of all waves (`Filling.neutral`) | It gives way to a whole by the cost over the gap at most (`VacuumRoom.finite`) | Half of a rate for each wave of it at rest (`E8Action.HalfRate.half`) |

* `turn_price`: **turn all filled waves by `θ` at each wall. The bill goes up by the own hold `m`, times the size, times `1 − cos 2θ`.** Hops and lines give nothing, at each strength. This is exact.
* `alike`: with no own hold it costs nothing. So such a turn with a small slope is as light as one likes. **This is why a pion is light.**
* `swings`: so the square of the rate of a pion, times its stiffness, is the own hold times the size.

**So the pion measures the size of the hold.** By hand, with the rows of the pion, of its decay constant and of u and d, it is the cube of `291` MeV for a volume.

**What this asks of the lines and gives to a nucleon, by number** (`tools/vacuum_hold.py`).
* A line that acts at once makes far too little of it. But such a line breaks the speed limit for a pion (`HadronAction.TurnSpeed`), so this number is of the wrong bill. The entry `—` in the table is open.
* **Put this hold and this stiffness in, and the join of a quark in a nucleon is `0.51` to `0.59`**, for each form of the hold that was tried and each price of a line between `420` and `460` MeV. With no nucleon put in. Lines alone gave `0.25`, and `0.715` is asked for. So `g_A` is `1.07` to `1.15` for `1.275`.
* The gap to the Δ is then `60` to `70` MeV for `294`. The better number of `EvenSplit` was for quarks with too little hold.

**Limits.** The turn is alike at all places; for one that is not see `TurnSpeed`. In the numbers for a nucleon the line still acts at once. The stiffness is a row and is not derived here. The price of a line is measured. `no_twist` says that the state is not turned to begin with.
-/

noncomputable section
namespace HadronAction.FilledWaves
open Matrix Finset VacuumRoom TurnedVacuum E8Action.ConcreteFermion E8Transitions

variable {X : Type} [Fintype X] [DecidableEq X]

/-- How much the two walls are joined, for all places. -/
def size (P : Matrix (X × Fin 4) (X × Fin 4) ℂ) : ℝ := ∑ x, (beta * block P x x).trace.re

/-- The part of the join that is turned. -/
def twist (P : Matrix (X × Fin 4) (X × Fin 4) ℂ) : ℂ := ∑ x, (beta * gamma * block P x x).trace

theorem all_trace (u : Spin) (P : Matrix (X × Fin 4) (X × Fin 4) ℂ) : (all u * P).trace = ∑ x, (u * block P x x).trace := by
  simp [Matrix.trace, all, block, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq]

theorem all_mul (u w : Spin) : (all u * all w : Matrix (X × Fin 4) (X × Fin 4) ℂ) = all (u * w) := by
  ext ⟨x, s⟩ ⟨y, t⟩
  simp only [all, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

omit [Fintype X] in
theorem all_back (u : Spin) : (all u : Matrix (X × Fin 4) (X × Fin 4) ℂ)ᴴ = all uᴴ := by
  ext ⟨x, s⟩ ⟨y, t⟩
  simp only [all, conjTranspose_apply, Matrix.of_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

theorem one_turn (θ : ℝ) : (WallTurn.walls θ)ᴴ * WallTurn.walls θ = 1 := by
  rw [WallTurn.back, WallTurn.add]; simp [WallTurn.walls]

/-- **What a turn of all filled waves costs.** `M` is all that does not see the turn: the hops. The lines are in the bill with any price `V`. -/
theorem turn_price (θ m : ℝ) (V : X → X → ℝ) {M : Matrix (X × Fin 4) (X × Fin 4) ℂ} (P : Matrix (X × Fin 4) (X × Fin 4) ℂ)
    (blind : (all (WallTurn.walls θ))ᴴ * M * all (WallTurn.walls θ) = M) (no_twist : twist P = 0) :
    bill (M + all ((m : ℂ) • beta)) (fun a b => V a.1 b.1) (all (WallTurn.walls θ) * P * (all (WallTurn.walls θ))ᴴ) - bill (M + all ((m : ℂ) • beta)) (fun a b => V a.1 b.1) P =
      m * (1 - Real.cos (2 * θ)) * -size P := by
  rw [only_hold (one_turn θ) V _ P blind, all_back, all_mul, all_mul, sub_mul, trace_sub, all_trace, all_trace, Complex.sub_re]
  have e : (WallTurn.walls θ)ᴴ * ((m : ℂ) • beta) * WallTurn.walls θ = ((m * Real.cos (2 * θ) : ℝ) : ℂ) • beta + ((m : ℂ) * (Complex.I * Real.sin (2 * θ))) • (beta * gamma) := by
    rw [mul_smul_comm, smul_mul_assoc, WallTurn.hold_turned]
    simp only [WallTurn.walls, mul_add, mul_smul_comm, mul_one, smul_add, smul_smul]
    push_cast; rfl
  have t : ∑ x, ((WallTurn.walls θ)ᴴ * ((m : ℂ) • beta) * WallTurn.walls θ * block P x x).trace = ((m * Real.cos (2 * θ) : ℝ) : ℂ) * ∑ x, (beta * block P x x).trace + ((m : ℂ) * (Complex.I * Real.sin (2 * θ))) * twist P := by
    simp only [e, add_mul, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul, sum_add_distrib, ← mul_sum, twist]
  rw [t, no_twist, mul_zero, add_zero]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, ← mul_sum, Complex.re_ofReal_mul, Complex.re_sum, size]
  ring

/-- **With no own hold each angle costs the same.** -/
theorem alike (θ : ℝ) (V : X → X → ℝ) {M : Matrix (X × Fin 4) (X × Fin 4) ℂ} (P : Matrix (X × Fin 4) (X × Fin 4) ℂ)
    (blind : (all (WallTurn.walls θ))ᴴ * M * all (WallTurn.walls θ) = M) (no_twist : twist P = 0) :
    bill M (fun a b => V a.1 b.1) (all (WallTurn.walls θ) * P * (all (WallTurn.walls θ))ᴴ) = bill M (fun a b => V a.1 b.1) P := by
  have h := turn_price θ 0 V P blind no_twist
  have z : (all (((0 : ℝ) : ℂ) • beta) : Matrix (X × Fin 4) (X × Fin 4) ℂ) = 0 := by ext a b; simp [all]
  rw [z, add_zero, zero_mul, zero_mul] at h
  linarith

/-- **The rate of a small turn.** The angle `φ` has the stiffness `f²` and the price `c (1 − cos φ)`. Its way through time, `f² φ'' = −c sin φ`, is for small angles a swing with the rate `r` exactly if `f² r² = c`. -/
theorem swings {f c r a : ℝ} (ha : a ≠ 0) : (∀ t : ℝ, f ^ 2 * (-(r ^ 2) * (a * Real.cos (r * t))) = -c * (a * Real.cos (r * t))) ↔ f ^ 2 * r ^ 2 = c := by
  constructor
  · intro h
    have := h 0
    simp only [mul_zero, Real.cos_zero, mul_one] at this
    have k : a * (f ^ 2 * r ^ 2 - c) = 0 := by linear_combination -this
    linarith [(mul_eq_zero.1 k).resolve_left ha]
  · intro h t; rw [← h]; ring

/-- The price of a small turn starts with the square: between `c φ²/2 − c φ⁴/24` and `c φ²/2`. -/
theorem small {c φ : ℝ} (hc : 0 ≤ c) : c * (1 - Real.cos φ) ≤ c * φ ^ 2 / 2 := by
  have := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := φ)) hc
  linarith

end HadronAction.FilledWaves
