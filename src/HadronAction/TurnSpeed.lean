import HadronAction.FilledWaves

/-!
# A turn that goes from place to place, and how fast it may go

`FilledWaves` turns all places alike. Here each place has a turn of its own.

* `lines_blind`: **a line does not see it**, for each price `V`. `only_hops`: so all that a slope of the angle costs is paid by the hops.
* A wave of such turns has two stiffnesses: `a` for a change with time and `b` for a change with place, and `c` holds it. Its rate is `√((b k² + c)/a)` (`rate`, `speed`).
* `limit`: **it keeps the speed of light for each length of the wave exactly if `b ≤ a`.** `one_number`: it has the bill of a record at rest with one speed for all exactly if `a = b`. Then its rate at rest is `√(c/a)`, the one of `FilledWaves.swings`.

**So the filled waves have to answer to time as they do to place. This is a test for each bill of the vacuum, and no measured number is in it.**

**By number** (`tools/vacuum_speed.py`), in units of the root of the price `s` of a line, `440` MeV by hand:

| Bill of the filled waves | Decay constant from time | From place | The cube root of the size over the decay constant |
| --- | --- | --- | --- |
| A line that acts at once | `11` MeV | `53` MeV | `9` |
| Time and place alike, line and pull with one strength | `27` to `36` MeV | the same | `3.6` to `3.9` |
| The same with three to four times the line | `54` to `80` MeV | the same | `3.1` to `3.5` |
| Asked for by the rows of the pion | `92` MeV | the same | `3.2` |

* **A line that acts at once fails the test.** There the light pair goes at nearly five times the speed of light. So the size of its hold says nothing about the size of the true one. A changed price of the line can not mend this, for the last column has no unit.
* **The weight of a line (`E8Action.LineWeight`), put in to first order in the speeds, is no way out.** The filled state is then not the least one: a turn with a slope in time has a wave with a price below zero.
* **With time and place alike the last column is about right, and no row of the pion went in.** What is left is one factor for all: each momentum is too low by `2.3` to `3.4`.

**With real links** (`tools/filled_waves.py`): no line that acts at once and no cut. A first look, with 24 draws and links of half a fermi, gives a size with the cube root `170` to `180` MeV, where `291` is asked for and the line that acts at once gives `100`. The counts of `0`, `1` and `2` unpaired waves agree on it. These links are far too coarse for an answer.

**Limits.** The angles are small. That the numbers `a` and `b` are the only ones is so for long waves. In the table with time and place alike the line is cut off at a length, `1/μ` with `μ` from `0.1` to `0.3`, and this length is not derived. The numbers for the decay constant there leave out a part, by the usual sum.
-/

noncomputable section
namespace HadronAction.TurnSpeed
open Matrix Finset VacuumRoom TurnedVacuum E8Action.ConcreteFermion E8Transitions

section places
variable {X : Type} [Fintype X] [DecidableEq X]

/-- A turn `u x` at each place `x`. -/
def each (u : X → Spin) : Matrix (X × Fin 4) (X × Fin 4) ℂ := Matrix.of fun a b => if a.1 = b.1 then u a.1 a.2 b.2 else 0

theorem block_each (u : X → Spin) (Q : Matrix (X × Fin 4) (X × Fin 4) ℂ) (x y : X) : block (each u * Q * (each u)ᴴ) x y = u x * block Q x y * (u y)ᴴ := by
  ext s t
  simp [each, block, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, apply_ite, Finset.sum_ite_eq]

/-- **A line does not see a turn that differs from place to place.** -/
theorem lines_blind {u : X → Spin} (one : ∀ x, (u x)ᴴ * u x = 1) (V : X → X → ℝ) (Q : Matrix (X × Fin 4) (X × Fin 4) ℂ) :
    lines (fun a b => V a.1 b.1) (each u * Q * (each u)ᴴ) = lines (fun a b => V a.1 b.1) Q := by
  have sum (R : Matrix (X × Fin 4) (X × Fin 4) ℂ) : ∑ a, ∑ b, V a.1 b.1 * ‖R a b‖ ^ 2 = ∑ x, ∑ y, V x y * (block R x y * (block R x y)ᴴ).trace.re := by
    simp only [← common, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  have same (x y : X) : (u x * block Q x y * (u y)ᴴ * (u x * block Q x y * (u y)ᴴ)ᴴ).trace = (block Q x y * (block Q x y)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      show u x * block Q x y * (u y)ᴴ * (u y * ((block Q x y)ᴴ * (u x)ᴴ)) = u x * block Q x y * ((u y)ᴴ * u y) * (block Q x y)ᴴ * (u x)ᴴ by noncomm_ring,
      one, mul_one, trace_mul_comm, ← mul_assoc, ← mul_assoc, one, one_mul]
  unfold lines
  rw [sum, sum]
  simp only [block_each, same]

/-- **So only the rest of the bill can see it**: with no own hold, the hops. -/
theorem only_hops {u : X → Spin} (one : ∀ x, (u x)ᴴ * u x = 1) (V : X → X → ℝ) (M P : Matrix (X × Fin 4) (X × Fin 4) ℂ) :
    bill M (fun a b => V a.1 b.1) (each u * P * (each u)ᴴ) - bill M (fun a b => V a.1 b.1) P = (((each u)ᴴ * M * each u - M) * P).trace.re := by
  have t : (M * (each u * P * (each u)ᴴ)).trace = (((each u)ᴴ * M * each u) * P).trace := by
    rw [show M * (each u * P * (each u)ᴴ) = (M * each u * P) * (each u)ᴴ by noncomm_ring, trace_mul_comm]
    congr 1; noncomm_ring
  unfold bill
  rw [lines_blind one, t, sub_mul, trace_sub, Complex.sub_re]
  ring

end places

variable {a b c : ℝ}

/-- The rate of a wave of turns with `k` for its slope: `a` times its square is `b k² + c`. -/
def rate (a b c k : ℝ) : ℝ := √((b * k ^ 2 + c) / a)

/-- How fast such a wave goes: what its rate gains with the slope. -/
def speed (a b c k : ℝ) : ℝ := b * k / (a * rate a b c k)

theorem rate_sq (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (k : ℝ) : a * rate a b c k ^ 2 = b * k ^ 2 + c := by
  rw [rate, Real.sq_sqrt (by positivity)]; field_simp

theorem rate_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) {k : ℝ} (hk : 0 < k) : 0 < rate a b c k := Real.sqrt_pos.2 (by positivity)

theorem speed_is (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) {k : ℝ} (hk : 0 < k) : HasDerivAt (rate a b c) (speed a b c k) k := by
  have inner : HasDerivAt (fun k : ℝ => (b * k ^ 2 + c) / a) (b * (2 * k) / a) k := by
    simpa using (((hasDerivAt_pow 2 k).const_mul b).add_const c).div_const a
  have h := inner.sqrt (by positivity)
  have p := rate_pos ha hb hc hk
  refine h.congr_deriv ?_
  change b * (2 * k) / a / (2 * rate a b c k) = _
  unfold speed; field_simp

/-- **No wave of turns is faster than light exactly if the stiffness for place is at most the one for time.** -/
theorem limit (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : (∀ k, 0 < k → speed a b c k ≤ 1) ↔ b ≤ a := by
  have key {k : ℝ} (hk : 0 < k) : speed a b c k ≤ 1 ↔ b * (b - a) * k ^ 2 ≤ a * c := by
    have p := rate_pos ha hb hc hk
    rw [speed, div_le_one (by positivity), ← abs_of_pos (show 0 < b * k by positivity), ← abs_of_pos (show 0 < a * rate a b c k by positivity), ← sq_le_sq]
    have := rate_sq ha hb hc k
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    by_contra! n
    have d : 0 < b * (b - a) := mul_pos hb (sub_pos.2 n)
    have q : 0 < a * c / (b * (b - a)) + 1 := by positivity
    have := (key (Real.sqrt_pos.2 q)).1 (h _ (Real.sqrt_pos.2 q))
    rw [Real.sq_sqrt q.le, mul_add, mul_div_cancel₀ _ d.ne'] at this
    linarith
  · intro h k hk
    refine (key hk).2 (le_trans ?_ (mul_nonneg ha.le hc))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.2 h)) (sq_nonneg k)

/-- **It has the bill of a record with the common speed exactly if the two are one number.** -/
theorem one_number (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : (∃ m : ℝ, ∀ k, rate a b c k ^ 2 = k ^ 2 + m ^ 2) ↔ a = b := by
  constructor
  · rintro ⟨m, h⟩
    have h0 := rate_sq ha hb hc 0
    have h1 := rate_sq ha hb hc 1
    rw [h] at h0 h1
    linarith
  · rintro rfl
    refine ⟨√(c / a), fun k => ?_⟩
    rw [rate, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp

end HadronAction.TurnSpeed
