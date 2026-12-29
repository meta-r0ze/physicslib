import E8Transitions.OneNumber
import E8Action.Link.WholeRate

/-!
# Is the strength of the links the impedance?

`OneNumber` leaves one number for the links, the strength `α`: the pull of two unit charges over the speed. `E8Substrate.causalCoupling` is `1/Z`, with `Z` the number of transitions for one cycle of a minimal defect. Are the two one number?

**What the strength says, in a form that `Z` can be held against.** `crossings`: while light goes once from one charge to the other, the pull turns their phase by `α`, at each distance. So it takes `1/α` crossings for one whole event, a phase of one. `as_impedance`: if `α` is `1/Z`, this is `Z` crossings. **So the reading is: one event of the pull costs as many crossings as a minimal defect takes transitions.** Both count what one registration takes. This is a reading and no proof.

**One line-up, and why it is no proof.** `own_length`: at the own length of a minimal defect two unit charges pull each other by `α Z` events in a refresh. A charged record pays one event for a refresh for its electric reading (HadronConstants, `CompositeTemplate`). If this is that pull, then `α = 1/Z`. **But it is not exact.** At this distance the vacuum yields less than far away, and the pull is `1.0055` events and not `1` (`tools/link_screening.py`, one kind of light matter). The far pull is what the measured strength fits, to nine places. So this reading is good to half a percent, and it can not be the reason. No single term of `Z` names a link or a distance: each is a count for one defect in one cycle.

**No proof is in the repo.** Each place that puts them together does it by the line `e² = 4π α` (`E8Constants.ChainCouplings.chain_calibration`, `E8Action.WholeRate.unit_of`, `OneNumber.alpha`). `same_reading`: the step in order and the one pulse take it in the same way. `natural`: with the speed as the unit the number has the price `8π α` and the flux `1/(4π α)`, which is the `1/e²` of `ChainCouplings`.

**There are two strengths, and only one can be `1/Z`.** The lower waves of matter are full. A field mixes the upper waves in, so the vacuum yields a little, and far away a charge pulls less than the price on its links says.
* `yields`: the bill of a full lower wave goes down with the square of the field. `far_less`: so the far strength is the smaller one: `1/α_far = 1/α + s` with `s > 0`.
* By number (`tools/link_screening.py`), for one kind of matter of one unit of charge and small mass, `s = 0.451 + (2/3π) log (1/m)`, with `m` in prices of a hop. At `m = 1` it is `0.33`.
* `not_both`: so if one of the two is `1/Z`, the other is not.

**Which one?** `E8Constants` holds `1/Z` against the strength measured at rest (`E8Constants.ReadoutScales`), and this is the far one. A minimal defect is a whole record with all that goes with it. So the reading is `α_far = 1/Z`, and the price on the links is then a little stronger. Each further kind of charged matter adds to `s`. **The value of `α` is not changed by this.** The bound pair of `OneNumber.pair_level` is wide, so its strength is the far one too.
-/

noncomputable section
namespace E8Transitions.TwoStrengths
open Real OneNumber

/-- The pace of light, for the price `c` of a hop. -/
def pace (c : ℝ) : ℝ := 4 * √2 * c

theorem pace_pos {c : ℝ} (hc : 0 < c) : 0 < pace c := by
  have : 0 < √2 := Real.sqrt_pos.2 two_pos
  unfold pace; positivity

/-- **The pull turns the phase by `α` while light goes across once**, at each distance `r`. The pull is `e/(8π r)` for each tick, and light needs `r / pace` ticks. -/
theorem crossings {e c r : ℝ} (hc : 0 < c) (hr : 0 < r) : e / (8 * π * r) * (r / pace c) = alpha e c := by
  have := (pace_pos hc).ne'
  unfold alpha; unfold pace at *; field_simp

/-- **With `α = 1/Z` one event takes `Z` crossings.** -/
theorem as_impedance {e c r : ℝ} (hc : 0 < c) (hr : 0 < r) (reading : alpha e c = E8Substrate.causalCoupling) : E8Substrate.geometricIndex * (e / (8 * π * r) * (r / pace c)) = 1 := by
  have g : E8Substrate.geometricIndex ≠ 0 := by have := E8Substrate.geometricIndex_bounds.1; intro h; rw [h] at this; norm_num at this
  rw [crossings hc hr, reading, E8Substrate.causalCoupling, mul_one_div, div_self g]

/-- **At the own length of a minimal defect.** Let a defect have the bill `Z` for a refresh of `Δ` ticks. Its own length is how far light goes while its phase turns by one. Two unit charges at this distance pull each other by `α Z` in a refresh. So this is one event exactly if `α = 1/Z`. -/
theorem own_length {e c Z Δ : ℝ} (hc : 0 < c) (hZ : 0 < Z) (hΔ : 0 < Δ) : Δ * (e / (8 * π * (pace c / (Z / Δ)))) = alpha e c * Z ∧ (Δ * (e / (8 * π * (pace c / (Z / Δ)))) = 1 ↔ alpha e c = 1 / Z) := by
  have p := (pace_pos hc).ne'
  have k : Δ * (e / (8 * π * (pace c / (Z / Δ)))) = alpha e c * Z := by
    unfold alpha; unfold pace at *; field_simp
  exact ⟨k, by rw [k, eq_div_iff hZ.ne']⟩

/-- **The prices with the speed as the unit.** -/
theorem natural {e b c : ℝ} (he : 0 < e) (fast : e * b = 64 * c ^ 2) (unit : pace c = 1) : e = 8 * π * alpha e c ∧ b = 1 / (4 * π * alpha e c) := by
  have s : 0 < √2 := Real.sqrt_pos.2 two_pos
  have p := Real.pi_pos
  have ss : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have a : alpha e c = e / (8 * π) := by unfold alpha; rw [show 4 * √2 * c = 1 from unit, mul_one]
  have cc : 32 * c ^ 2 = 1 := by
    have := congrArg (· ^ 2) unit
    simp only [pace, mul_pow, ss] at this; linarith
  refine ⟨by rw [a]; field_simp, ?_⟩
  rw [a, eq_div_iff (by positivity)]; field_simp; linarith

/-- **The two steps read the strength alike**: the pull over what light turns by, on each its own links. -/
theorem same_reading (α : ℝ) {c : ℝ} (hc : 0 < c) : E8Action.WholeRate.strength (E8Action.WholeRate.unitOf α) = α ∧ alpha (32 * √2 * π * c * α) c = α := by
  refine ⟨E8Action.WholeRate.unit_of α, ?_⟩
  have s : 0 < √2 := Real.sqrt_pos.2 two_pos
  have p := Real.pi_pos
  unfold alpha; field_simp; ring

/-- **A full lower wave yields.** Its rate is `−ω`, the upper one has `ω`, and the field mixes them with the strength `d f`. The lower of the two levels goes down, by the square of the field at first. -/
theorem yields {ω d f : ℝ} (hω : 0 < ω) : -√(ω ^ 2 + (d * f) ^ 2) ≤ -ω ∧ (d * f ≠ 0 → -√(ω ^ 2 + (d * f) ^ 2) < -ω) ∧ ω - (d * f) ^ 2 / (2 * ω) ≤ 2 * ω - √(ω ^ 2 + (d * f) ^ 2) := by
  refine ⟨neg_le_neg (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (d * f)])), fun h => neg_lt_neg (Real.lt_sqrt_of_sq_lt (by have := sq_pos_of_ne_zero h; linarith)), ?_⟩
  have : √(ω ^ 2 + (d * f) ^ 2) ≤ ω + (d * f) ^ 2 / (2 * ω) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : (ω + (d * f) ^ 2 / (2 * ω)) ^ 2 = ω ^ 2 + (d * f) ^ 2 + ((d * f) ^ 2 / (2 * ω)) ^ 2 := by field_simp; ring
    rw [e]; linarith [sq_nonneg ((d * f) ^ 2 / (2 * ω))]
  linarith

/-- **The far strength is the smaller one.** -/
theorem far_less {α far s : ℝ} (hα : 0 < α) (hs : 0 < s) (e : 1 / far = 1 / α + s) : 0 < far ∧ far < α := by
  have f : 0 < 1 / far := by rw [e]; positivity
  have p : 0 < far := one_div_pos.1 f
  exact ⟨p, (one_div_lt_one_div hα p).1 (by rw [e]; linarith)⟩

/-- **Not both are the impedance.** -/
theorem not_both {α far s z : ℝ} (hα : 0 < α) (hs : 0 < s) (e : 1 / far = 1 / α + s) : ¬ (α = z ∧ far = z) := fun ⟨a, b⟩ => by
  have := (far_less hα hs e).2; rw [a, b] at this; exact lt_irrefl _ this

end E8Transitions.TwoStrengths
