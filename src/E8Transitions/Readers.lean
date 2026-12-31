import E8Transitions.TwoStrengths
import E8Action.GaugePriceScale
import E8Action.LoopReading
import E8Action.Link.CoupledStep
import E8Action.Link.ReturnFlag

/-!
# The six pillars of one reading: what reads a triangle?

The system is the reading of one triangle of links in one step. Its bill sets the strength of a coupling: the more it costs to be not flat, the weaker the coupling.

| Pillar | For a reading | Where |
| --- | --- | --- |
| Protocol | To read is to compare two routes. The place to start and the way round are no events of their own | `E8Action.LoopReading.one_event` |
| Map | The reading knows if the triangle is flat. For this a reader is needed for each colour, so one whole set of them at least | `E8Action.FlatPersistence.flat_iff`, `at_most` |
| Margin | A flag is between zero and one, for each reader | `flag_range` |
| Toll | One flag counts one | `E8Action.TollAmplitude`, `E8Action.GaugePriceScale.basis_flags` |
| Governor | A new step clears the flags. The return of a link does not | `E8Action.ReturnFlag` |
| Capacity | **How many sets of readers `n` read a triangle in one step** | supplied |

**So the number of readers is the coupling, and no pillar but Capacity speaks of it.**
* `light`: `n` readers with one unit of charge give `α = 1/(4π n)`. `colour`: `n` sets of the three colours give `g² = 2/n`.
* `same_prices`: this is the same as the prices of light that come from its speed (`TwoStrengths.natural`), with the triangles that cross the clock counted (`E8Action.CoupledStep`). So two ways to the price of a link agree.
* `once_is_not_light`: **one reader gives `α = 1/(4π)`, and light has `1/Z`.** So "each triangle is read once" is no law for the strength of a link. It fails for light. Light has `Z/(4π)` readers, between `10.9` and `10.92` (`light_readers`).
* `at_most`: what the Map asks is one set or more. So `g² = 2` is the strongest that colour can be at a link, and not its value.
* `common`: **if one set of readers reads both light and colour** and is alike for all directions of E8, the bill of a direction goes as its length squared. The charge has `4/3` and a direction of colour `1/2`, so colour has the strength `8/3 · α` at a link. This is `1/51.4`, with about `8.2` sets of readers (`common_readers`).

**How many for light?** Let `k` slots of a clock fall in one step of light. Let each slot read each link once, with its two ends, so with two flags. A link is a side of eight triangles (`eight`), and they share the reading alike.
* `slots`: then a triangle has `k/4` readers, and the Map asks for `k ≥ 4`.
* `per_slot`, `is_capacity`: **with a whole refresh in a step, `k = 43`, the strength is `1/(43 π)`, exactly the Capacity term of `Z`.** Nothing about `Z` goes in: the `4` is from the triangles of D4 and the `4π` from the field around a charge.
* `rest_of_index`: the other five terms of `Z` are `1.947` to `1.948`. If `1/Z` is the strength far away, this has to be what the full lower waves of matter take away (`TwoStrengths.yields`).

**The clock is against this reading.** In E8 a step of light goes on by one slot, and not by a refresh: a forward root adds one to the reading (`ClockStep.ticked_clock`, `E8Action.CoupledStep`). Then `k = 1`, and this is not enough
(`one_slot_fails`). Longer steps do not help: put together, the links have the same bill for a weak flux (`E8Action.CoupledStep.grouped`), so a step of 43 slots gets no factor of 43 from its length.
* `one_clock`: if the clock of the links is also that of the electron, a step of `k ≥ 4` slots means at most a quarter of a link in a slot. By number the vacuum then takes `0.49` at most, and `0.05` for a whole refresh, and `1.948` is asked for
  (`tools/link_length.py`).
* So the reading is only left if each step of light is a whole refresh of a clock that the links have for themselves, with a forward root as a step of that refresh as a whole. By number this clock then does about 870 refreshes in one of the electron
  with all charged records, or `550` to `620` for links of the length of the carrier cube, where the vacuum takes `1.68` to `1.74`.
* `other_counts`: one flag for a slot, or the `32` slots with a service alone, would leave more than `36` to the vacuum.

**Premises.** The flag of `E8Action.CommonResponse`, and survival with one unit for each flag. The number `n` is a mean, so it need not be whole. `common` asks that the readers are alike for all directions of E8. That `α = 1/Z` is the strength at a link, and not only far away, is supplied (`TwoStrengths.not_both`).
-/

noncomputable section
namespace E8Transitions.Readers
open Real Matrix E8Action E8Action.CommonResponse

/-! ## Margin and Toll -/

/-- **The flag of one reader** with one unit of charge, on a triangle with the flux `θ`. -/
theorem one_flag (θ : ℝ) : stateFlag (Matrix.diagonal fun _ : Fin 1 => Complex.exp (θ * Complex.I)) (fun _ => 1) = (1 - Real.cos θ) / 2 := by
  have h : (fun _ : Fin 1 => (1 : ℂ)) - (Matrix.diagonal fun _ : Fin 1 => Complex.exp (θ * Complex.I)) *ᵥ (fun _ => 1) = fun _ => 1 - Complex.exp (θ * Complex.I) := by
    ext i; simp
  unfold stateFlag
  rw [h, Execution.ModeRecord.nsq_eq]
  simp only [Finset.univ_unique, Finset.sum_singleton, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (1 / 4) * Real.sin_sq_add_cos_sq θ

theorem flag_range (θ : ℝ) : 0 ≤ (1 - Real.cos θ) / 2 ∧ (1 - Real.cos θ) / 2 ≤ 1 := by
  constructor <;> linarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]

/-! ## The number of readers is the strength -/

/-- **Light.** A triangle with the flux `θ` has the bill `n (1 − cos θ)/2`. It is that of Maxwell exactly if `e² = 1/n` (`D4Gauge.normalization`). -/
theorem light {n e Φ : ℝ} (hn : 0 < n) (he : e ≠ 0) (hΦ : 0 < Φ) :
    n / 2 * ((1/6) * ((e/4)^2 * (192 * Φ)) / 2) / 2 = (1/4) * Φ ↔ e ^ 2 / (4 * π) = 1 / (4 * π * n) := by
  rw [D4Gauge.normalization Φ e (n / 2) he hΦ]
  have h : 0 < e ^ 2 := by positivity
  have p := pi_pos
  constructor
  · intro k
    field_simp at k ⊢
    linarith
  · intro k
    field_simp at k ⊢
    linarith

/-- **Colour.** `n` sets of readers, each with the bill `1/12` for each of the six terms of a triangle. -/
theorem colour {g S n : ℝ} (hg : g ≠ 0) (hS : S ≠ 0) (hn : 0 < n) : 2 * ((1 / g ^ 2) / 12 * S) = n / 12 * S ↔ g ^ 2 = 2 / n := by
  rw [GaugePriceScale.coupling_of_weight hg (by positivity) hS]
  constructor <;> intro h <;> rw [h] <;> field_simp <;> norm_num

/-- **The Map asks for one set at least, so `2` is the most that `g²` can be.** -/
theorem at_most {g n : ℝ} (one : 1 ≤ n) (h : g ^ 2 = 2 / n) : g ^ 2 ≤ 2 := by
  rw [h, div_le_iff₀ (by linarith)]; linarith

/-- **The prices of light from its speed are those of `n` readers.** The bill of a triangle is `n/2`. A silent one counts two times (`CoupledStep.stiffness`), and the number on a link has the price of `CoupledStep.price`. -/
theorem same_prices {a n : ℝ} (hn : 0 < n) (h : a = 1 / (4 * π * n)) : 8 * π * a = 1 / (n / 2) ∧ 1 / (4 * π * a) = 2 * (n / 2) := by
  have p := pi_pos
  rw [h]
  constructor
  · field_simp; norm_num
  · field_simp

/-- **One reader is not light.** -/
theorem once_is_not_light {a : ℝ} (small : a < 1 / 13) : a ≠ 1 / (4 * π * 1) := by
  intro h
  have : 1 / 13 < 1 / (4 * π * 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith [pi_lt_d2])
  linarith

/-- **The readers of light**, for each `Z` between `137` and `137.1`. -/
theorem light_readers {Z n : ℝ} (low : 137 < Z) (high : Z < 137.1) (hn : 0 < n) (h : 1 / Z = 1 / (4 * π * n)) : 10.9 < n ∧ n < 10.92 := by
  have p := pi_pos
  have z : Z = 4 * π * n := by
    have := congrArg (·⁻¹) h
    simpa using this
  constructor
  · by_contra c
    nlinarith [pi_lt_d4]
  · by_contra c
    nlinarith [pi_gt_d4]

/-! ## One set for both -/

/-- **If the bill of a direction goes as its length squared**, with one factor `k` for all, colour has the strength `8/3` times that of light. `4/3` is the square of the charge and `1/2` that of a direction of colour. -/
theorem common {k g e : ℝ} (hk : 0 < k) (hg : 0 < g) (he : 0 < e) (colour : 1 / g ^ 2 = k * (1 / 2)) (light : 1 / e ^ 2 = k * (4 / 3)) :
    g ^ 2 / (4 * π) = 8 / 3 * (e ^ 2 / (4 * π)) := by
  have p := pi_pos
  have a : g ^ 2 = 2 / k := by field_simp at colour ⊢; linarith
  have b : e ^ 2 = 3 / (4 * k) := by field_simp at light ⊢; linarith
  rw [a, b]; field_simp; norm_num

/-- The charges of the five of `SU(5)`, and a direction of colour: `3 (1/3)² + 1 = 4/3` and `(1/2)² + (1/2)² = 1/2`. -/
theorem lengths : 3 * (1 / 3 : ℚ) ^ 2 + 1 ^ 2 + 0 ^ 2 = 4 / 3 ∧ (1 / 2 : ℚ) ^ 2 + (1 / 2) ^ 2 = 1 / 2 := by norm_num

/-- With the strength `1/Z` of light, a common set gives colour `3 Z/(16 π)` sets of readers. That is `8.17` to `8.19`. -/
theorem common_readers {Z n g : ℝ} (low : 137 < Z) (high : Z < 137.1) (hn : 0 < n) (sets : g ^ 2 = 2 / n) (both : g ^ 2 / (4 * π) = 8 / 3 * (1 / Z)) :
    8.17 < n ∧ n < 8.19 := by
  have p := pi_pos
  rw [sets] at both
  have z : 3 * Z = 16 * π * n := by
    field_simp at both
    linarith
  constructor
  · by_contra c
    nlinarith [pi_lt_d4]
  · by_contra c
    nlinarith [pi_gt_d4]

/-! ## One reading for each slot -/

open D4Gauge in
/-- **Each link is a side of eight triangles.** -/
theorem eight : ∀ r ∈ roots, (roots.filter fun t => dot (vec t) (vec r) = 1).card = 8 := by decide +kernel

/-- **If each of the `Δ` slots reads a link with two flags**, a triangle has a share of `2 Δ/8` readers, and the strength of light is `1/(π Δ)`. -/
theorem per_slot {Δ n e : ℝ} (hΔ : 0 < Δ) (share : 8 * n = 2 * Δ) (strength : e ^ 2 = 1 / n) : e ^ 2 / (4 * π) = 1 / (π * Δ) := by
  have h : n = Δ / 4 := by linarith
  have p := pi_pos
  rw [strength, h]; field_simp

/-- **With `k` slots in a step a triangle has `k/4` readers, and the Map asks for four slots at least.** -/
theorem slots {k n : ℝ} (share : 8 * n = 2 * k) : n = k / 4 ∧ (1 ≤ n ↔ 4 ≤ k) := by
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

/-- **One slot in a step is not enough.** -/
theorem one_slot_fails {n : ℝ} (share : 8 * n = 2 * 1) : ¬ 1 ≤ n := by linarith

/-- With one clock for the links and the electron, light goes over a quarter of a link in a slot at most. -/
theorem one_clock {k ρ n : ℝ} (share : 8 * n = 2 * k) (map : 1 ≤ n) (step : ρ * k = 1) : ρ ≤ 1 / 4 := by
  have h : 4 ≤ k := (slots share).2.1 map
  have e : ρ = 1 / k := by field_simp; linarith
  rw [e]
  exact one_div_le_one_div_of_le (by norm_num) h

/-- **This is the Capacity term of the index.** -/
theorem is_capacity {n e : ℝ} (share : 8 * n = 2 * (E8Substrate.baseline.period : ℝ)) (strength : e ^ 2 = 1 / n) :
    1 / (e ^ 2 / (4 * π)) = E8Substrate.capacityTerm E8Substrate.baseline := by
  have d : (0 : ℝ) < E8Substrate.baseline.period := by norm_num [E8Substrate.baseline]
  rw [per_slot d share strength, one_div_one_div]; rfl

/-- The other five terms together. -/
theorem rest_of_index : 1.947 < E8Substrate.geometricIndex - E8Substrate.capacityTerm E8Substrate.baseline ∧
    E8Substrate.geometricIndex - E8Substrate.capacityTerm E8Substrate.baseline < 1.948 := by
  have g := E8Substrate.geometricIndex_bounds
  have a := pi_gt_d6
  have b := pi_lt_d6
  have c : E8Substrate.capacityTerm E8Substrate.baseline = π * 43 := by norm_num [E8Substrate.capacityTerm, E8Substrate.baseline]
  rw [c]
  constructor <;> linarith [g.1, g.2]

/-- Two other counts, one flag for a slot and the `32` services alone, are more than `36` below the index. -/
theorem other_counts : 36 < E8Substrate.geometricIndex - π * 43 / 2 ∧ 36 < E8Substrate.geometricIndex - π * 32 := by
  have g := E8Substrate.geometricIndex_bounds
  have b := pi_lt_d2
  constructor <;> linarith [g.1]

end E8Transitions.Readers
