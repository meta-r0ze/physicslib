import E8Transitions.ActiveLinks

/-!
# The answer to one event

Far from a source most links are idle at a tick, and the active ones change (`ActiveLinks.few_active`). The clock of a site answers a load `K` by the index `ν/(ν − K)`, and this is not linear. Can this make the pull fall slower than `1/r²`?

**No.** Let an event of size `b` come with the chance `q`.
* `rare_linear`: for **each** answer `f`, linear or not, the mean change is `q (f b − f 0)`. An event is there or not, so the mean is linear in `q`. If `q` falls as `1/r²`, so does the pull.
* `burst_gain`: with the index, bursts of size `b` pull `ν/(ν − b)` times as much as the same load spread evenly. For single units and `ν = 16` this is `16/15`. It is one factor at all distances, so it does not show as a change of the law.

**What a flat curve asks for.** `flat_needs`: the speed around a source is the same at each distance exactly if the answer goes as the **square root** of the flow. Then its fourth power goes as the source (`fourth_power`).
Nothing here gives such an answer. The size of the chance part of `N` events goes as `√N`, but it has no direction, so it does not hold a thing on its way.
-/

noncomputable section
namespace E8Transitions.RareEvents

/-- **Rare events act in proportion to their chance**, for each answer `f`. -/
theorem rare_linear (f : ℝ → ℝ) (b q : ℝ) : (1 - q) * f 0 + q * f b - f 0 = q * (f b - f 0) := by ring

/-- The index of a site with the capacity `ν` and the load `K`. -/
def index (ν K : ℝ) : ℝ := ν / (ν - K)

/-- **The gain of bursts.** The mean load is `q b`, and `q b / ν` is the answer to a small load that is even. -/
theorem burst_gain {ν b : ℝ} (hν : 0 < ν) (hb : b < ν) (q : ℝ) : (1 - q) * index ν 0 + q * index ν b - 1 = ν / (ν - b) * (q * b / ν) := by
  have : ν - b ≠ 0 := by linarith
  unfold index
  rw [sub_zero]
  field_simp
  ring

/-- **A flat curve needs a square root.** `g` is the pull for the flow `M/r²`, and `r g` is the square of the speed. -/
theorem flat_needs {M C : ℝ} (hM : 0 < M) (g : ℝ → ℝ) : (∀ r, 0 < r → r * g (M / r ^ 2) = C) ↔ ∀ q, 0 < q → g q = C * √(q / M) := by
  constructor
  · intro h q hq
    have p : 0 < √(q / M) := Real.sqrt_pos.2 (by positivity)
    have s : √(q / M) ^ 2 = q / M := Real.sq_sqrt (by positivity)
    have e := h (1 / √(q / M)) (by positivity)
    rw [show M / (1 / √(q / M)) ^ 2 = q by rw [div_pow, one_pow, s]; field_simp] at e
    rw [← e]; field_simp
  · intro h r hr
    rw [h _ (by positivity), show M / r ^ 2 / M = (1 / r) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
    field_simp

/-- **The fourth power goes as the source**, for the answer `k √q`. -/
theorem fourth_power {k M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : (r * (k * √(M / r ^ 2))) ^ 2 = k ^ 2 * M := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp

end E8Transitions.RareEvents
