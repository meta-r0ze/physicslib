import PMCosmology.Sky.Observer

/-!
# How bright a moving record looks

`Observer.brightness` leaves one number `p`: brightness makes the distance look `K ^ p` times as large. Count what the shift `K` does to the light of a source that goes away.

| What | Factor | Why |
| --- | --- | --- |
| Messages for each tick | `1/K` | They come later. This is the definition of `K` |
| What each message carries | `1/K` | Its phase turns slower by `K`, and energy is phase for each unit of time |
| The share of the messages that goes to the receiver | `1/K²` | `spread_out`: if the source sends evenly as seen by itself |

`weaker`: together `1/K⁴`, so the distance looks `K²` times as large: **`p = 2`**.

**Why evenly as seen by itself?** `boost_mass`, `boost_light`: the law of long waves, `E² = p² + m²`, has the same form for a thing in motion, and light stays light. So a slow record in motion is the record at rest, seen in motion. At rest no direction is preferred, so it sends evenly.
`turned`: a direction `c` (the cosine with the motion) in space is the direction `(c − β)/(1 − β c)` as seen by the source.

**So with no slowing an astronomer reads `q₀ = 0`** (`reads_zero`), and the distance from brightness is `(K² − 1)/2` times the age, for each shift (`curve`). With `z = K − 1` this is `z + z²/2`.

**Premises:** energy is phase for each unit of time. Light and the record have one law of long waves: `E8Transitions.LightSpeed` gives light the speed of light matter on the links. The source has no preferred direction at rest. The space is that of the nodes, with no load on the way.
-/

noncomputable section
open Filter Topology
namespace PMCosmology.Brightness
open E8Transitions
open Observer

/-- The square of the shift of a source that goes away at the speed `β`. -/
def shiftSq (β : ℝ) : ℝ := (1 + β) / (1 - β)

/-- **The law of long waves has the same form in motion.** -/
theorem boost_mass {β g E q : ℝ} (hg : g ^ 2 * (1 - β ^ 2) = 1) : (g * (E - β * q)) ^ 2 - (g * (q - β * E)) ^ 2 = E ^ 2 - q ^ 2 := by
  linear_combination (E ^ 2 - q ^ 2) * hg

/-- A direction in space, as seen by the source. -/
def turned (β c : ℝ) : ℝ := (c - β) / (1 - β * c)

/-- **Light stays light.** With the energy `1` and the step `c` along the motion, the source sees the energy `g (1 − βc)` and the direction `turned β c`. -/
theorem boost_light {β g c : ℝ} (hg : g ^ 2 * (1 - β ^ 2) = 1) (h : 1 - β * c ≠ 0) :
    g * (c - β) = g * (1 - β * c) * turned β c ∧ (g * (1 - β * c)) ^ 2 * (1 - turned β c ^ 2) = 1 - c ^ 2 := by
  unfold turned
  constructor
  · rw [mul_assoc, mul_div_cancel₀ _ h]
  · field_simp
    linear_combination (1 - c ^ 2) * hg

/-- **How the directions spread.** The share of the sky of the source for each share of the sky in space. Toward the receiver, `c = −1`, it is `1/K²`. -/
theorem spread_out {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) : turned β (-1) = -1 ∧ HasDerivAt (turned β) (1 / shiftSq β) (-1) := by
  have a : (1 : ℝ) + β ≠ 0 := by linarith
  have b : (1 : ℝ) - β ≠ 0 := by linarith
  have e : 1 - β * (-1) ≠ 0 := by simpa using a
  constructor
  · unfold turned; rw [div_eq_iff e]; ring
  · have d := ((hasDerivAt_id' (-1 : ℝ)).sub_const β).fun_div (((hasDerivAt_id' (-1 : ℝ)).const_mul β).const_sub 1) e
    refine d.congr_deriv ?_
    unfold shiftSq
    rw [one_div_div, div_eq_div_iff (pow_ne_zero 2 e) a]
    ring

/-- **All together.** `later`, `less` and `spread` are the three factors. -/
theorem weaker {K r light : ℝ} (hK : 0 < K) (hr : 0 < r) (hl : 0 < light) : light * (1 / K) * (1 / K) * (1 / K ^ 2) / r ^ 2 = light / (K ^ 2 * r) ^ 2 := by
  field_simp

/-- **The curve.** The distance from brightness, over the age, for each shift. -/
theorem curve {K : ℝ} (hK : K ≠ 0) : K ^ 2 * echoOwn K = (K ^ 2 - 1) / 2 := by
  unfold echoOwn; field_simp

/-- **He reads zero.** -/
theorem reads_zero : Tendsto (fun K => (K ^ 2 * echoOwn K - (K - 1)) / (K - 1) ^ 2) (𝓝[>] 1) (𝓝 (1 / 2)) ∧ Observer.read (1 / 2) = 0 := by
  constructor
  · have := (brightness 2).1
    norm_num at this ⊢
    exact this
  · unfold Observer.read; norm_num

end PMCosmology.Brightness
