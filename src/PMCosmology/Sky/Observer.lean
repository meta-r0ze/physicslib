import PMCosmology.Sky.Quadratic
import E8Transitions.Redshift

/-!
# The rate of growth as a number

Two numbers without a unit describe the growth of a length `a` at the time `t`: the rate times the age, `t a'/a` (`rateAge`), and the slowing, `−a a''/a'²` (`slowing`). Astronomers write `H₀ t₀` and `q₀`.

**What the spreading law gives.**
* `growth_rows`: from one place, at all times and for each `K > 0`: **the rate times the age is `1` and the slowing is `0`.** Nothing is left to choose. `hubbleAge`, `deceleration` are these numbers for `e8p`.
* `slowing_general`: for any start the slowing is `−D/(J + tK)²`. So it is never positive, and a negative value needs `D > 0`. Then there was no common start, and in three dimensions there is no common scale factor (`Quadratic.three_open`).

**What an observer reads.** He has a shift `K = 1 + z` and a distance by echo, as a part of his own time. The rate is the shift over the distance, for small shifts.
* `either_clock`: **the first number is `1` for both clocks of `Redshift`**, own time (`echo_law`) and tick counts (`tick_law`). So it does not need to be known what a record counts.
* `second_differs`: at the next order the two clocks differ, `3/2` against `1`. So the second number does need it. It also needs a law of brightness (`PMCosmology.Brightness`, and `PMCosmology.LoadedLight` with matter on the way).

**Units.** `units`: neither number changes if the clock runs at another constant rate. So only a clock that drifts against the nodes would change them.

**Brightness.** `brightness`, `read_values`: astronomers find the slowing from brightness. Let the brightness make the distance look `K ^ p` times as large. Then with **no** slowing they read `4 − 2p` if records count own time, and `3 − 2p` if they count ticks:

| Weakening of the light by the shift | `p` | Own time | Tick counts |
| --- | --- | --- | --- |
| Messages come later, and each carries less | `1` | `2` | `1` |
| The same, and the emitter sends evenly as it sees it itself | `2` | `0` | `−1` |

So the number that is read depends on the clock and on how a source shines, by whole steps. It is the slowing of the length only for own time with `p = 2`. `PMCosmology.Brightness` gives the second row, and `LinkShift.reads` finds the same `0`, up to terms of the order `μ²`, from the law of the links and of matter.

| Premise | For the rate times the age | For the slowing |
| --- | --- | --- |
| The length of the law is the distance of the observer | yes | yes |
| A front has one fixed speed (`LinkShift.light_speed`: `√g` of a hop for each tick at the price `g`) | yes | yes |
| Nodes start at one place and keep their steps | yes | yes |
| Which clock a record has (own time, for a slow packet) | **no** | yes |
| The area of a front and the count of its carriers | no | yes |
| Records with a small relative step | yes | yes |

**The last premise fails for settled ticks.** `no_slow_pair`: two nodes with different settled steps part by at least `√3/2` of a hop for each tick. So there is no pair with a small shift. By `TickSpeeds.single_ratios` the shifts are `1/2`, `1` and `2`. A sky with many small shifts needs records that are slow as a whole while their ticks are fast. `ParticleSubstrate.Packet.slow_packet` gives them: packets of the moving record, whose width stays a small share of the distance.

**So the two numbers are numbers of the length.** They are compared with the sky in `e8p` on the premises above (SCOPE).
-/

noncomputable section
open Filter Topology
namespace PMCosmology.Observer
open E8Transitions
open Quadratic

/-- The rate of growth times the age. -/
def rateAge (a : ℝ → ℝ) (t : ℝ) : ℝ := t * deriv a t / a t

/-- How much the growth slows down. -/
def slowing (a : ℝ → ℝ) (t : ℝ) : ℝ := -(a t * deriv (deriv a) t) / deriv a t ^ 2

theorem derivs {I J K t : ℝ} (p : 0 < quad I J K t) : deriv (len I J K) t = (J + t * K) / len I J K t ∧ deriv (deriv (len I J K)) t = (I * K - J ^ 2) / len I J K t ^ 3 := by
  refine ⟨(speed p).deriv, ?_⟩
  have c : Continuous (quad I J K) := by unfold quad; fun_prop
  have e : deriv (len I J K) =ᶠ[𝓝 t] fun s => (J + s * K) / len I J K s := by
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds p)] with s hs
    exact (speed hs).deriv
  rw [e.deriv_eq]; exact (bend p).deriv

/-- **For any start.** -/
theorem slowing_general {I J K t : ℝ} (p : 0 < quad I J K t) : slowing (len I J K) t = -(I * K - J ^ 2) / (J + t * K) ^ 2 := by
  have l : len I J K t ≠ 0 := (Real.sqrt_pos.2 p).ne'
  rw [slowing, (derivs p).1, (derivs p).2]
  field_simp

/-- **From one place there is nothing to choose.** -/
theorem growth_rows {K t : ℝ} (hK : 0 < K) (ht : 0 < t) : rateAge (len 0 0 K) t = 1 ∧ slowing (len 0 0 K) t = 0 := by
  have p : 0 < quad 0 0 K t := by unfold quad; positivity
  have l : 0 < len 0 0 K t := Real.sqrt_pos.2 p
  have q : len 0 0 K t ^ 2 = quad 0 0 K t := Real.sq_sqrt p.le
  constructor
  · rw [rateAge, (derivs p).1]
    have : quad 0 0 K t = t ^ 2 * K := by unfold quad; ring
    rw [this] at q
    field_simp
    linarith
  · rw [slowing_general p]; simp

/-- The rate of growth times the age, for `e8p`. -/
def hubbleAge : ℝ := rateAge (len 0 0 1) 1

/-- The slowing, for `e8p`. -/
def deceleration : ℝ := slowing (len 0 0 1) 1

theorem hubbleAge_eq : hubbleAge = 1 := (growth_rows one_pos one_pos).1

theorem deceleration_eq : deceleration = 0 := (growth_rows one_pos one_pos).2

/-! ## The observer -/

/-- The distance by echo as a part of the receiver's time, if clocks count own time (`Redshift.echo_law`). -/
def echoOwn (K : ℝ) : ℝ := (1 - 1 / K ^ 2) / 2

/-- The same, if clocks count ticks (`Redshift.tick_law`). -/
def echoTick (K : ℝ) : ℝ := 1 - 1 / K

/-- **For small shifts the shift is the distance over the age**, for both clocks. -/
theorem either_clock : Tendsto (fun K => (K - 1) / echoOwn K) (𝓝[>] 1) (𝓝 1) ∧ Tendsto (fun K => (K - 1) / echoTick K) (𝓝[>] 1) (𝓝 1) := by
  constructor
  · have c : ContinuousAt (fun K : ℝ => 2 * K ^ 2 / (K + 1)) 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    norm_num at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    have h : (1 : ℝ) < K := hK
    have h1 : K - 1 ≠ 0 := by linarith
    have h2 : K + 1 ≠ 0 := by linarith
    have h0 : K ≠ 0 := by linarith
    have e : echoOwn K = (K - 1) * (K + 1) / (2 * K ^ 2) := by unfold echoOwn; field_simp; ring
    rw [e]; field_simp
  · have t : Tendsto (fun K : ℝ => K) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    have h : (1 : ℝ) < K := hK
    have h1 : K - 1 ≠ 0 := by linarith
    have h0 : K ≠ 0 := by linarith
    have e : echoTick K = (K - 1) / K := by unfold echoTick; field_simp
    rw [e]; field_simp

/-- **At the next order the clocks differ.** -/
theorem second_differs : Tendsto (fun K => ((K - 1) - echoOwn K) / (K - 1) ^ 2) (𝓝[>] 1) (𝓝 (3 / 2)) ∧ Tendsto (fun K => ((K - 1) - echoTick K) / (K - 1) ^ 2) (𝓝[>] 1) (𝓝 1) := by
  constructor
  · have c : ContinuousAt (fun K : ℝ => (2 * K + 1) / (2 * K ^ 2)) 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    norm_num at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    have h : (1 : ℝ) < K := hK
    have h1 : K - 1 ≠ 0 := by linarith
    have h0 : K ≠ 0 := by linarith
    have e : (K - 1) - echoOwn K = (K - 1) ^ 2 * ((2 * K + 1) / (2 * K ^ 2)) := by unfold echoOwn; field_simp; ring
    rw [e, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1)]
  · have c : ContinuousAt (fun K : ℝ => 1 / K) 1 := ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    norm_num at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    have h : (1 : ℝ) < K := hK
    have h1 : K - 1 ≠ 0 := by linarith
    have h0 : K ≠ 0 := by linarith
    have e : (K - 1) - echoTick K = (K - 1) ^ 2 * (1 / K) := by unfold echoTick; field_simp
    rw [e, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1), one_div]

/-! ## Units, and brightness -/

/-- **The unit of time does not matter.** With a clock that runs `c` times as fast both numbers are the same. -/
theorem units (a : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) : rateAge (fun s => a (c * s)) t = rateAge a (c * t) ∧ slowing (fun s => a (c * s)) t = slowing a (c * t) := by
  have d (b : ℝ → ℝ) : deriv (fun s => b (c * s)) = fun s => c * deriv b (c * s) := funext fun s => by rw [deriv_comp_mul_left, smul_eq_mul]
  constructor
  · simp only [rateAge, d]; ring
  · simp only [slowing, d a, deriv_const_mul_field, d (deriv a)]
    by_cases h : deriv a (c * t) = 0
    · simp [h]
    · field_simp

/-- **What brightness adds.** Let the distance from brightness be `K ^ p` times the distance by echo. Its second coefficient in the shift is `p − 3/2` with own time, and `p − 1` with tick counts. -/
theorem brightness (p : ℕ) : Tendsto (fun K => (K ^ p * echoOwn K - (K - 1)) / (K - 1) ^ 2) (𝓝[>] 1) (𝓝 ((p : ℝ) - 3 / 2)) ∧
    Tendsto (fun K => (K ^ p * echoTick K - (K - 1)) / (K - 1) ^ 2) (𝓝[>] 1) (𝓝 ((p : ℝ) - 1)) := by
  have w : Tendsto (fun K : ℝ => (K ^ p - 1) / (K - 1)) (𝓝[>] 1) (𝓝 p) := by
    have h := (hasDerivAt_pow p (1 : ℝ)).tendsto_slope.mono_left (nhdsWithin_mono (s := Set.Ioi 1) 1 fun x hx => ne_of_gt (Set.mem_Ioi.1 hx))
    simpa [slope_fun_def_field] using h
  have go (d : ℝ → ℝ) (b : ℝ) (h1 : Tendsto (fun K => (K - 1) / d K) (𝓝[>] 1) (𝓝 1)) (h2 : Tendsto (fun K => ((K - 1) - d K) / (K - 1) ^ 2) (𝓝[>] 1) (𝓝 b)) :
      Tendsto (fun K => (K ^ p * d K - (K - 1)) / (K - 1) ^ 2) (𝓝[>] 1) (𝓝 (p - b)) := by
    have t := (w.mul (h1.inv₀ one_ne_zero)).sub h2
    rw [inv_one, mul_one] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    have : K - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt hK)
    rw [inv_div]
    field_simp
    ring
  exact ⟨go _ _ either_clock.1 second_differs.1, go _ _ either_clock.2 second_differs.2⟩

/-- The slowing that an astronomer reads. He writes the distance from brightness, over the age, as `z + (1 − q) z² / 2`, and `c` is the coefficient of `z²`. -/
def read (c : ℝ) : ℝ := 1 - 2 * c

/-- **What he reads if nothing slows and nothing speeds up.** -/
theorem read_values (p : ℕ) : read ((p : ℝ) - 3 / 2) = 4 - 2 * p ∧ read ((p : ℝ) - 1) = 3 - 2 * p := by
  constructor <;> unfold read <;> ring

open TickSpeeds Space in
/-- **No slow pair among settled ticks**: a difference in the step is at least `√3/2` of a hop. -/
theorem no_slow_pair {r s : E8Action.ClockRing.V} (hr : r ∈ ticks) (hs : s ∈ ticks) : point r = point s ∨ 3 / 4 ≤ ‖point r - point s‖ ^ 2 :=
  or_iff_not_imp_left.2 (Spread.gap_point hr hs)

end PMCosmology.Observer
