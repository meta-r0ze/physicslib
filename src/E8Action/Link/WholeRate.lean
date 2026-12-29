import E8Action.Link.TickLight
import E8Action.CubicGreenTail
import E8Substrate.Impedance

/-!
# The rate of a link comes in whole units

`TickLight`: a charge that hops takes `q` off the rate of the link that it uses. How large is `q`? And `LinkRecord`: phase and rate are real numbers, so a link has no codebook. Both have one answer.

**The partner of a phase is a whole number.** A hop carries the phase `θ` of its link once: the amplitude gets the factor `e^{iθ}` (`GaugeTransport`). `θ` is an angle, so an amplitude on it is a sum of waves `e^{inθ}` with whole `n`. In terms of `n` the factor `e^{iθ}` is a step by one. **So each hop changes the number `n` of its link by exactly one unit**, and nothing else (`carry`).
* The price of the number `n` on a link is `q n²/2` for each tick, as a phase. `gains`: then the phase of the link gains `q` times the number, read in the middle of the step. So the rate is `E = q n`, and **`q` is the size of one unit of rate**. This is what the hop writes.
* The squares give the factor `e^{i (g/q) cos B}`, a sum of steps by whole units around the square. For small `B` it takes `g B` off the rate, as in `TickLight`. For large `B` it is `g sin B`, so it does not matter by how many turns `B` is counted.
* This rule is a product of phases, so it loses nothing. On one square its mean goes with the rule of `TickLight`, a little weaker, because the phase is spread out (numerical, `tools/whole_rate.py`).

**Gauss in whole numbers.** `carry_gauss`: a hop changes what goes out of its two places by one unit each. `loop_gauss`: a step around a square changes nothing. `kept`: so an amplitude that obeys the law of Gauss obeys it after each step of the rule. The charge of a place is a whole number.

**The codebook of a link** (`LinkRecord` says what each pillar asks).

| Pillar | Here |
| --- | --- |
| Capacity | For a budget `T` in one tick only the numbers with `q n² ≤ 2T` fit: finitely many (`few`) |
| Map | The whole number `n`, which both ends read |
| Margin | One unit |
| Protocol | The other end reads `−n` (`out`), and Gauss is kept (`kept`) |
| Toll | One unit costs `q/2` for each tick |
| Governor | The rule is a product of phases, so it keeps the norm. The rates stay bounded for small phases if the price for squares is below `1/3` (`ShortestWave.all_held`). For the cosine this is not proved |

`LinkRecord.no_whole_rule` stays true: a rule that takes whole numbers to whole numbers does not exist at a small price. The way out is that the state is an amplitude on the whole numbers.

**`q` is the coupling, and it is not a new number.**
* `rest_far`: two unit charges at rest, `r` hops apart, have the phase `q G(r)` for each tick, with `r G(r) → 1/(4π)`. A wave of light turns by `(1/√3)/r` over the same distance. The ratio is `strength q = √3 q/(4π)`. This is what is called `α`.
* `unit_of`: so `q = 4π α/√3`. `unit_bounds`: with the `α` of `E8Substrate.causalCoupling` one hop writes between `0.0529` and `0.0530` of a radian for each tick.
* `weight`: the weights of time and of space, `1/q` and `g/q`, have the mean `1/(4πα)`. This is the `1/e²` that `E8Constants.ChainCouplings` reads from the priced links.

So the size of the charge is no second test against data: it is the same `α`. This leaves out that the vacuum yields a little: `α` is the pull far away, and the unit on the links is somewhat larger than `unitOf α` (`E8Transitions.TwoStrengths`). **Not derived here:** a reason inside the rule of links for this value of `q`.

**No top is asked here.** That `n` runs over all whole numbers comes from the phase being a free angle, and not from PM or E8. A link with a top does the same hop with nothing lost (`FiniteLink`), and the two agree up to each time for a large enough top (`E8Action.FiniteWorld.agrees_amplitude`).

**Premises.** The price of `n` is `q n²/2`: it is the only even price of second order, and higher orders are left out. That the hop has the phase of its own link only, once for one unit of charge.
-/

noncomputable section
open Finset Filter Topology
namespace E8Action.WholeRate

/-! ## Whole numbers on the links -/

section links
variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

omit [DecidableEq X] in
/-- What goes out of a place. -/
def out (n : Fin 3 → X → ℤ) (x : X) : ℤ := ∑ j, (n j x - n j (x - d j))

/-- One unit less on the link from `x` along `j`. -/
def carry (j : Fin 3) (x : X) (n : Fin 3 → X → ℤ) : Fin 3 → X → ℤ := fun i y => n i y - if i = j ∧ y = x then 1 else 0

/-- **A hop moves one unit of charge.** -/
theorem carry_gauss (j : Fin 3) (x y : X) (n : Fin 3 → X → ℤ) : out d (carry j x n) y = out d n y + ((if y = x + d j then 1 else 0) - if y = x then 1 else 0) := by
  have s : ∑ i, ((if i = j ∧ y = x then (1 : ℤ) else 0) - if i = j ∧ y - d i = x then 1 else 0) = (if y = x then 1 else 0) - if y = x + d j then 1 else 0 := by
    rw [sum_eq_single j (fun i _ h => by simp [h]) (by simp)]
    simp [sub_eq_iff_eq_add]
  rw [out, out, ← neg_sub (if y = x then (1 : ℤ) else 0), ← s, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [carry]; ring

/-- `m` units around the square on the ticks `i` and `j` at `x`. -/
def loop (i j : Fin 3) (x : X) (m : ℤ) (n : Fin 3 → X → ℤ) : Fin 3 → X → ℤ := fun l y =>
  n l y + m * ((if l = i ∧ y = x then 1 else 0) + (if l = j ∧ y = x + d i then 1 else 0) - (if l = i ∧ y = x + d j then 1 else 0) - if l = j ∧ y = x then 1 else 0)

/-- **A square changes no charge.** -/
theorem loop_gauss (i j : Fin 3) (x : X) (m : ℤ) (n : Fin 3 → X → ℤ) : out d (loop d i j x m n) = out d n := by
  funext y
  have one (k : Fin 3) (z : X) : ∑ l, ((if l = k ∧ y = z then (1 : ℤ) else 0) - if l = k ∧ y - d l = z then 1 else 0) = (if y = z then 1 else 0) - if y = z + d k then 1 else 0 := by
    rw [sum_eq_single k (fun i _ h => by simp [h]) (by simp)]
    simp [sub_eq_iff_eq_add]
  have e : out d (loop d i j x m n) y = out d n y + m * ((∑ l, ((if l = i ∧ y = x then (1 : ℤ) else 0) - if l = i ∧ y - d l = x then 1 else 0)) + (∑ l, ((if l = j ∧ y = x + d i then (1 : ℤ) else 0) - if l = j ∧ y - d l = x + d i then 1 else 0))
      - (∑ l, ((if l = i ∧ y = x + d j then (1 : ℤ) else 0) - if l = i ∧ y - d l = x + d j then 1 else 0)) - ∑ l, ((if l = j ∧ y = x then (1 : ℤ) else 0) - if l = j ∧ y - d l = x then 1 else 0)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, out, out, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by simp only [loop]; ring
  rw [e, one, one, one, one, add_right_comm x (d j) (d i)]
  ring

/-- **The law of Gauss is kept** by a sum of steps around a square, with any weights `c`. The phases of the price do not change `n`, so they keep it too. -/
theorem kept (i j : Fin 3) (x : X) (S : Finset ℤ) (c : ℤ → ℂ) {ρ : X → ℤ} {ψ : (Fin 3 → X → ℤ) → ℂ} (h : ∀ n, ψ n ≠ 0 → out d n = ρ) (n : Fin 3 → X → ℤ)
    (k : ∑ m ∈ S, c m * ψ (loop d i j x m n) ≠ 0) : out d n = ρ := by
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero k
  rw [← loop_gauss d i j x m n]
  exact h _ (right_ne_zero_of_mul hm)
end links

/-! ## One link -/

/-- The phase for the price of `n` units in one tick. -/
def price (q : ℝ) (n : ℤ) : ℂ := Complex.exp (-(Complex.I * (q * n ^ 2 / 2 : ℝ)))

/-- **The phase of the link gains `q` times the number.** A hop is a step by one unit. Before and after one tick it differs by the phase `q (n + 1/2)`, the rate in the middle of the step. -/
theorem gains (q : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : price q n * ψ (n + 1) = Complex.exp (Complex.I * (q * (n + 1 / 2) : ℝ)) * (price q (n + 1) * ψ (n + 1)) := by
  rw [← mul_assoc, price, price, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- **A finite budget holds finitely many messages.** -/
theorem few {q : ℝ} (hq : 0 < q) (T : ℝ) : {n : ℤ | q * n ^ 2 / 2 ≤ T}.Finite := by
  refine (Set.finite_Icc (-⌈2 * T / q⌉) ⌈2 * T / q⌉).subset fun n h => ?_
  have h : q * (n : ℝ) ^ 2 / 2 ≤ T := h
  have a : (n : ℝ) ^ 2 ≤ 2 * T / q := by rw [le_div_iff₀ hq]; linarith
  have b : (n ^ 2 : ℤ) ≤ ⌈2 * T / q⌉ := by exact_mod_cast a.trans (Int.le_ceil _)
  constructor <;> nlinarith [sq_nonneg (n - 1), sq_nonneg (n + 1), Int.le_self_sq n, Int.le_self_sq (-n)]

/-! ## The size of a unit -/

/-- The pull of two unit charges against the turn of light over the same distance. -/
def strength (q : ℝ) : ℝ := √3 * q / (4 * Real.pi)

/-- The unit for a given strength. -/
def unitOf (α : ℝ) : ℝ := 4 * Real.pi * α / √3

theorem unit_of (α : ℝ) : strength (unitOf α) = α := by
  have := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
  have := Real.pi_pos
  unfold strength unitOf; field_simp

/-- **Charges at rest, far apart.** `q G(r)` is their phase for each tick, and light turns by `(1/√3)/r`. -/
theorem rest_far (q : ℝ) : Tendsto (fun r : ℕ => q * CoulombKernel.axisGreen r / (1 / √3 / r)) atTop (𝓝 (strength q)) := by
  have h := CoulombKernel.axis_green_tail.const_mul (√3 * q)
  rw [show √3 * q * (1 / (4 * Real.pi)) = strength q by unfold strength; ring] at h
  refine h.congr fun r => ?_
  have := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp

/-- **The weights of time and space.** Their mean is `1/(4πα)`, at the price `1/3` of `TickLight`. -/
theorem weight {q : ℝ} (hq : 0 < q) : √(1 / q * (1 / 3 / q)) = 1 / (4 * Real.pi * strength q) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p3 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
  have pp := Real.pi_pos
  rw [show 1 / (4 * Real.pi * strength q) = 1 / (√3 * q) by unfold strength; field_simp, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp; rw [h3]

/-- What one hop writes, with the coupling of the substrate. -/
def hopUnit : ℝ := unitOf E8Substrate.causalCoupling

theorem unit_bounds : 0.0529 < hopUnit ∧ hopUnit < 0.0530 := by
  have g := E8Substrate.geometricIndex_bounds
  have g0 : 0 < E8Substrate.geometricIndex := by linarith [g.1]
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have e : hopUnit = 4 * Real.pi / (E8Substrate.geometricIndex * √3) := by unfold hopUnit unitOf E8Substrate.causalCoupling; field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end E8Action.WholeRate
