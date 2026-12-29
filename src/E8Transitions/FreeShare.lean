import E8Transitions.OneShare

/-!
# What the free share of a site is, and what a loaded place does

`f` is read here as **the chance that a site is free in a tick** (`LoadedHop`). `OwnScale` reads it as the scale of a site and shows that nothing in the machine waits. Parts 1 and 2 belong to the first reading, and 3 to 5 need the factors only. It is no count of services in one refresh, and no rate. (In the demand `c K f` of `PersistenceMechanics.OperationalClock` the letter is a rate.)

**1. A chance.** `mean_wait`: if ticks do not depend on each other, a site is free after `1/f` ticks in the mean. So `w = 1/f` is the wait. `weak_no_count`: a depth of less than one part in `688` is no whole count of services in a refresh. At the sun it is `2 · 10⁻⁶`. So a refresh can be full, and the tops of `Fill.stretch_has_top` and `CellReadings.top_any_count` hold only if each refresh keeps a free service.

**2. Neighbours.** A hop needs both ends. Let `g` be the chance that both are free.
* `hop_range`: `g` lies between `2f − 1` and `f`. `apart`: light is bent by the measured amount exactly if `g = f²`, as for neighbours that do not depend on each other. `LoadedHop` has this as its premise.
* `block`: if a load takes neighbours together, all terms pay `f`, and space does not bend light.
* `three_less`: if each two of three sites are free with `f²`, all three are free with less than `f²`, for `f` above one half. So the count of free sites can not give both prices of a link the factor `f²` that `OneShare.links_follow` asks for.

**3. The far pull at a loaded place.** `mass_stays`, `bend_or_mass`: with the measured bend the mass of a record in prices of a hop is `m/f`, so it changes with the load. `far_drifts`: if the vacuum weakens the pull as `tools/link_screening.py` has it, and the price of the links is kept, then `1/α` far away changes by `−s log (w'/w)`. This is `1.5 · 10⁻³` of `α` for each unit of depth, and clocks allow `10⁻⁸`. `price_follows`: what the price has to do for the far pull to stay. **This is open.** The flow is by number, and `α` is not changed by any of this.

**4. An even share that falls.** `slows`: it slows matter by the same number by which it reddens light (`OneShare.red`).

**5. What a change of an even share costs.** Let a difference of depth between neighbours cost `f^s` for each tick, and let a change in time cost `1/f⁴` of this, as `cost` has it. A depth is no wave that runs (`MovingPull.no_scalar_wave`), so this is no word on its speed. `LoadResponse.in_own_units` has the case `s = 0` from the bill of `E8Action.LinearGravity`, with the factor three, if this bill counts the same for each own volume and time.
* `pull_stays`: the pull between atoms is the same at all shares exactly if `s = 0`. `lines`: then the cost of a change is the bill of lines of `EvenSky`, with no steady push.
* `steady`: a steady push needs `s = 2`, and `pull_grows`: then the pull gets stronger as the square of the stretch. Measured is no such change.

**A reading, and no more:** the parts of a wide record at different shares get out of step. Left alone this is a tilt of its wave, and it falls. To hold it in place each part has to be paid the difference, and this is its weight.

**Premises.** Those of `LoadedHop` and `OneShare`. Ticks do not depend on each other in 1. In 5 a load counts with its bill for each tick, and the cost is of second order.
-/

noncomputable section
namespace E8Transitions.FreeShare
open Finset

/-! ## 1. A chance -/

/-- **The mean wait is `1/f`.** The first free tick is the tick `n + 1` with the chance `f (1 − f)ⁿ`. -/
theorem mean_wait {f : ℝ} (h0 : 0 < f) (h1 : f ≤ 1) : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (f * (1 - f) ^ n)) (1 / f) := by
  have r : ‖1 - f‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one r).mul_left f
  have b := (hasSum_geometric_of_norm_lt_one r).mul_left f
  have e : f * ((1 - f) / (1 - (1 - f)) ^ 2) + f * (1 - (1 - f))⁻¹ = 1 / f := by
    rw [sub_sub_cancel]; field_simp; ring
  rw [← e]
  exact (a.add b).congr_fun fun n => by ring

/-- **A depth less than one service is no count in one refresh.** -/
theorem weak_no_count {f : ℝ} (weak : 1 - 1 / 688 < f) (loaded : f < 1) : ¬ ∃ k : ℕ, f = (k : ℝ) / 688 := by
  rintro ⟨k, rfl⟩
  have a : (k : ℝ) < 688 := by linarith
  have b : (687 : ℝ) < k := by linarith
  have a' : k < 688 := by exact_mod_cast a
  have b' : 687 < k := by exact_mod_cast b
  omega

/-! ## 2. Neighbours -/

section Chance
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}

/-- One if the site is free. -/
def free (b : Bool) : ℝ := if b then 1 else 0

/-- **The range of a hop.** -/
theorem hop_range (pos : ∀ ω, 0 ≤ p ω) (whole : ∑ ω, p ω = 1) (A B : Ω → Bool) {f g : ℝ} (a : ∑ ω, p ω * free (A ω) = f) (b : ∑ ω, p ω * free (B ω) = f) (ab : ∑ ω, p ω * (free (A ω) * free (B ω)) = g) :
    2 * f - 1 ≤ g ∧ g ≤ f := by
  constructor
  · have : ∑ ω, (p ω * free (A ω) + p ω * free (B ω) - p ω) ≤ ∑ ω, p ω * (free (A ω) * free (B ω)) := sum_le_sum fun ω _ => by
      have := pos ω
      cases A ω <;> cases B ω <;> simp [free, this]
    rw [sum_sub_distrib, sum_add_distrib, a, b, whole, ab] at this
    linarith
  · rw [← a, ← ab]
    refine sum_le_sum fun ω _ => ?_
    have := pos ω
    cases A ω <;> cases B ω <;> simp [free, this]

/-- **A load that takes neighbours together takes three together.** -/
theorem block (pos : ∀ ω, 0 ≤ p ω) (A B D : Ω → Bool) {f : ℝ} (a : ∑ ω, p ω * free (A ω) = f) (ab : ∑ ω, p ω * (free (A ω) * free (B ω)) = f) (ad : ∑ ω, p ω * (free (A ω) * free (D ω)) = f) :
    ∑ ω, p ω * (free (A ω) * free (B ω) * free (D ω)) = f := by
  apply le_antisymm
  · rw [← a]
    refine sum_le_sum fun ω _ => ?_
    have := pos ω
    cases A ω <;> cases B ω <;> cases D ω <;> simp [free, this]
  · have : ∑ ω, (p ω * (free (A ω) * free (B ω)) + p ω * (free (A ω) * free (D ω)) - p ω * free (A ω)) ≤ ∑ ω, p ω * (free (A ω) * free (B ω) * free (D ω)) := sum_le_sum fun ω _ => by
      have := pos ω
      cases A ω <;> cases B ω <;> cases D ω <;> simp [free, this]
    rw [sum_sub_distrib, sum_add_distrib, a, ab, ad] at this
    linarith

/-- **All three are free with a chance less than `f²`.** `p` is any chance on any set of cases, and `A i` says that the site `i` is free. -/
theorem three_less (pos : ∀ ω, 0 ≤ p ω) (whole : ∑ ω, p ω = 1) (A : Fin 3 → Ω → Bool) {f : ℝ} (low : 1 / 2 < f) (high : f < 1)
    (one : ∀ i, ∑ ω, p ω * (if A i ω then 1 else 0) = f) (two : ∀ i j, i ≠ j → ∑ ω, p ω * ((if A i ω then 1 else 0) * (if A j ω then 1 else 0)) = f ^ 2) :
    ∑ ω, p ω * ((if A 0 ω then 1 else 0) * (if A 1 ω then 1 else 0) * (if A 2 ω then 1 else 0)) < f ^ 2 := by
  have cases : ∑ ω, p ω * ((if A 0 ω then 1 else 0) * (if A 1 ω then 1 else 0) * (if A 2 ω then 1 else 0)) ≤
      ∑ ω, (p ω - p ω * (if A 0 ω then 1 else 0) - p ω * (if A 1 ω then 1 else 0) - p ω * (if A 2 ω then 1 else 0)
        + p ω * ((if A 0 ω then 1 else 0) * (if A 1 ω then 1 else 0)) + p ω * ((if A 0 ω then 1 else 0) * (if A 2 ω then 1 else 0)) + p ω * ((if A 1 ω then 1 else 0) * (if A 2 ω then 1 else 0))) := by
    refine sum_le_sum fun ω _ => ?_
    have := pos ω
    cases A 0 ω <;> cases A 1 ω <;> cases A 2 ω <;> simp [this]
  simp only [sum_add_distrib, sum_sub_distrib, whole, one, two 0 1 (by decide), two 0 2 (by decide), two 1 2 (by decide)] at cases
  nlinarith [mul_pos (sub_pos.2 low) (sub_pos.2 high)]
end Chance

/-- **The bend of light says how both ends hang together.** A clock has the factor `f` and a hop `g`, so the part of the length is `1 - log f / log g` (`CellReadings.clock`). -/
theorem apart {f g : ℝ} (f0 : 0 < f) (f1 : f < 1) (g0 : 0 < g) (g1 : g < 1) :
    CellReadings.clock (1 - Real.log f / Real.log g) g = f ∧ (CellReadings.bend (1 - Real.log f / Real.log g) = 1 ↔ g = f ^ 2) := by
  have lf := Real.log_neg f0 f1
  have lg := Real.log_neg g0 g1
  constructor
  · rw [CellReadings.clock, sub_sub_cancel, Real.rpow_def_of_pos g0, mul_div_cancel₀ _ lg.ne, Real.exp_log f0]
  · unfold CellReadings.bend
    rw [sub_sub_cancel, div_eq_one_iff_eq (div_ne_zero lf.ne lg.ne), sub_eq_iff_eq_add, ← two_mul, ← mul_div_assoc, eq_comm, div_eq_one_iff_eq lg.ne]
    have e : 2 * Real.log f = Real.log (f ^ 2) := by rw [Real.log_pow]; norm_num
    rw [e]
    constructor
    · intro h; exact (Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 g0) h).symm
    · rintro rfl; rfl

/-! ## 3. The far pull -/

/-- The mass in prices of a hop, if rest has the factor `f` and a hop `f^p`. -/
def massInHops (m f p : ℝ) : ℝ := m * f / f ^ p

/-- **It stays exactly if a hop slows as a clock does.** -/
theorem mass_stays {m f p : ℝ} (hm : 0 < m) (h0 : 0 < f) (h1 : f < 1) : massInHops m f p = m ↔ p = 1 := by
  have q : 0 < f ^ p := Real.rpow_pos_of_pos h0 p
  rw [massInHops, div_eq_iff q.ne', mul_right_inj' hm.ne']
  constructor
  · intro h
    have : f ^ (1 : ℝ) = f ^ p := by rwa [Real.rpow_one]
    exact ((Real.rpow_right_inj h0 h1.ne).1 this).symm
  · rintro rfl; rw [Real.rpow_one]

/-- **The bend of light** for a clock with the factor `f` and a speed `f^p`: it is `p - 1`, in units of the measured one. -/
theorem bend_is {p : ℝ} (hp : p ≠ 0) : (∀ f : ℝ, 0 < f → CellReadings.clock (1 - 1 / p) (f ^ p) = f) ∧ CellReadings.bend (1 - 1 / p) = p - 1 := by
  constructor
  · intro f hf
    rw [CellReadings.clock, ← Real.rpow_mul hf.le, show p * (1 - (1 - 1 / p)) = 1 by field_simp; ring, Real.rpow_one]
  · unfold CellReadings.bend; field_simp; ring

/-- **Not both**: with the measured bend the mass in prices of a hop changes with the load, for each load. -/
theorem bend_or_mass {m f p : ℝ} (hp : p ≠ 0) (hm : 0 < m) (h0 : 0 < f) (h1 : f < 1) (measured : CellReadings.bend (1 - 1 / p) = 1) : massInHops m f p ≠ m := by
  rw [(bend_is hp).2] at measured
  rw [Ne, mass_stays hm h0 h1]
  intro h; linarith

/-- One over the pull far away, for the price part `β` of the links, a lattice number `c₀`, and light matter of the mass `m w` in prices of a hop. -/
def farInverse (β c₀ s m w : ℝ) : ℝ := β + c₀ + s * Real.log (1 / (m * w))

/-- **With a kept price of the links the pull far away drifts.** -/
theorem far_drifts {β c₀ s m w w' : ℝ} (hm : 0 < m) (hw : 0 < w) (hw' : 0 < w') : farInverse β c₀ s m w' - farInverse β c₀ s m w = -s * Real.log (w' / w) := by
  unfold farInverse
  rw [Real.log_div one_ne_zero (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_mul hm.ne' hw'.ne', Real.log_mul hm.ne' hw.ne', Real.log_div hw'.ne' hw.ne']
  ring

/-- **It stays exactly if the price of the links follows.** -/
theorem price_follows {β β' c₀ s m w w' : ℝ} (hm : 0 < m) (hw : 0 < w) (hw' : 0 < w') : farInverse β' c₀ s m w' = farInverse β c₀ s m w ↔ β' = β + s * Real.log (w' / w) := by
  have d := far_drifts (β := β) (c₀ := c₀) (s := s) hm hw hw'
  have e : farInverse β' c₀ s m w' = farInverse β c₀ s m w' + (β' - β) := by unfold farInverse; ring
  constructor <;> intro h <;> linarith

/-! ## 4. An even share that falls -/

/-- The part of the whole rate of a wave that is motion, in units of light: turn `k` for each hop, mass `m`, share `f`. -/
def speed (c m f k : ℝ) : ℝ := c * f ^ 2 * k / √((c * f ^ 2 * k) ^ 2 + (f * m) ^ 2)

/-- **An even share that falls slows matter as it reddens light.** The turn `k` for each hop is kept, and what counts is `f k`. -/
theorem slows {c m f k : ℝ} (hf : 0 < f) : speed c m f k = c * (f * k) / √((c * (f * k)) ^ 2 + m ^ 2) := by
  unfold speed
  rw [show (c * f ^ 2 * k) ^ 2 + (f * m) ^ 2 = f ^ 2 * ((c * (f * k)) ^ 2 + m ^ 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hf.le]
  rw [show c * f ^ 2 * k = f * (c * (f * k)) by ring, mul_div_mul_left _ _ hf.ne']

/-! ## 5. The cost of a change -/

/-- The depth at `n` atoms from a load `m f`, if a difference of the depth between neighbours costs `f^s` for each tick. An atom is `f` hops. -/
def depthAt (g m f n : ℝ) (s : ℕ) : ℝ := g * (m * f) / f ^ s / (n * f)

/-- **The pull stays for atoms exactly if the cost of a difference between neighbours does not go by the share.** -/
theorem pull_stays {g m f n : ℝ} (hg : g ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) (h0 : 0 < f) (h1 : f < 1) (s : ℕ) : depthAt g m f n s = depthAt g m 1 n s ↔ s = 0 := by
  have e : depthAt g m f n s = g * m / n / f ^ s := by unfold depthAt; field_simp
  have e' : depthAt g m 1 n s = g * m / n := by unfold depthAt; simp
  have q : g * m / n ≠ 0 := div_ne_zero (mul_ne_zero hg hm) hn
  rw [e, e', div_eq_iff (pow_pos h0 s).ne']
  constructor
  · intro h
    have : f ^ s = 1 := (mul_left_cancel₀ q (by rw [mul_one]; exact h)).symm
    by_contra ne
    exact absurd this (pow_lt_one₀ h0.le h1 ne).ne
  · rintro rfl; simp

/-- The cost of an even change, for each tick and site: `1/f⁴` of that of a difference in space (`LoadResponse.in_own_units`). `v` is the change of the wait `w` in a tick, so that of the depth is `v/w`. -/
def cost (w v : ℝ) (s : ℕ) : ℝ := (1 / w) ^ s * (v / w) ^ 2 / ((1 / w) ^ 2) ^ 2

/-- **With a pull that stays it is the bill of lines.** -/
theorem lines {w : ℝ} (hw : 0 < w) (v : ℝ) : EvenSky.bill (fun a => 1 / a) (fun _ => 0) w v = -3 * cost w v 0 := by
  unfold EvenSky.bill cost; field_simp; ring

/-- **A steady push from the start needs `s = 2`**: then the cost goes by `v` alone. -/
theorem steady {w : ℝ} (hw : 0 < w) (v : ℝ) : cost w v 2 = v ^ 2 := by unfold cost; field_simp

/-- And then the pull between atoms gets stronger as the square of the stretch. -/
theorem pull_grows {g m n w : ℝ} (hn : n ≠ 0) (hw : 0 < w) : depthAt g m (1 / w) n 2 = w ^ 2 * depthAt g m 1 n 2 := by unfold depthAt; field_simp

end E8Transitions.FreeShare
