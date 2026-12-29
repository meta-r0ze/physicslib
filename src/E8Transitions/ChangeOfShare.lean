import E8Transitions.OneModel

/-!
# Red light, slow matter, and what it costs to change the share

The set of sites is fixed, a clock at a site has the factor `f`, and light and hops `f²` (`LoadedHop`). `w = 1/f` is the wait.

**1. What is red shift at a site, and what is speed?** A wave has two numbers: its rate, and its turn `k` from one site to the next. Nothing about a wave has a colour. A colour is a count against the rate `m f` of a record that is there.
* Load at rest, not even: the rate for each tick is kept on the way, and the clocks differ.
* Even share that falls: the turn `k` is kept, and what counts is `f k` (`OneShare.red`).
* The speed of a record is the part of its whole rate that is motion and not rest. `slows`: **it goes by `f k` too. So an even share that falls slows matter by the same number by which it reddens light.** They are one thing.

**2. What does a change of `f` cost?** (`EvenSky` asked for the count of a tick.) Let a difference of depth between neighbours cost `f^s` for each tick.
* `pull_stays`: the pull between atoms is the same at all shares exactly if `s = 0`.
* A ripple of the depth runs with light. So the cost of a change in time follows, `cost`.
* `lines`: **with `s = 0` this is the bill of lines, and there is no push from the start.** `steady`: a steady push from the start needs `s = 2`, and `pull_grows`: then the pull gets stronger as the square of the stretch. This would be twice the rate of the stretch, some `10⁻¹⁰` in a year, and measured is less than `10⁻¹²`.
* **So on a fixed set of sites the way of `OneModel.each_push` is closed too**, if ripples of the depth run with light.

**3. Which bill of a site would push?** `steady_bill`: only one that goes by the **square of the wait**. A bill of this kind exists: `mean_square`, `scatter_bill`: the scatter of the wait (its mean square less the square of its mean) is `w² − w`. It is zero for an empty site, so a vacuum at rest pays nothing, and it gives `ε (1 − 1/w)` for each own volume. After a large stretch this is steady.
**This is a lead and no result.** It was found by asking for the answer and looking for what has the shape. What would have to be shown: that a site pays for the scatter of its wait, and with which `ε`. In PM a Margin has to cover scatter, and that is the place to look.

**Premises.** `LoadedHop` for rest, hop and light. In 2 the depth of a load is that of its bill for each tick, `m f`, and the cost is of second order.
-/

noncomputable section
namespace E8Transitions.ChangeOfShare

/-! ## 1. Red light and slow matter -/

/-- The part of the whole rate of a wave that is motion, in units of light: turn `k` for each hop, mass `m`, share `f`. -/
def speed (c m f k : ℝ) : ℝ := c * f ^ 2 * k / √((c * f ^ 2 * k) ^ 2 + (f * m) ^ 2)

/-- **An even share that falls slows matter as it reddens light.** The turn `k` for each hop is kept, and what counts is `f k`. -/
theorem slows {c m f k : ℝ} (hf : 0 < f) : speed c m f k = c * (f * k) / √((c * (f * k)) ^ 2 + m ^ 2) := by
  unfold speed
  rw [show (c * f ^ 2 * k) ^ 2 + (f * m) ^ 2 = f ^ 2 * ((c * (f * k)) ^ 2 + m ^ 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hf.le]
  rw [show c * f ^ 2 * k = f * (c * (f * k)) by ring, mul_div_mul_left _ _ hf.ne']

/-! ## 2. What a change of the share costs -/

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

/-- The cost of an even change, for each tick and site: a ripple of the depth runs with light, `f²`, so a change in time costs `1/f⁴` of a difference in space. `v` is the change of the wait `w` in a tick, so that of the depth is `v/w`. -/
def cost (w v : ℝ) (s : ℕ) : ℝ := (1 / w) ^ s * (v / w) ^ 2 / ((1 / w) ^ 2) ^ 2

/-- **With a pull that stays it is the bill of lines.** -/
theorem lines {w : ℝ} (hw : 0 < w) (v : ℝ) : EvenSky.bill (fun a => 1 / a) (fun _ => 0) w v = -3 * cost w v 0 := by
  unfold EvenSky.bill cost; field_simp; ring

/-- **A steady push from the start needs `s = 2`**: then the cost goes by `v` alone. -/
theorem steady {w : ℝ} (hw : 0 < w) (v : ℝ) : cost w v 2 = v ^ 2 := by unfold cost; field_simp

/-- And then the pull between atoms gets stronger as the square of the stretch. -/
theorem pull_grows {g m n w : ℝ} (hn : n ≠ 0) (hw : 0 < w) : depthAt g m (1 / w) n 2 = w ^ 2 * depthAt g m 1 n 2 := by unfold depthAt; field_simp

/-! ## 3. Which bill of a site would push -/

/-- The bill of the sites for each own volume, if a site pays `b` for each tick (`OneModel.siteBill`). -/
def density (b w : ℝ) : ℝ := b / (1 / w) * (1 / w) ^ 3

/-- **It is steady exactly if a site pays by the square of its wait.** -/
theorem steady_bill {b ε w : ℝ} (hw : 0 < w) : density b w = ε ↔ b = ε * w ^ 2 := by
  unfold density
  rw [show b / (1 / w) * (1 / w) ^ 3 = b / w ^ 2 by field_simp, div_eq_iff (by positivity)]

/-- The mean of the square of the wait. -/
theorem mean_square {f : ℝ} (h0 : 0 < f) (h1 : f ≤ 1) : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (f * (1 - f) ^ n)) ((2 - f) / f ^ 2) := by
  have r : ‖1 - f‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have a := (hasSum_choose_mul_geometric_of_norm_lt_one 2 r).mul_left (2 * f)
  have b := OneModel.mean_wait h0 h1
  have e : 2 * f * (1 / (1 - (1 - f)) ^ (2 + 1)) - 1 / f = (2 - f) / f ^ 2 := by rw [sub_sub_cancel]; field_simp; ring
  rw [← e]
  refine (a.sub b).congr_fun fun n => ?_
  have c : ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * (n + 1) / 2 := by rw [Nat.cast_choose_two]; push_cast; ring
  rw [c]; ring

/-- How much the wait scatters: the mean of the square, less the square of the mean. -/
def scatter (f : ℝ) : ℝ := (2 - f) / f ^ 2 - (1 / f) ^ 2

/-- **A bill that goes by the scatter of the wait** is zero for an empty site, and steady for each own volume after a large stretch: `ε (1 - 1/w)`. -/
theorem scatter_bill (ε : ℝ) {w : ℝ} (hw : 0 < w) : scatter 1 = 0 ∧ density (ε * scatter (1 / w)) w = ε * (1 - 1 / w) := by
  constructor
  · unfold scatter; norm_num
  · unfold density scatter; field_simp; ring

end E8Transitions.ChangeOfShare
