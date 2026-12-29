import E8Transitions.OneNumber
import E8Transitions.RestAndInertia
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# What an observer made of atoms sees, if the free share falls alike everywhere

The places stay, and the clock factor `f` of all sites falls alike, with cells of the length `1/f` (`LoadedSite`). `w = 1/f` is the wait and `v` its change in a tick. An observer has a line of an atom at hand and compares old light with it. No measured number is used in this module.

**1. The line of an atom** (`level`). The bound pair of `OneNumber.pair_level`, on loaded links that follow the hop, has the rate `α² f² m/(4 f + m)` for each tick. This is `f` times a fixed number only if `m` is small against `4 f`: the binding goes by the inertia and not by the rest rate (`RestAndInertia.resists`).

**2. Light on the way** (`light_goes`, `units_kept`). The number and the flux of a link both have the factor `f²`. Then a changing share is nothing but another count of time for light: the wave is the one of an empty place, read at the time `T` with `T' = f²`. **This is exact, for each history of `f`, slow or fast.** So the turn from place to place is kept, the units of light are kept, and no light is made. With other factors this is not so (`units_change`).

**3. The shift** (`shift`). `K = (f_e + m/4)/(f_o + m/4)`, with `f_e` at the start of the light and `f_o` at the observer. `shift_light`: for `m` small against `f` this is `f_e/f_o`. `two_kinds`: **two kinds of matter with different `m` would see two shifts of one source.** That this part is small is not derived. It is measured: free fall limits `m` to a part in `10⁹` (`RestAndInertia`), and with it this reading stands.

**4. Along and across** (`along`, `ratio_is`). A thing of one size in places is seen across as an angle, its size over the way `r` of the light, and along as a difference of shifts. So `Δz/Δθ = r · dK/dr`, and this is `H ∫ dK/H` with `H = v`. No size and no price of light is left in it. It takes light to go alike in all directions (`RoundLight`, for long waves), and the same size along and across in the mean.

**5. The law of lines** (`lines_ratio`). With `v = h/w` the ratio is `K log K`. It has no free number.

**6. A bound for all that only slows** (`bound`, `distance_bound`, `kept_loads`). Let `w v` not go up with time, so that the growth coasts or slows.
* The ratio is at least `K log K`.
* The way of the light is at most that of the coasting sky with the same rate now, `log K/H`.
* Lines with any kept matter and light, `3 v² = C/w² + M/w³ + L/w⁴`, are of this kind.

**Against the data** (`tools/seen_by_atoms.py`, six ratios of DESI DR2). `K log K` has `37`. The best of lines with matter and light has `26`, for four free numbers less than six. The best curve of any shape that obeys the bound has `9`. **So these six ratios are against the law of lines, with matter or not, and not against each sky that only slows.** The distances of the supernovae are the sharper test: with the brightness free the best of **all** skies that obey the bound has `1490` for `1580` of them, no better than the coasting sky, and the law with a push has `1386`. **So if the places stay and the share falls alike, the growth has to speed up, whatever its law is.**

**Premises.** Those of `LoadedSite`, with `N = f` and `b = 1/f`. The share changes little while an atom turns once. That is for the atom only, light does not need it. The atom is a pair of two like records, and that its line is the level of this pair is a reading.
-/

noncomputable section
namespace PMCosmology.SeenByAtoms
open E8Transitions
open Real intervalIntegral MeasureTheory

/-! ## 1. The line of an atom -/

/-- The level of a bound pair at the share `f`, for each tick: the hop has the factor `f²`, and the mass in prices of a hop is `m/f`. -/
def level (α m f : ℝ) : ℝ := f ^ 2 * (α ^ 2 * (m / f) / (4 + m / f))

/-- It is the level of `OneNumber.pair_level`. -/
theorem level_is {e m f : ℝ} (hm : 0 < m) (hf : 0 < f) : level (OneNumber.alpha e 1) m f = f ^ 2 * ((e / (8 * π)) ^ 2 / (128 / (m / f) + 32)) := by
  rw [OneNumber.pair_level (div_pos hm hf), level]

theorem level_form (α : ℝ) {m f : ℝ} (hm : 0 < m) (hf : 0 < f) : level α m f = α ^ 2 * m / 4 * (f ^ 2 / (f + m / 4)) := by
  unfold level; field_simp

/-! ## 2. Light on the way -/

/-- **A share that changes is another count of time for light.** `n` is the number of a link and `θ` the phase of its flux, `a` and `b` the two prices with all fixed factors. `N`, `Θ` is the wave of an empty place, and `T` counts time with `T' = f²`. -/
theorem light_goes {N Θ T f : ℝ → ℝ} {a b : ℝ} (hT : ∀ t, HasDerivAt T (f t ^ 2) t) (hN : ∀ s, HasDerivAt N (-(b * Θ s)) s) (hΘ : ∀ s, HasDerivAt Θ (a * N s) s) (t : ℝ) :
    HasDerivAt (fun t => N (T t)) (-(b * f t ^ 2 * Θ (T t))) t ∧ HasDerivAt (fun t => Θ (T t)) (a * f t ^ 2 * N (T t)) t := by
  constructor
  · exact ((hN (T t)).comp t (hT t)).congr_deriv (by ring)
  · exact ((hΘ (T t)).comp t (hT t)).congr_deriv (by ring)

/-- The rate of change of the bill `a n² + b θ²` of an empty place, for prices with the factors `x` and `y`. -/
theorem bill_moves {n θ x y : ℝ → ℝ} {a b : ℝ} (hn : ∀ t, HasDerivAt n (-(b * y t * θ t)) t) (hθ : ∀ t, HasDerivAt θ (a * x t * n t) t) (t : ℝ) :
    HasDerivAt (fun t => a * n t ^ 2 + b * θ t ^ 2) (2 * a * b * (x t - y t) * n t * θ t) t := by
  refine ((((hn t).pow 2).const_mul a).add (((hθ t).pow 2).const_mul b)).congr_deriv ?_
  push_cast; ring

/-- **The units of light are kept, for each history**, if both prices have one factor. The bill in ticks over the rate in ticks is this bill over a fixed number. -/
theorem units_kept {n θ g : ℝ → ℝ} {a b : ℝ} (hn : ∀ t, HasDerivAt n (-(b * g t * θ t)) t) (hθ : ∀ t, HasDerivAt θ (a * g t * n t) t) (t s : ℝ) :
    a * n t ^ 2 + b * θ t ^ 2 = a * n s ^ 2 + b * θ s ^ 2 := by
  have d (t) : HasDerivAt (fun t => a * n t ^ 2 + b * θ t ^ 2) 0 t := (bill_moves hn hθ t).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t s

/-- With two factors the bill moves wherever number and phase are both there. -/
theorem units_change {a b x y n θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) (hθ : θ ≠ 0) : 2 * a * b * (x - y) * n * θ = 0 ↔ x = y := by
  simp [ha, hb, hn, hθ, sub_eq_zero]

/-! ## 3. The shift -/

/-- The rate of the line at hand over that of the light that came. The light had the rate `level` at `fe`, with the turn `level/(c fe²)`, and has the rate `c fo²` for each unit of turn now. -/
def shiftOf (α m c fe fo : ℝ) : ℝ := level α m fo / (c * fo ^ 2 * (level α m fe / (c * fe ^ 2)))

theorem shift {α m c fe fo : ℝ} (hα : α ≠ 0) (hm : 0 < m) (hc : 0 < c) (he : 0 < fe) (ho : 0 < fo) : shiftOf α m c fe fo = (fe + m / 4) / (fo + m / 4) := by
  rw [shiftOf, level_form α hm ho, level_form α hm he]
  have : fe + m / 4 ≠ 0 := by positivity
  have : fo + m / 4 ≠ 0 := by positivity
  field_simp

/-- **How far it is from `fe/fo`.** The part is less than `m/(4 fo)`. -/
theorem shift_light {m fe fo : ℝ} (hm : 0 < m) (ho : 0 < fo) (far : fo < fe) : (fe + m / 4) / (fo + m / 4) < fe / fo ∧ fe / fo - (fe + m / 4) / (fo + m / 4) < m / (4 * fo) * (fe / fo) := by
  have he := ho.trans far
  have p : 0 < fo + m / 4 := by positivity
  constructor
  · rw [div_lt_div_iff₀ p ho]; nlinarith
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ p]
    have : (fe / fo - m / (4 * fo) * (fe / fo)) * (fo + m / 4) = fe - fe * (m / 4) ^ 2 / fo ^ 2 := by field_simp; ring
    rw [this]
    have : 0 < fe * (m / 4) ^ 2 / fo ^ 2 := by positivity
    linarith

/-- **Two kinds of matter see two shifts.** -/
theorem two_kinds {m m' fe fo : ℝ} (hm : 0 < m) (hm' : 0 < m') (ho : 0 < fo) (far : fo < fe) : (fe + m / 4) / (fo + m / 4) = (fe + m' / 4) / (fo + m' / 4) ↔ m = m' := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have : (fe - fo) * (m - m') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · rintro rfl; rfl

/-! ## 4. Along and across -/

/-- The way of the light in places, from the wait `w` to the wait `o` of the observer. `v u` is the change of the wait in a tick at the wait `u`, and light goes `c/u²` in a tick. -/
def way (c : ℝ) (v : ℝ → ℝ) (o w : ℝ) : ℝ := ∫ u in w..o, c / (u ^ 2 * v u)

/-- **How shift and way go together.** -/
theorem along {c o w : ℝ} {v : ℝ → ℝ} (hw : 0 < w) (le : w ≤ o) (cont : ContinuousOn v (Set.Ioi 0)) (pos : ∀ u, 0 < u → 0 < v u) :
    HasDerivAt (way c v o) (-(c / (w ^ 2 * v w))) w ∧ HasDerivAt (fun w => o / w) (-(o / w ^ 2)) w := by
  have g : ContinuousOn (fun u => c / (u ^ 2 * v u)) (Set.Ioi 0) :=
    continuousOn_const.div ((continuousOn_id.pow 2).mul cont) fun u hu => mul_ne_zero (pow_ne_zero 2 (ne_of_gt hu)) (pos u hu).ne'
  constructor
  · refine integral_hasDerivAt_left ?_ ?_ (g.continuousAt (Ioi_mem_nhds hw))
    · exact (g.mono fun u hu => by rw [Set.uIcc_of_le le] at hu; exact hw.trans_le hu.1).intervalIntegrable
    · exact g.stronglyMeasurableAtFilter isOpen_Ioi _ hw
  · have := (hasDerivAt_inv hw.ne').const_mul o
    exact this.congr_deriv (by field_simp)

/-- What is seen along over what is seen across: the way, times the change of the shift for each place. -/
def ratio (c : ℝ) (v : ℝ → ℝ) (o w : ℝ) : ℝ := way c v o w * (-(o / w ^ 2) / -(c / (w ^ 2 * v w)))

/-- **It is the rate at the source times what the rates on the way add up to.** The price of light is gone. -/
theorem ratio_is {c o w : ℝ} {v : ℝ → ℝ} (hc : 0 < c) (hw : 0 < w) (hv : 0 < v w) : ratio c v o w = o * v w * ∫ u in w..o, 1 / (u ^ 2 * v u) := by
  have e : way c v o w = c * ∫ u in w..o, 1 / (u ^ 2 * v u) := by
    rw [way, ← intervalIntegral.integral_const_mul]; congr 1; funext u; ring
  rw [ratio, e]; field_simp

/-! ## 5. The law of lines -/

/-- **With the bill of lines and no load the ratio is `K log K`.** -/
theorem lines_ratio {c h o w : ℝ} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (le : w ≤ o) : ratio c (fun u => h / u) o w = o / w * log (o / w) := by
  rw [ratio_is hc hw (by positivity)]
  have : ∫ u in w..o, 1 / (u ^ 2 * (h / u)) = 1 / h * log (o / w) := by
    rw [← integral_one_div_of_pos hw (hw.trans_le le), ← intervalIntegral.integral_const_mul]
    refine integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le le] at hu
    have := hw.trans_le hu.1
    field_simp
  rw [this]; field_simp

/-! ## 6. A bound for all that only slows -/

/-- **The ratio is at least `K log K`**, if `u · v u` does not go up. -/
theorem bound {c o w : ℝ} {v : ℝ → ℝ} (hc : 0 < c) (hw : 0 < w) (le : w ≤ o) (cont : ContinuousOn v (Set.Icc w o)) (pos : ∀ u ∈ Set.Icc w o, 0 < v u)
    (slows : ∀ u ∈ Set.Icc w o, u * v u ≤ w * v w) : o / w * log (o / w) ≤ ratio c v o w := by
  have vw := pos w ⟨le_rfl, le⟩
  rw [ratio_is hc hw vw]
  have i1 : IntervalIntegrable (fun u => 1 / (w * v w) * (1 / u)) volume w o :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun u hu => by
      rw [Set.uIcc_of_le le] at hu; exact (hw.trans_le hu.1).ne')).intervalIntegrable
  have i2 : IntervalIntegrable (fun u => 1 / (u ^ 2 * v u)) volume w o := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le le]
    exact continuousOn_const.div ((continuousOn_id.pow 2).mul cont) fun u hu => mul_ne_zero (pow_ne_zero 2 (hw.trans_le hu.1).ne') (pos u hu).ne'
  have m := integral_mono_on le i1 i2 fun u hu => by
    have u0 := hw.trans_le hu.1
    have := pos u hu
    rw [one_div_mul_one_div, show u ^ 2 * v u = (u * v u) * u by ring]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (slows u hu) u0.le)
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hw (hw.trans_le le)] at m
  calc o / w * log (o / w) = o * v w * (1 / (w * v w) * log (o / w)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left m (by have := hw.trans_le le; positivity)

/-- **The way is at most that of the coasting sky** with the same rate now. -/
theorem distance_bound {c o w : ℝ} {v : ℝ → ℝ} (hc : 0 < c) (hw : 0 < w) (le : w ≤ o) (cont : ContinuousOn v (Set.Icc w o)) (pos : ∀ u ∈ Set.Icc w o, 0 < v u)
    (slows : ∀ u ∈ Set.Icc w o, o * v o ≤ u * v u) : way c v o w ≤ c / (o * v o) * log (o / w) := by
  have o0 := hw.trans_le le
  have vo := pos o ⟨le, le_rfl⟩
  have i1 : IntervalIntegrable (fun u => c / (o * v o) * (1 / u)) volume w o :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun u hu => by
      rw [Set.uIcc_of_le le] at hu; exact (hw.trans_le hu.1).ne')).intervalIntegrable
  have i2 : IntervalIntegrable (fun u => c / (u ^ 2 * v u)) volume w o := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le le]
    exact continuousOn_const.div ((continuousOn_id.pow 2).mul cont) fun u hu => mul_ne_zero (pow_ne_zero 2 (hw.trans_le hu.1).ne') (pos u hu).ne'
  have m := integral_mono_on le i2 i1 fun u hu => by
    have u0 := hw.trans_le hu.1
    rw [div_mul_div_comm, mul_one, show u ^ 2 * v u = (u * v u) * u by ring]
    exact div_le_div_of_nonneg_left hc.le (by positivity) (mul_le_mul_of_nonneg_right (slows u hu) u0.le)
  rwa [intervalIntegral.integral_const_mul, integral_one_div_of_pos hw o0] at m

/-- **Lines with kept matter and light only slow.** -/
theorem kept_loads {C M L u u' : ℝ} {v : ℝ → ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hu : 0 < u) (le : u ≤ u') (pos : ∀ x, 0 < x → 0 < v x)
    (law : ∀ x, 0 < x → 3 * v x ^ 2 = C / x ^ 2 + M / x ^ 3 + L / x ^ 4) : u' * v u' ≤ u * v u := by
  have hu' := hu.trans_le le
  have e (x : ℝ) (hx : 0 < x) : (x * v x) ^ 2 = (C + M / x + L / x ^ 2) / 3 := by
    have : (x * v x) ^ 2 = x ^ 2 * (3 * v x ^ 2) / 3 := by ring
    rw [this, law x hx]; field_simp
  have := pos u hu
  have := pos u' hu'
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [e u hu, e u' hu']
  have a : M / u' ≤ M / u := div_le_div_of_nonneg_left hM hu le
  have b : L / u' ^ 2 ≤ L / u ^ 2 := div_le_div_of_nonneg_left hL (by positivity) (by gcongr)
  linarith

end PMCosmology.SeenByAtoms
