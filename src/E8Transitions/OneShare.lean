import E8Transitions.OneNumber
import E8Transitions.LoadedHop
import E8Transitions.EvenSky

/-!
# One number for each tick: the free share of all sites

Let the free share `f` be the same at all places, and let it change with time. No node moves, and no place is added. What does a record see?

**1. The links have to follow the hop** (`links_follow`). `LoadedHop` counts the sites that a term needs: rest has `f`, a hop `f²`. For the links it has `f` for the number and `f³` for the flux. Their product is right, so light keeps the speed of a hop. **But their ratio is not**: `site_count`: the strength of the pull, `α` of `OneNumber`, is then `α/f`. So `α` is larger at a loaded place, and a link there has another impedance.
* `links_follow`: light keeps the speed of matter **and** `α` stays, exactly if the number and the flux both have `f²`. So the prices of the links are prices in the pace of a hop, as `OneNumber.prices` has them, and not a count of sites.
* `no_echo`: with other powers light is sent back in part where the share changes (`echo`). With `f²` and `f²` nothing comes back. This is impedance matching. So if light is to pass loaded places with no loss, the same is forced with no word on `α`.

**2. What is seen, if the links follow.** A record of mass `m` has the rate `m f`, and what hops has `f²`.
* `red`: a wave keeps its number of waves for each hop. The same transition gives a shorter wave when `f` is smaller. **So old light is red by the factor `f(then)/f(now)`.**
* `shrinks`: an atom is `f` times as large in hops. All sizes go alike, so no ruler shows it.
* `own_rate`: the rate of the stretch in own time is **the change of the wait `w = 1/f` in one tick**. A site is free once in `w` ticks.

**3. A steady push is a wait that grows by the same amount in each tick** (`steady_iff`). The rate in own time is one number `h` exactly if `w = w₀ + h t`. So `Λ = 3 h²` says that each tick leaves the same small piece of work undone, at each site. This is the only stretch that looks the same at each own time.
* The bill of `EvenSky.line_count` does not do this: with it the added wait gets smaller as `1/w` (`lines_fade`).

**4. Weights** (`pull_stays`). The depth of a load at a given number of atoms away stays the same only if the load counts with its bill for each tick, `m f`, against all services. If it counted against the services that are left, gravity would get stronger as `1/f`.

**What this is and what not.** It is the sky of C. Wetterich ("Universe without expansion", arXiv 1303.6878) on the lattice. It is another set of names for an even stretch (`EvenSky`), so no measurement in the sky tells the two apart. What it gives is the question in a form that E8 can answer: **what adds the same wait to each site in each tick?** Nothing here does.

**Premises.** The rule of `LoadedHop` for rest and hops. The share is the same at all places. It changes slowly against each wave.
-/

noncomputable section
namespace E8Transitions.OneShare
open Real

/-! ## 1. The links -/

/-- The strength of the pull at the share `f`, if the number of a link has the power `p`. -/
def pull (e c f : ℝ) (p : ℕ) : ℝ := OneNumber.alpha (e * f ^ p) (c * f ^ 2)

theorem pull_is {e c f : ℝ} (hf : 0 < f) (p : ℕ) : pull e c f p = OneNumber.alpha e c * (f ^ p / f ^ 2) := by
  unfold pull OneNumber.alpha
  have := pow_pos hf 2
  by_cases h : c = 0
  · simp [h]
  · field_simp

/-- **With the count of sites the pull is stronger at a loaded place.** -/
theorem site_count {e c f : ℝ} (hf : 0 < f) : pull e c f 1 = OneNumber.alpha e c / f := by
  rw [pull_is hf]; field_simp

theorem power_iff {f : ℝ} (h0 : 0 < f) (h1 : f < 1) (p q : ℕ) : f ^ p = f ^ q ↔ p = q :=
  ⟨fun h => pow_right_injective₀ h0 h1.ne h, fun h => by rw [h]⟩

/-- **Light keeps the speed of a hop and the pull stays, exactly if number and flux both go as a hop.** -/
theorem links_follow {e b c f : ℝ} (he : 0 < e) (hb : 0 < b) (hc : 0 < c) (h0 : 0 < f) (h1 : f < 1) (fast : e * b = 64 * c ^ 2) (p q : ℕ) :
    ((e * f ^ p) * (b * f ^ q) = 64 * (c * f ^ 2) ^ 2 ∧ pull e c f p = OneNumber.alpha e c) ↔ p = 2 ∧ q = 2 := by
  have a0 : OneNumber.alpha e c ≠ 0 := by unfold OneNumber.alpha; positivity
  have eb : e * b ≠ 0 := (mul_pos he hb).ne'
  have s : (e * f ^ p) * (b * f ^ q) = 64 * (c * f ^ 2) ^ 2 ↔ p + q = 4 := by
    rw [show (e * f ^ p) * (b * f ^ q) = e * b * f ^ (p + q) by rw [pow_add]; ring, show 64 * (c * f ^ 2) ^ 2 = e * b * f ^ 4 by rw [fast]; ring, mul_right_inj' eb]
    exact power_iff h0 h1 _ _
  have t : pull e c f p = OneNumber.alpha e c ↔ p = 2 := by
    rw [pull_is h0]
    constructor
    · intro h
      have : f ^ p / f ^ 2 = 1 := mul_left_cancel₀ a0 (by rw [h, mul_one])
      exact (power_iff h0 h1 _ _).1 ((div_eq_one_iff_eq (pow_pos h0 2).ne').1 this)
    · rintro rfl; rw [div_self (pow_pos h0 2).ne', mul_one]
  rw [s, t]; omega

/-- The part of light that is sent back where the impedance of the links goes from `z` to `z'`. -/
def echo (z z' : ℝ) : ℝ := ((z' - z) / (z' + z)) ^ 2

/-- The impedance of the links: the root of the price of the number over that of the flux. -/
def impedance (e b : ℝ) : ℝ := √(e / b)

/-- **Nothing is sent back at a loaded place, exactly if number and flux go alike.** -/
theorem no_echo {e b f : ℝ} (he : 0 < e) (hb : 0 < b) (h0 : 0 < f) (h1 : f < 1) (p q : ℕ) : echo (impedance e b) (impedance (e * f ^ p) (b * f ^ q)) = 0 ↔ p = q := by
  have z : 0 < impedance e b := Real.sqrt_pos.2 (by positivity)
  have z' : 0 < impedance (e * f ^ p) (b * f ^ q) := Real.sqrt_pos.2 (by positivity)
  rw [echo, sq_eq_zero_iff, div_eq_zero_iff, or_iff_left (by linarith), sub_eq_zero]
  unfold impedance
  rw [Real.sqrt_inj (by positivity) (by positivity), div_eq_div_iff (by positivity) hb.ne', ← power_iff h0 h1 p q]
  have k : e * b ≠ 0 := (mul_pos he hb).ne'
  constructor
  · intro h; exact mul_left_cancel₀ k (by linarith)
  · intro h; rw [h]; ring

/-! ## 2. What is seen -/

/-- The waves for each hop, of light from a transition with the part `s` of the rest rate, at the share `f`. Light has the rate `c f²` for each. -/
def waves (s m c f : ℝ) : ℝ := s * (m * f) / (c * f ^ 2)

/-- **Old light is red.** It keeps its waves for each hop, and the same transition now gives more of them. -/
theorem red {s m c f f' : ℝ} (hs : s ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hf' : f' ≠ 0) : waves s m c f' / waves s m c f = f / f' := by
  unfold waves; field_simp

/-- The size of an atom in hops: one over the pull times the mass `m/f` that it has there (`LoadedHop.loaded_is`). -/
def size (α m f : ℝ) : ℝ := 1 / (α * (m / f))

/-- **All atoms shrink alike**, in the ratio of the shares. -/
theorem shrinks {α m f f' : ℝ} (hα : α ≠ 0) (hm : m ≠ 0) (hf : f ≠ 0) (hf' : f' ≠ 0) : size α m f' / size α m f = f' / f := by
  unfold size; field_simp

/-- **The rate of the stretch is the wait that one tick adds.** Own time goes at the share, `1/w`, and lengths in own units as `w`. -/
theorem own_rate {w v : ℝ} (hw : 0 < w) : EvenSky.rate (fun w => 1 / w) w v = v := by
  unfold EvenSky.rate; field_simp

/-! ## 3. A steady push -/

/-- **The rate is one number for all time exactly if each tick adds the same wait.** -/
theorem steady_iff {w v : ℝ → ℝ} (h : ℝ) (pos : ∀ t, 0 ≤ t → 0 < w t) :
    (∀ t, 0 ≤ t → EvenSky.rate (fun w => 1 / w) (w t) (v t) = h) ↔ ∀ t, 0 ≤ t → v t = h := by
  constructor
  · intro H t ht; rw [← H t ht, own_rate (pos t ht)]
  · intro H t ht; rw [own_rate (pos t ht), H t ht]

/-- Then the wait is a line. -/
theorem steady_wait {w v : ℝ → ℝ} {h : ℝ} (dw : ∀ t, HasDerivAt w (v t) t) (same : ∀ t, v t = h) (t : ℝ) : w t = w 0 + h * t := by
  have d : ∀ t, HasDerivAt (fun t => w t - h * t) 0 t := fun t =>
    ((dw t).sub ((hasDerivAt_id t).const_mul h)).congr_deriv (by rw [same t]; ring)
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simp only [mul_zero, sub_zero] at c
  linarith

/-- **With the bill of lines the added wait fades** as one over the wait, with no load. -/
theorem lines_fade {w v C : ℝ} (hw : 0 < w) (kept : EvenSky.bill (fun w => 1 / w) (fun _ => 0) w v = -C) : v ^ 2 = C / 3 / w ^ 2 := by
  have l := EvenSky.line_count hw kept
  rw [own_rate hw] at l
  field_simp at l ⊢; linarith

/-! ## 4. Weights -/

/-- The depth at `n` atoms from a load that counts with the power `s` of the share. One atom is `f` hops, up to a factor. -/
def depthAt (g m f n : ℝ) (s : ℕ) : ℝ := g * (m * f ^ s) / (n * f)

/-- **Gravity stays exactly if a load counts with its bill for each tick.** -/
theorem pull_stays {g m f n : ℝ} (hg : g ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) (h0 : 0 < f) (h1 : f < 1) (s : ℕ) : depthAt g m f n s = depthAt g m 1 n s ↔ s = 1 := by
  unfold depthAt
  rw [one_pow, mul_one, mul_one, div_eq_div_iff (mul_ne_zero hn h0.ne') hn, ← power_iff h0 h1 s 1, pow_one]
  have k : g * m * n ≠ 0 := mul_ne_zero (mul_ne_zero hg hm) hn
  constructor
  · intro h; exact mul_left_cancel₀ k (by linarith)
  · intro h; rw [h]; ring

end E8Transitions.OneShare
