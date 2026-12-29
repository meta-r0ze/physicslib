import E8Transitions.LightSpeed
import E8Transitions.CellReadings

/-!
# What does a load do to light, to matter and to a clock?

A load takes services of a site. `f` is the free share of what is left. The step is one pulse of one bill (`RootHop`), and each term of this bill acts at some sites. **A term can act only if each site that it needs is free.**

**This is a reading that no update in the repo has** (`OwnScale.never_waits`). `OwnScale.share_factors` gives the same factors for rest and hop, and the right ones for the links, from another premise: the bill counts the same for each own volume and own time.

**One rule for all terms** (`all_free`). If the loads of different sites do not depend on each other, the mean of a term is what it was, times the free share of **each site that it needs**. A site that is needed twice counts once, since free is free.

| Term | Sites | Factor |
| --- | --- | --- |
| Rest, the exchange of the two walls (`rest_needs`) | 1 | `f` |
| A hop and its way back (`hop_needs`) | 2 | `f²` |
| The flux of a triangle (`triangle_needs`) | 3 | `f³` |
| The number of a link | 1, the site that holds it (`one_owner`) | `f` |

**What follows for matter.** `loaded_is`: a wave of mass `m` in a loaded place turns as a wave of mass `m/f` in an empty one, with all rates times `f²`. So a clock slows by `f`, and what moves slows by `f²`. In the units of the own clock a hop is `1/f` long. `two_ends`: **this is the case `s = 1/2` of `CellReadings`, the only one that bends light as measured** (`CellReadings.bend_one_iff`). So the direction that was missing there is not needed. A rest term has one end and a hop has two.

**What follows for light.** `light_factor`: the square of its rate has the factor of a triangle times that of a number.
* `one_owner`: if one site holds the number of a link, light slows by `f²`, as a hop does. Then in a loaded place no wave of light breaks, for each mass (`loaded_whole`).
* `no_owner`: if no site holds it, light would be too fast, and it breaks into pairs of light matter. `two_owners`: if both ends or more hold it, light would be too slow, and charges shed it.

**So light on loaded links goes by the same metric as clocks and hops, if things last there.** This was the open reading of `PMCosmology.LoadedLight`.

**The count of sites is not right for the links by itself.** It has the speed of light right, which is the root of the product `f · f³`. But the ratio of the two is off: `OneShare.site_count` shows that the pull is then `α/f`, so it is stronger at a loaded place, and light is sent back in part where the load changes. `OneShare.links_follow`: for both to be right the number and the flux have `f²` each, as a hop. So read the rule for rest and hops, and let the links follow the hop.

**Limits.** An even load around the wave. The mean of the bill is the bill if the loads change fast against the wave. The even part of a hop is owned by the hop: `owned_by_hop` shows what happens if a site owns it. Then a load makes a light record heavier, and matter would be pushed away from loads.
-/

noncomputable section
namespace E8Transitions.LoadedHop
open Finset SilentPair OpenRoom LightSpeed

/-! ## The rule -/

/-- The chance that the sites `s` marks are the free ones, with loads that do not depend on each other. -/
def chance {X : Type*} [Fintype X] (f : X → ℝ) (s : X → Bool) : ℝ := ∏ x, if s x then f x else 1 - f x

/-- **The mean of a term that needs the sites `S`.** -/
theorem all_free {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℝ) (S : Finset X) : ∑ s : X → Bool, chance f s * (if ∀ x ∈ S, s x then 1 else 0) = ∏ x ∈ S, f x := by
  have e : ∀ s : X → Bool, chance f s * (if ∀ x ∈ S, s x then 1 else 0) = ∏ x, (if s x then f x else if x ∈ S then 0 else 1 - f x) := fun s => by
    by_cases h : ∀ x ∈ S, s x
    · rw [ite_eq_left h, mul_one, chance]
      refine prod_congr rfl fun x _ => ?_
      by_cases hs : s x
      · simp [hs]
      · have : x ∉ S := fun k => hs (h x k)
        simp [hs, this]
    · rw [ite_eq_right h, mul_zero]
      push Not at h
      obtain ⟨x, hx, hs⟩ := h
      exact (prod_eq_zero (mem_univ x) (by simp [hs, hx])).symm
  simp_rw [e]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x b => if b = true then f x else if x ∈ S then 0 else 1 - f x]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [← prod_subset (subset_univ S) fun x _ hx => by simp [hx]]
  exact prod_congr rfl fun x hx => by simp [hx]

section
variable {X : Type*} [DecidableEq X] (f : X → ℝ)
/-- Both walls of a site are at the site. It counts once. -/
theorem rest_needs (x : X) : ∏ y ∈ {x, x}, f y = f x := by simp
theorem hop_needs {x y : X} (h : x ≠ y) : ∏ z ∈ {x, y}, f z = f x * f y := prod_pair h
theorem triangle_needs {x y z : X} (h : x ≠ y) (h' : x ≠ z) (h'' : y ≠ z) : ∏ w ∈ {x, y, z}, f w = f x * f y * f z := by
  rw [prod_insert (by simp [h, h']), prod_pair h'', mul_assoc]
end

/-! ## Matter -/

/-- The rate along an axis with the free share `f`: the rest term has `f`, and each hop `f²`. -/
def loaded (f m q : ℝ) : ℝ := √(32 * (f ^ 2 * Real.sin q) ^ 2 + (f * m + f ^ 2 * (8 * (1 - Real.cos q))) ^ 2)

/-- **A loaded place is an empty one with slower rates and a larger mass.** -/
theorem loaded_is {f : ℝ} (hf : 0 < f) (m q : ℝ) : loaded f m q = f ^ 2 * omega (m / f) q := by
  rw [loaded, axis_rate, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ f ^ 2), ← Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ f ^ 2)]
  congr 1; unfold square; field_simp

/-- The clock of a record at rest slows by `f`. -/
theorem clock_slows {f m : ℝ} (hf : 0 ≤ f) (hm : 0 ≤ m) : loaded f m 0 = f * m := by
  simp [loaded, Real.sqrt_sq (mul_nonneg hf hm)]

/-- **One end for the clock and two for the hop**: with the speed `f²` the clock is the root of it, and a hop is as much longer. -/
theorem two_ends {f : ℝ} (hf : 0 < f) : CellReadings.clock (1 / 2) (f ^ 2) = f ∧ CellReadings.length (1 / 2) (f ^ 2) = 1 / f ∧ CellReadings.bend (1 / 2) = 1 := by
  refine ⟨?_, ?_, CellReadings.bend_values.2.2⟩
  · unfold CellReadings.clock
    rw [← Real.rpow_natCast, ← Real.rpow_mul hf.le]; norm_num
  · unfold CellReadings.length
    rw [← Real.rpow_natCast, ← Real.rpow_mul hf.le]; norm_num [Real.rpow_neg_one]

/-- **If a site owned the even part of its hops, a load would make a light record heavier.** The twelve hops have the even part `12`, less what goes out by them. -/
theorem owned_by_hop {f m : ℝ} (h1 : f < 1) (light : m < 12 * f) : m < f * (m + 12) - f ^ 2 * 12 := by nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 light)]

/-! ## Light -/

/-- The rate of light if `e` sites have to be free for the number of a link: three for the flux, and these. -/
def loadedLight (e : ℕ) (f k : ℝ) : ℝ := √(f ^ (3 + e)) * lightRate k

theorem light_factor (e : ℕ) {f : ℝ} (hf : 0 ≤ f) (k : ℝ) : loadedLight e f k ^ 2 = (f ^ 3 * f ^ e) * lightRate k ^ 2 := by
  rw [loadedLight, mul_pow, Real.sq_sqrt (by positivity), pow_add]

/-- **One owner: light slows as a hop does.** -/
theorem one_owner {f : ℝ} (k : ℝ) : loadedLight 1 f k = f ^ 2 * lightRate k := by
  rw [loadedLight, show f ^ (3 + 1) = (f ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- **Then no wave of light breaks in a loaded place**, for each mass and each load. -/
theorem loaded_whole {f m k q : ℝ} (hf : 0 < f) (hm : 0 < m) (h0 : 0 ≤ k) (h1 : k ≤ Real.pi) : loadedLight 1 f k < loaded f m q + loaded f m (k - q) := by
  rw [one_owner, loaded_is hf, loaded_is hf, ← mul_add]
  exact mul_lt_mul_of_pos_left (equal_whole (div_pos hm hf) h0 h1) (by positivity)

/-- The rate of light in the units of a hop. -/
theorem in_hops (e : ℕ) {f : ℝ} (hf : 0 < f) (k : ℝ) : loadedLight e f k = f ^ 2 * (√(f ^ (3 + e)) / f ^ 2 * lightRate k) := by
  unfold loadedLight; field_simp

/-- **No owner: light breaks up** into pairs of light matter. -/
theorem no_owner {f : ℝ} (hf : 0 < f) (h1 : f < 1) : ∃ k, 0 < k ∧ k < Real.pi ∧ ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ → loaded f m (k / 2) + loaded f m (k - k / 2) < loadedLight 0 f k := by
  have a : 1 < √(f ^ (3 + 0)) / f ^ 2 := by
    rw [one_lt_div (by positivity)]
    refine Real.lt_sqrt_of_sq_lt ?_
    calc (f ^ 2) ^ 2 = f ^ 4 := by ring
      _ < f ^ (3 + 0) := pow_lt_pow_right_of_lt_one₀ hf h1 (by norm_num)
  obtain ⟨k, k0, k1, m₀, hm, h⟩ := faster_breaks a
  refine ⟨k, k0, k1, m₀ * f, by positivity, fun m m0 mm => ?_⟩
  rw [in_hops 0 hf, loaded_is hf, loaded_is hf, ← mul_add]
  exact mul_lt_mul_of_pos_left (h _ (by positivity) (by rwa [div_lt_iff₀ hf])) (by positivity)

/-- **Two owners or more: charges shed light**, at a motion that does not depend on the mass, for each small mass. -/
theorem two_owners {f : ℝ} (hf : 0 < f) (h1 : f < 1) {e : ℕ} (he : 2 ≤ e) : ∃ t > 0, ∃ m₀ > 0, ∀ m, 0 < m → m < m₀ → loaded f m 0 + loadedLight e f (t * m) < loaded f m (t * m) := by
  have a : √(f ^ (3 + e)) / f ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    calc f ^ (3 + e) < f ^ 4 := pow_lt_pow_right_of_lt_one₀ hf h1 (by omega)
      _ = (f ^ 2) ^ 2 := by ring
  obtain ⟨t, t0, m₀, hm, h⟩ := sheds_slow (by positivity) a
  refine ⟨t / f, by positivity, m₀ * f, by positivity, fun m m0 mm => ?_⟩
  have := h (m / f) (by positivity) (by rwa [div_lt_iff₀ hf])
  rw [show t * (m / f) = t / f * m by ring] at this
  rw [in_hops e hf, loaded_is hf, loaded_is hf, ← mul_add]
  exact mul_lt_mul_of_pos_left this (by positivity)

end E8Transitions.LoadedHop
