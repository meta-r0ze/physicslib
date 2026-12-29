import E8Transitions.LoadedHop
import E8Transitions.ShareLimits

/-!
# What the free share is, and what follows

`f` was read in two ways: as a count of free services in one refresh, a whole number over `688`, and as a chance, the mean of `LoadedHop.all_free`. The two are not the same, and only one can hold.

**1. It is a chance.**
* `weak_no_count`: a depth of less than one part in `688` is no count in one refresh. At the sun the depth is `2 · 10⁻⁶`. **So already weak gravity needs the mean.** The factors `f` and `f²` of rest and hop are means as well.
* `floor_stays`: a mean over many refreshes does not get below `1/688`, if each refresh keeps one service. `some_full`: below this some refresh is full.
* `all_used`, `full_happens`: with a chance `f` for each service, all `n` are in use with the chance `(1 − f)ⁿ`, which is never zero. This takes the services as independent, and `OneModel` does without it: there `f` is the chance that a site is free in a tick, and nothing is said about services. A site with a full refresh waits for the next one. It is not a horizon, which has `f = 0`.
* **So the tops of a stretch, `688` (`ShareLimits.whole_top`, `CellReadings.top_any_count`) and `5.2` (`Fill.stretch_has_top`), are no tops of this share.** They hold if each refresh of each site keeps a free service, and nothing in the rule of `LoadedHop` asks for this. At the share `1/1090` about half of the refreshes would be full.

**2. The drift of the pull is not the fault of the rule for a hop.** Let rest have the factor `f` and a hop `f^p`.
* `mass_stays`: the mass in prices of a hop stays exactly for `p = 1`. Then the pull far away does not drift (`ShareLimits.far_drifts`).
* `bend_is`: light is bent by `p − 1` of the measured amount. So `p = 1` does not bend it by space at all, and the measured bend asks for `p = 2`.
* `bend_or_mass`: **so on a fixed set of sites one can not have the measured bend and a mass that stays the same in prices of a hop.** What is left for one `α` at all loads is that the price of the links follows, or that the vacuum does not weaken the pull as `tools/link_screening.py` has it.

**3. The rate governs itself, if a tick counts volume.** `gain`: what the rate (squared) is above its end value goes down by the factor by which matter thins out. This is the statement `gain ≤ 1` of a Governor (`PersistenceMechanics.PillarNecessity`), for this one number. `sign`: the kept bill is then not negative. **This is one statement and not a reading of the sky as a system**: no `Model` with its six parts is given.

**4. A count in digits.** `digits_fade`: a need that goes as the number of digits of a count grows by less than `1/t` in a tick. That the wait grows as this need is a premise.

**A share that falls alike on average.** `ShareLimits.comes_back` is for sites that are exactly alike. `tools/even_on_average.py` has a toy with two contents for each site and an update that can be run back. Its start is even only on average. The free share falls alike everywhere, and then it **levels off** at a number that the contents fix. So a world that is even on average may lose its share for a long time with few contents. A fall without end is not shown by this, and the toy is not E8.
-/

noncomputable section
namespace E8Transitions.FreeShare
open Finset Filter Topology

/-! ## 1. A count or a chance -/

/-- The free share of a window of refreshes, with `free r` of the `688` services free in the refresh `r`. -/
def share {R : Type*} [Fintype R] (free : R → ℕ) : ℝ := (∑ r, (free r : ℝ)) / (688 * Fintype.card R)

/-- **A depth less than one service is no count in one refresh.** -/
theorem weak_no_count {f : ℝ} (weak : 1 - 1 / 688 < f) (loaded : f < 1) : ¬ ∃ k : ℕ, f = (k : ℝ) / 688 := by
  rintro ⟨k, rfl⟩
  have a : (k : ℝ) < 688 := by linarith
  have b : (687 : ℝ) < k := by linarith
  have a' : k < 688 := by exact_mod_cast a
  have b' : 687 < k := by exact_mod_cast b
  omega

/-- **A mean does not help, as long as each refresh keeps one service.** -/
theorem floor_stays {R : Type*} [Fintype R] [Nonempty R] {free : R → ℕ} (one : ∀ r, 1 ≤ free r) : 1 / 688 ≤ share free := by
  have n : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have s : (Fintype.card R : ℝ) ≤ ∑ r, (free r : ℝ) := by
    calc (Fintype.card R : ℝ) = ∑ _r : R, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun r _ => by exact_mod_cast one r
  rw [share, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- **Below one service some refresh is full.** -/
theorem some_full {R : Type*} [Fintype R] [Nonempty R] {free : R → ℕ} (low : share free < 1 / 688) : ∃ r, free r = 0 := by
  by_contra h
  push Not at h
  exact absurd (floor_stays fun r => Nat.one_le_iff_ne_zero.2 (h r)) (not_le.2 low)

/-- **With a chance `f` for each service, all `n` of them are in use with the chance `(1 - f)ⁿ`.** The rule is that of `LoadedHop.all_free`, for "in use". -/
theorem all_used (n : ℕ) (f : ℝ) : ∑ s : Fin n → Bool, LoadedHop.chance (fun _ => 1 - f) s * (if ∀ x ∈ (univ : Finset (Fin n)), s x then 1 else 0) = (1 - f) ^ n := by
  have h := LoadedHop.all_free (fun _ : Fin n => 1 - f) univ
  rw [prod_const, card_univ, Fintype.card_fin] at h
  convert h

/-- So a full refresh is never ruled out: for each load, and for each count of services. -/
theorem full_happens {f : ℝ} (h : f < 1) (n : ℕ) : 0 < (1 - f) ^ n := pow_pos (sub_pos.2 h) n

/-! ## 2. The bend of light and the drift of the pull -/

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

/-! ## 3. The rate as something that governs itself -/

/-- What the rate is above the number it goes to. -/
def excess (v : ℝ → ℝ) (C a : ℝ) : ℝ := EvenSky.rate (fun a => 1 / a ^ 3) a (v a) ^ 2 - C / 3

/-- **The gain of the rate is the factor by which matter thins out.** So it is at most one as long as matter does not get denser, if a tick counts volume. -/
theorem gain {ρ v : ℝ → ℝ} {C a a' g : ℝ} (ha : 0 < a) (ha' : 0 < a') (kept : ∀ a, 0 < a → EvenSky.bill (fun a => 1 / a ^ 3) ρ a (v a) = -C) (thins : ρ a' = g * ρ a) :
    excess v C a' = g * excess v C a := by
  have x := EvenSky.volume_count ha (kept a ha)
  have y := EvenSky.volume_count ha' (kept a' ha')
  unfold excess
  have x' : EvenSky.rate (fun a => 1 / a ^ 3) a (v a) ^ 2 = (ρ a + C) / 3 := by linarith
  have y' : EvenSky.rate (fun a => 1 / a ^ 3) a' (v a') ^ 2 = (ρ a' + C) / 3 := by linarith
  rw [x', y', thins]; ring

/-- **The kept bill has the right sign by itself**: a sky that stretches without end while its matter thins out has `C ≥ 0`. -/
theorem sign {ρ v : ℝ → ℝ} {C : ℝ} (kept : ∀ a, 0 < a → EvenSky.bill (fun a => 1 / a ^ 3) ρ a (v a) = -C) (thins : Tendsto ρ atTop (𝓝 0)) : 0 ≤ C := by
  have := ge_of_tendsto' (ShareLimits.settles kept thins) fun a => sq_nonneg _
  linarith

/-! ## 4. A count in digits -/

/-- **A need that goes as the number of digits grows by less than `1/t` in a tick.** -/
theorem digits_fade {t : ℝ} (ht : 0 < t) : Real.log (t + 1) - Real.log t ≤ 1 / t := by
  rw [← Real.log_div (by positivity) ht.ne']
  have := Real.log_le_sub_one_of_pos (show 0 < (t + 1) / t by positivity)
  calc _ ≤ (t + 1) / t - 1 := this
    _ = 1 / t := by field_simp; ring

end E8Transitions.FreeShare
