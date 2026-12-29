import E8Transitions.LoadSource
import E8Transitions.WaysToGrow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One model of a load: what `f` is, what neighbours share, and what more places would do

The words "free share" were used for a site, for a service and for a mean over time. Here is one model for all. **In each tick each site is free or not, and `f` is the chance that it is free.** Nothing about services is needed.

**1. The share and the wait are one thing.** `mean_wait`: if the ticks do not depend on each other, a site is free after `1/f` ticks in the mean. So `w = 1/f` is the mean wait, and the mean of "free" and the mean of the wait say the same. `never`: that a site is not free in `n` ticks in a row has the chance `(1 − f)ⁿ`. A long wait is not a horizon. A horizon is the chance `0` to be free, for good.

**2. The bend of light says how neighbours hang together.** A hop needs both ends. Let `g` be the chance that both are free.
* `hop_range`: `g` lies between `2f − 1` and `f`.
* `block`: if a load takes neighbours together, so that `g = f`, then three are free with `f` too. **Then each term pays `f` once: `α` stays, the links follow, and light is not bent by space at all** (`FreeShare.bend_is` at `p = 1`).
* `apart`: the measured bend, `p = 2`, is `g = f²` and no other `g`. So `f²` for a hop and `f` for a hop are both right, each for its own kind of load. **The measured bend says that the loads of neighbours do not depend on each other.** This is what `LoadedHop.all_free` takes as its premise.

**3. More places at a load are the same metric.** `same_long`: a wave with the turn `k` for each old place has the same rate in both pictures, if it is long: on the old places with rest `f` and hop `f²`, and on `1/f` times as many places with rest `f` and hop `f`. So clocks, rulers, round trips and the bend agree, and not only one time of crossing. By number, with a load that is not even (`tools/more_places.py`): all low rates of a closed line agree, and the difference falls to zero as the waves get long. **They part only in short waves, and so in the drift of the pull.**

**4. But E8 has no such places.** `no_longer`: the hidden steps of E8 (`WaysToGrow.hidden`) do not move in space. A way through a load that also takes hidden steps passes the same places in space. So hidden addresses put no new places between two others. **The lead of `LoadSource.more_places` is closed for the addresses of E8.** What moves things apart in hops is only that they move.

**5. Where a steady push can come from.**
* `each_push`: if a tick counts volume, each number `k` gives a sky with no load that obeys `EvenSky.Moves`, with the kept bill `k²/3`. **So no rule at a place fixes the amount, and then no act has to add anything: the push is what is kept from the start.**
* `one_term`: a bill `ε` for each own volume and the kept bill `C` come into that law only as the sum. The sky can not tell them apart.
* `site_bill`: **but a bill that the empty sites pay is no push, if the set of sites is fixed.** An atom gets smaller against a hop, so an own volume has fewer and fewer sites. The bill then thins out as matter does, or as light does.
* So with a fixed set of sites one thing is left here: the kept bill of the start, with a tick that counts volume. The free sites of `LoadedHop` give the law of lines instead. `ChangeOfShare` settles it for lines, if ripples of the depth run with light.

**What is left open.** On E8 the places are fixed, neighbours have loads that do not depend on each other, and so an atom gets smaller against a hop at a load. Then the pull far away drifts, if the price of the links stays and the flow of `tools/link_screening.py` is right. One of the two has to go.

**Premises.** Ticks do not depend on each other in 1. Long waves in 3. The law of `EvenSky` with a tick that counts volume in 5.
-/

noncomputable section
namespace E8Transitions.OneModel
open Finset

/-! ## 1. The share and the wait -/

/-- **The mean wait is `1/f`.** The first free tick is the tick `n + 1` with the chance `f (1 − f)ⁿ`. -/
theorem mean_wait {f : ℝ} (h0 : 0 < f) (h1 : f ≤ 1) : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (f * (1 - f) ^ n)) (1 / f) := by
  have r : ‖1 - f‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one r).mul_left f
  have b := (hasSum_geometric_of_norm_lt_one r).mul_left f
  have e : f * ((1 - f) / (1 - (1 - f)) ^ 2) + f * (1 - (1 - f))⁻¹ = 1 / f := by
    rw [sub_sub_cancel]; field_simp; ring
  rw [← e]
  exact (a.add b).congr_fun fun n => by ring

/-- Not free in `n` ticks in a row: the chance is never zero for `f < 1`, and it goes to zero. -/
theorem never {f : ℝ} (h0 : 0 < f) (h1 : f < 1) : (∀ n : ℕ, 0 < (1 - f) ^ n) ∧ Filter.Tendsto (fun n : ℕ => (1 - f) ^ n) Filter.atTop (nhds 0) :=
  ⟨fun n => pow_pos (sub_pos.2 h1) n, tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)⟩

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
end Chance

/-- **The measured bend is independence of neighbours, and nothing else.** The hop has the chance `g = f^p`. -/
theorem apart {f p : ℝ} (h0 : 0 < f) (h1 : f < 1) (hp : p ≠ 0) : CellReadings.bend (1 - 1 / p) = 1 ↔ f ^ p = f ^ 2 := by
  rw [(FreeShare.bend_is hp).2, ← Real.rpow_natCast f 2, Real.rpow_right_inj h0 h1.ne]
  push_cast
  constructor <;> intro h <;> linarith

/-! ## 3. More places -/

/-- The square of the rate of a long wave: rest `r`, and the speed `s` for the turn `k` at each place. -/
def long (r s k : ℝ) : ℝ := (s * k) ^ 2 + r ^ 2

/-- **The same rate in both pictures.** With `1/f` times as many places a wave turns by `f k` at each. -/
theorem same_long (f m c k : ℝ) : long (f * m) (c * f ^ 2) k = long (f * m) (c * f) (f * k) := by unfold long; ring

/-! ## 4. The hidden steps -/

open Space in
/-- **Hidden steps do not move in space.** -/
theorem no_longer (d : Fin 8 → ℤ) (c : Fin 3 → ℤ) : place (d + ∑ i, c i • WaysToGrow.hidden i) = place d := by
  have h := ((WaysToGrow.hidden_iff (∑ i, c i • WaysToGrow.hidden i)).2 ⟨c, rfl, fun c' e => ?_⟩).1
  · rw [place_add, h, add_zero]
  · have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e3 := congrFun e 3
    simp [Fin.sum_univ_three, WaysToGrow.hidden] at e0 e1 e3
    funext i; fin_cases i <;> simp <;> omega

/-! ## 5. The amount of the push -/

/-- **Each amount is allowed.** `v` is the change of the size in a tick, and `acc` the change of `v`. -/
theorem each_push {a : ℝ} (ha : 0 < a) (k : ℝ) :
    HasDerivAt (fun a => k / (3 * a ^ 2)) (-2 * k / (3 * a ^ 3)) a ∧
    EvenSky.Moves (fun a => 1 / a ^ 3) a (k / (3 * a ^ 2)) (-2 * k / (3 * a ^ 3) * (k / (3 * a ^ 2))) (-3 / a ^ 4) 0 ∧
    EvenSky.bill (fun a => 1 / a ^ 3) (fun _ => 0) a (k / (3 * a ^ 2)) = -(k ^ 2 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_pow 2 a).const_mul 3).fun_inv (by positivity) |>.const_mul k
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => by simp [div_eq_mul_inv])
    push_cast; field_simp
  · unfold EvenSky.Moves; field_simp; ring
  · unfold EvenSky.bill; field_simp; ring

/-- **A constant of the start and a bill of the vacuum are one term.** -/
theorem one_term {ρ : ℝ → ℝ} {a v C ε : ℝ} (ha : 0 < a) : EvenSky.bill (fun a => 1 / a ^ 3) (fun a => ρ a + ε) a v = -C ↔ EvenSky.bill (fun a => 1 / a ^ 3) ρ a v = -(C + ε) := by
  have : EvenSky.bill (fun a => 1 / a ^ 3) (fun a => ρ a + ε) a v = EvenSky.bill (fun a => 1 / a ^ 3) ρ a v + ε := by
    unfold EvenSky.bill; field_simp; ring
  rw [this]; constructor <;> intro h <;> linarith

/-- The bill of the empty sites on a fixed set, for each own volume and in units of a record: a site pays `ε f^q`, a record `f`, and an own volume has `f³` sites. -/
def siteBill (ε f : ℝ) (q : ℕ) : ℝ := ε * f ^ q / f * f ^ 3

/-- **It thins out.** With the size `a = 1/f` it goes as `1/a³` if a site pays as a record at rest, and as `1/a⁴` if it pays as a hop. -/
theorem site_bill (ε : ℝ) {a : ℝ} (ha : 0 < a) : siteBill ε (1 / a) 1 = ε / a ^ 3 ∧ siteBill ε (1 / a) 2 = ε / a ^ 4 := by
  constructor <;> (unfold siteBill; field_simp)

end E8Transitions.OneModel
