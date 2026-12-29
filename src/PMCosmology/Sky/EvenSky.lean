import PMCosmology.Sky.Fill
import PMCosmology.Sky.Horizon
import E8Transitions.LoadedSite

/-!
# What pushes an even sky? The count of a tick

`Horizon.no_even_push`: nothing pushes, if the field law holds at each site. That theorem is for a field **at rest**. It says nothing on a change that is the same at all places and goes on in time (`Horizon.even_load_free`, `MovingPull.even_wave_free`). This module has the law of such a change.

**The sky.** All places are alike. The size of a cell is `a`, and one tick is worth the time `N`. How `N` goes with `a` is the **count of a tick**.

| Count | Rule | Where it is from |
| --- | --- | --- |
| Volume | `N = 1/a³` | `E8Action.CountedEvents`: a cell keeps its number of events |
| Lines | `N = 1/a` | `N b = 1`, as near a load to first order (`LoadedSite.outcome`) |

**1. The bill is kept** (`bill_kept`). The bill of an even sky for each tick is that of its load less that of the stretch, `3 a a'²/N`. This is the cost of `Growth.einstein_growing`, and the only one that names do not change (`CountedEvents.counted_cost_unique`). If the sky moves by this bill, it is one number for all time. Call it `−C`.

**2. So the law is** (`law`) `3H² = ρ + C/(N a³)`, in own time. **What is left of the bill is a push or not, by the count alone:**
* `volume_count`: if a tick counts volume, `C` is a constant beside `ρ`. **This is `Λ`.** So `Λ` is the kept bill of the even sky, for each event.
* `line_count`: if a tick counts lines, `C` goes as `1/a²`. This is the term `E` of `OneLaw`, and it does not push.
* `pushes_iff`: with no load and `N = a^(−n)` the sky speeds up exactly if `n > 1`. So lines are just at the edge.

**3. It is the same push as that of a field at rest** (`same_push`). In names that stand still, a node of such a sky falls freely in the used capacity `h² r²` of `Horizon.free_is_load`. These names hold as far as `1/h`, and then a site would be full. In the names of the even sky each site has the same part. **So a full site at `1/h` is a fault of the names and no limit of the push.**

**4. What does limit it** (`lasts`). To stretch, each site uses more and more. With light at the free share `f` a cell has the length `f^(−1/4)`. So the stretch is below `5.2` in all time, if a site keeps one service of its `688` in a refresh (`Fill.stretch_has_top`). `far_enough`: the measured distances go back to a stretch of `3.33`, which is within this. But then a site has `6` services left at most today, and light older than a stretch of `5.2` is not explained. **This top is there only if each refresh keeps a free service.** No operation of the machine uses up this capacity (`LoadedSite`), so it is a reading.

**5. The clock and the length as two things** (`even_bill`). `LoadedSite` has them apart, with one bill.
* `clock_free`: if both are free, nothing is kept from the start, `3H² = ρ`, and there is no push.
* `no_one_rule`: no one rule `N b^n = 1` for a site alike in all directions gives both the measured bend of light and a steady push.

| Held | Near a load | Even sky |
| --- | --- | --- |
| Nothing. Clock and length are both free | The bend is right, as an outcome | `3H² = ρ`. No push |
| `N b = 1` at each site | The bend is right | `3H² = ρ + C/b²`. No push |
| `N b³ = 1` at each site, alike in all directions | **The bend is wrong**, `4/3` for `2` | `3H² = ρ + C`. A steady push |
| The number of events, with places that may shift (`E8Action.CountedEvents`) | The exact round solution. Hops along and across differ | `3H² = ρ + C`. A steady push, and its amount is a part of the start |

**6. A bill of each site** (`power`, `steady_iff`). On a fixed set of sites a bill that goes as a power of a mass pushes steadily exactly for the fourth power.

**What it says and what not.** The law with volume is the usual one, `3H² = ρ + Λ` on flat slices, and that law fits the measured distances (OVERVIEW, "Against the data"). The amount `C` is a part of the start, as the amount of matter is. **Which count is right is not derived here.**
-/

noncomputable section
namespace PMCosmology.EvenSky
open E8Transitions

/-! ## 1. The bill -/

/-- The bill of an even sky for each tick: that of the load `ρ`, less that of the stretch. `v` is the change of `a` in a tick. -/
def bill (N ρ : ℝ → ℝ) (a v : ℝ) : ℝ := N a * a ^ 3 * ρ a - 3 * a * v ^ 2 / N a

/-- **The sky moves by this bill** (the rule of least cost, for the size of a cell). `N'` and `W'` are how the worth of a tick and the bill of the load change with the size. -/
def Moves (N : ℝ → ℝ) (a v acc N' W' : ℝ) : Prop :=
  2 * (3 * a / N a) * acc + (3 / N a - 3 * a * N' / N a ^ 2) * v ^ 2 = W'

/-- **The bill is one number for all time.** -/
theorem bill_kept {N ρ : ℝ → ℝ} {a v acc : ℝ → ℝ} {N' W' : ℝ → ℝ} (pos : ∀ t, 0 < N (a t))
    (da : ∀ t, HasDerivAt a (v t) t) (dv : ∀ t, HasDerivAt v (acc t) t) (dN : ∀ t, HasDerivAt N (N' t) (a t))
    (dW : ∀ t, HasDerivAt (fun x => N x * x ^ 3 * ρ x) (W' t) (a t)) (moves : ∀ t, Moves N (a t) (v t) (acc t) (N' t) (W' t)) :
    ∃ C, ∀ t, bill N ρ (a t) (v t) = -C := by
  have d : ∀ t, HasDerivAt (fun t => bill N ρ (a t) (v t)) 0 t := fun t => by
    have n0 := (pos t).ne'
    have x := (dW t).comp t (da t)
    have y := (((da t).const_mul 3).mul ((dv t).pow 2)).div ((dN t).comp t (da t)) n0
    refine (x.sub y).congr_deriv ?_
    have m := moves t
    unfold Moves at m
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
    rw [← m]; field_simp; ring
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) fun t => (d t).deriv
  exact ⟨-bill N ρ (a 0) (v 0), fun t => by rw [neg_neg]; exact c t 0⟩

/-! ## 2. The law -/

/-- The rate in own time: the change in a tick, for the size and for the time that a tick is worth. -/
def rate (N : ℝ → ℝ) (a v : ℝ) : ℝ := v / (N a * a)

/-- **The law of an even sky, for each count of a tick.** -/
theorem law {N ρ : ℝ → ℝ} {a v C : ℝ} (ha : 0 < a) (hN : 0 < N a) (kept : bill N ρ a v = -C) : 3 * rate N a v ^ 2 = ρ a + C / (N a * a ^ 3) := by
  unfold bill at kept; unfold rate
  have : C = 3 * a * v ^ 2 / N a - N a * a ^ 3 * ρ a := by linarith
  rw [this]; field_simp; ring

/-- **A tick that counts volume: what is left of the bill is `Λ`.** -/
theorem volume_count {ρ : ℝ → ℝ} {a v C : ℝ} (ha : 0 < a) (kept : bill (fun a => 1 / a ^ 3) ρ a v = -C) : 3 * rate (fun a => 1 / a ^ 3) a v ^ 2 = ρ a + C := by
  rw [law ha (by positivity) kept]; congr 1; field_simp

/-- **A tick that counts lines: it is the term of the steps that are left** (`OneLaw.one_law`, with `C = 3E`). -/
theorem line_count {ρ : ℝ → ℝ} {a v C : ℝ} (ha : 0 < a) (kept : bill (fun a => 1 / a) ρ a v = -C) : 3 * rate (fun a => 1 / a) a v ^ 2 = ρ a + C / a ^ 2 := by
  rw [law ha (by positivity) kept]; congr 1; field_simp

/-- The speed of the stretch in own time, squared, with no load. -/
def speed2 (C n a : ℝ) : ℝ := C / 3 * a ^ (n - 1)

theorem speed2_is {C n a v : ℝ} (ha : 0 < a) (kept : bill (fun a => a ^ (-n)) (fun _ => 0) a v = -C) : (a * rate (fun a => a ^ (-n)) a v) ^ 2 = speed2 C n a := by
  have l := law (N := fun a => a ^ (-n)) (ρ := fun _ => 0) ha (Real.rpow_pos_of_pos ha _) kept
  have e : a ^ (n - 1) = a ^ 2 / (a ^ (-n) * a ^ 3) := by
    rw [Real.rpow_sub ha, Real.rpow_neg ha.le, Real.rpow_one]
    have := (Real.rpow_pos_of_pos ha n).ne'
    field_simp
  rw [mul_pow, speed2, e]
  linear_combination (a ^ 2 / 3) * l

/-- **It speeds up exactly if a tick counts more than lines.** -/
theorem pushes_iff {C : ℝ} (hC : 0 < C) (n : ℝ) : (∀ a b : ℝ, 0 < a → a < b → speed2 C n a < speed2 C n b) ↔ 1 < n := by
  unfold speed2
  constructor
  · intro h
    have := h 1 2 one_pos one_lt_two
    rw [Real.one_rpow, mul_one, lt_mul_iff_one_lt_right (by positivity)] at this
    by_contra c
    exact absurd this (not_lt.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
  · intro h a b ha hab
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab (by linarith)) (by positivity)

/-! ## 3. The same push -/

/-- **A node of the even sky, in names that stand still.** With no load and the rate `h` the size is `e^{hτ}`. The node at `x` is at `r = x e^{hτ}`. It falls freely in the used capacity `h² r²`: its speed squared and the free share add up to one, as for a thing that starts from rest. -/
theorem same_push (h x τ : ℝ) : HasDerivAt (fun τ => x * Real.exp (h * τ)) (h * (x * Real.exp (h * τ))) τ ∧
    (h * (x * Real.exp (h * τ))) ^ 2 + (1 - h ^ 2 * (x * Real.exp (h * τ)) ^ 2) = 1 := by
  refine ⟨?_, by ring⟩
  have l : HasDerivAt (fun τ : ℝ => h * τ) (h * 1) τ := (hasDerivAt_id τ).const_mul h
  exact (l.exp.const_mul x).congr_deriv (by ring)

/-! ## 4. How long -/

/-- **A stretch by the factor `s` leaves the free share smaller by `s⁴`**, if a tick counts volume and light goes at the free share. -/
theorem lasts {b b' f f' s : ℝ} (hb : 0 < b) (h : b ^ 4 * f = 1) (h' : b' ^ 4 * f' = 1) (more : b' = s * b) (hs : 0 < s) : f' = f / s ^ 4 := by
  have f0 : f = 1 / b ^ 4 := by field_simp; linarith
  have b0 : 0 < b' := by rw [more]; positivity
  have f1 : f' = 1 / b' ^ 4 := by field_simp; linarith
  rw [f0, f1, more]; field_simp

/-- **The measured distances are within reach.** After a stretch of `3.33` a free share of one is `5` to `6` parts of `688`. After `5.2` it would be less than one part. -/
theorem far_enough : 5 / 688 < 1 / (333 / 100 : ℝ) ^ 4 ∧ 1 / (333 / 100 : ℝ) ^ 4 < 6 / 688 ∧ 1 / (26 / 5 : ℝ) ^ 4 < 1 / 688 := by norm_num

/-! ## 5. The clock and the length as two things -/

open E8Action.LinearGravity in
/-- **The bill of an even stretch is that of `EvenSky`**, for each clock: `v` is the change of the length in a tick, so `v/(N b)` in own time. The factor is that of `LoadedSite.both_bill`, with `8` for the pull. -/
theorem even_bill {N : ℝ → ℝ} {b : ℝ} (hN : 0 < N b) (hb : 0 < b) (v : ℝ) :
    N b * b ^ 3 * cost 1 (-2) 2 (-1) (signs (-1)) ![1, 0, 0, 0] (LoadedSite.ripple 0 (v / (N b * b))) = -8 * bill N (fun _ => 0) b v := by
  rw [LoadedSite.both_bill, bill]
  simp
  field_simp
  ring

/-- **If the clock is free nothing is kept from the start.** The bill does not change with the clock exactly if `3H² = ρ`. -/
theorem clock_free {b v ρ n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    HasDerivAt (fun n => n * b ^ 3 * ρ + 3 * b * v ^ 2 / n) (b ^ 3 * (ρ - 3 * (v / (n * b)) ^ 2)) n ∧ (b ^ 3 * (ρ - 3 * (v / (n * b)) ^ 2) = 0 ↔ 3 * (v / (n * b)) ^ 2 = ρ) := by
  constructor
  · have a := ((hasDerivAt_id n).mul_const (b ^ 3)).mul_const ρ
    have c := (hasDerivAt_inv hn.ne').const_mul (3 * b * v ^ 2)
    refine ((a.add c).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => by simp [div_eq_mul_inv])
    field_simp
    ring
  · rw [mul_eq_zero, or_iff_right (by positivity)]
    constructor <;> intro h <;> linarith

/-- **No one rule does both**: the bend of light, and a sky with no load that speeds up. -/
theorem no_one_rule {n β C : ℝ} (hn : 0 < n) (hβ : β ≠ 0) (hC : 0 < C) : ¬((β - -(n * β)) / (n * β) = 2 ∧ ∀ a b : ℝ, 0 < a → a < b → speed2 C n a < speed2 C n b) := by
  rintro ⟨h, p⟩
  rw [LoadedSite.bend_by_tie hn hβ] at h
  exact absurd ((pushes_iff hC n).1 p) (by simp [h])

/-! ## 6. A bill that goes as a power of a mass -/

/-- A term of the bill in a tick that goes as the power `a` of the mass in prices of a hop. -/
def power (q m a f : ℝ) : ℝ := f ^ (2 : ℝ) * (q * (m / f) ^ a)

theorem power_is (q : ℝ) {m f : ℝ} (hm : 0 < m) (hf : 0 < f) (a : ℝ) : power q m a f = q * m ^ a * f ^ (2 - a) := by
  rw [power, Real.div_rpow hm.le hf.le, Real.rpow_sub hf]; ring

/-- **The response is `2 - a` times the bill.** -/
theorem power_response (q : ℝ) {m f : ℝ} (hm : 0 < m) (hf : 0 < f) (a : ℝ) : HasDerivAt (power q m a) ((2 - a) * power q m a f / f) f := by
  have d := (Real.hasDerivAt_rpow_const (x := f) (p := 2 - a) (Or.inl hf.ne')).const_mul (q * m ^ a)
  refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [power_is q hm hf, Real.rpow_sub hf (2 - a) 1, Real.rpow_one]; ring
  · filter_upwards [Ioi_mem_nhds hf] with x hx using power_is q hm hx a

/-- **For each own volume and own time**: an own tick is `1/f` ticks, and an own volume has `f³` places. -/
theorem power_density (q : ℝ) {m f : ℝ} (hm : 0 < m) (hf : 0 < f) (a : ℝ) : power q m a f / f * f ^ (3 : ℝ) = q * m ^ a * f ^ (4 - a) := by
  rw [power_is q hm hf, show (4 : ℝ) - a = (2 - a) - 1 + 3 by ring, Real.rpow_add hf, Real.rpow_sub hf (2 - a) 1, Real.rpow_one]; ring

/-- **It is steady exactly for the fourth power.** -/
theorem steady_iff {q m f : ℝ} (hq : q ≠ 0) (hm : 0 < m) (h0 : 0 < f) (h1 : f < 1) (a : ℝ) : power q m a f / f * f ^ (3 : ℝ) = power q m a 1 / 1 * 1 ^ (3 : ℝ) ↔ a = 4 := by
  have n : q * m ^ a ≠ 0 := mul_ne_zero hq (Real.rpow_pos_of_pos hm a).ne'
  rw [power_density q hm h0, power_density q hm one_pos, mul_right_inj' n, Real.one_rpow]
  constructor
  · intro h
    have : f ^ (4 - a) = f ^ (0 : ℝ) := by rw [h, Real.rpow_zero]
    linarith [(Real.rpow_right_inj h0 h1.ne).1 this]
  · rintro rfl; simp

end PMCosmology.EvenSky
