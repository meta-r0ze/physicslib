import E8Transitions.Fill
import E8Transitions.Horizon

/-!
# What pushes an even sky? The count of a tick

`Horizon.no_even_push`: nothing pushes, if the field law holds at each site. That theorem is for a field **at rest**. It says nothing on a change that is the same at all places and goes on in time (`Horizon.even_load_free`, `MovingPull.even_wave_free`). This module has the law of such a change.

**The sky.** All places are alike. The size of a cell is `a`, and one tick is worth the time `N`. How `N` goes with `a` is the **count of a tick**.

| Count | Rule | Where it is from |
| --- | --- | --- |
| Volume | `N = 1/a³` | `E8Action.CountedEvents`: a cell keeps its number of events |
| Lines | `N = 1/a` | `LoadedHop`: rest needs one free site and a hop needs two |

**1. The bill is kept** (`bill_kept`). The bill of an even sky for each tick is that of its load less that of the stretch, `3 a a'²/N`. This is the cost of `Growth.einstein_growing`, and the only one that names do not change (`CountedEvents.counted_cost_unique`). If the sky moves by this bill, it is one number for all time. Call it `−C`.

**2. So the law is** (`law`) `3H² = ρ + C/(N a³)`, in own time. **What is left of the bill is a push or not, by the count alone:**
* `volume_count`: if a tick counts volume, `C` is a constant beside `ρ`. **This is `Λ`.** So `Λ` is the kept bill of the even sky, for each event.
* `line_count`: if a tick counts lines, `C` goes as `1/a²`. This is the term `E` of `OneLaw`, and it does not push.
* `pushes_iff`: with no load and `N = a^(−n)` the sky speeds up exactly if `n > 1`. So lines are just at the edge.

**3. It is the same push as that of a field at rest** (`same_push`). In names that stand still, a node of such a sky falls freely in the used capacity `h² r²` of `Horizon.free_is_load`. These names hold as far as `1/h`, and then a site would be full. In the names of the even sky each site has the same part. **So a full site at `1/h` is a fault of the names and no limit of the push.**

**4. What does limit it** (`lasts`). To stretch, each site uses more and more. With light at the free share `f` a cell has the length `f^(−1/4)`. So the stretch is below `5.2` in all time, if a site keeps one service of its `688` in a refresh (`Fill.stretch_has_top`). `far_enough`: the measured distances go back to a stretch of `3.33`, which is within this. But then a site has `6` services left at most today, and light older than a stretch of `5.2` is not explained. **This top is there only if each refresh keeps a free service.** `FreeShare`: the share is a chance, as weak gravity already asks, and then a refresh can be full and the top is gone.

**What it says and what not.** The law with volume is the usual one, `3H² = ρ + Λ` on flat slices, and that law fits the measured distances (OVERVIEW, "Against the data"). The amount `C` is a part of the start, as the amount of matter is. **Which count is right is not derived here.** Our readings differ on it, and the sky tells them apart.
-/

noncomputable section
namespace E8Transitions.EvenSky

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

end E8Transitions.EvenSky
