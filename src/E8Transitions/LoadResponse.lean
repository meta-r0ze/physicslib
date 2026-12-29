import E8Transitions.FreeShare
import E8Transitions.MovingPull
import E8Action.Machine.NativeCarrierState

/-!
# What pulls, what pushes, and what a change of the share costs

`f` is the free share of a site, `w = 1/f` the wait and `φ = log w` the depth. A term of the bill that needs `S` free sites has the factor `f^S` (`LoadedHop`).

**1. A change of depth is no wave of its own.** `MovingPull.no_scalar_wave` has this for a depth that varies in space.
* `scalar_cost`: the bill `cost 1 (-2) 2 (-1)` of `E8Action.LinearGravity` for a depth `d` is `8 d² (3 p₀² + p₁² + p₂² + p₃²)`. Both parts have one sign, so there is no speed at which it travels.
* `uniform_response`: a change that is alike everywhere is not seen by the part of the law that reads the load, and it is seen by the parts along space. With no load it does not speed up at first order. (`MovingPull.even_wave_free` is about the first part only.)
* `in_own_units`: in the clock and ruler of a loaded site this bill is `8 (3 w² v² + (∇φ)²)`, with `v` the change of the wait in a tick. **So the bill of lines of `FreeShare.lines` follows with no word on ripples that run with light**, if the bill counts the same for each own volume and own time at each load. This is the premise that is left.

**2. What a load does to the depth is not its bill, but how its bill goes with the depth.**
* `response`: for a record with the rest rate `f m` and the motion `f² c k`, it is the bill plus (motion)²/bill. At rest this is the bill, `response_rest`. For light it is twice the bill, `response_light`.
* `free_sites_pull`: a sum of terms that each wait for free sites has a response of zero at least. **So nothing that waits for free sites pushes. A push needs a bill that goes up when a site gets busier.**

**3. One rule for each term** (`power`). With fixed prices of a hop the only number of a loaded place is `x = m/f`, and each bill is `f² e(m/f)`. Take a term `e = x^a`:
* `power_response`: its response is `2 − a` times its bill. `power_density`: its bill for each own volume and own time goes as `w^(a − 4)`.

| Term | Response over bill | For each own volume | Such as |
| --- | --- | --- | --- |
| `a = 0` | `2` | `w⁻⁴` | Light, all that hops |
| `a = 1` | `1` | `w⁻³` | A record at rest |
| `a = 2` | `0` | `w⁻²` | It coasts |
| `a = 3` | `−1` | `w⁻¹` | A push that fades |
| `a = 4` | `−2` | Stays | **A steady push** (`steady_iff`) |

* **So on fixed places the only steady push goes as the fourth power of a mass.** The full lower waves of matter have such a term. By number (`tools/vacuum_bill.py`) it is `m⁴ log(1/m)/(4 π² v³)` for each place, with `v = 4√2`, and it pushes. The same waves have the terms `a = 0, 1, 2, 3` too, and these are far larger. And the fourth power of the mass of the electron alone is more than `10³²` times what is seen. Whether a full vacuum has a bill at all is not decided here: its reference is a zero mode (`E8Action.Execution.VacuumCell`), and `Growth.vacuum_price_drops` has a rule that does not see it. **This is a place to look, and no answer.**

**4. The strength of gravity** (`stiffness`). If the bill of a difference of depth came from terms with fixed prices of a hop, it would be `f² e(m/f)`. The pull between atoms stays (`FreeShare.pull_stays`) exactly if `e` goes as the square of a mass. `E8Constants.Depth.gravity` has the pull between two electrons as a function of `α` and counts only, with no length of a hop in it. This agrees with a pull that stays.

**5. What holds the share?** `even_kept`: in the native machine, if each site has as many full slots as each other, at the start and after any number of ticks, the number is the same. **So the native machine has no even change of the share at all**, and gives no price for one. An even share that falls is held by something else, and no register is named for it.

**Premises.** Those of `LoadedHop`, with links that follow the hop. In 1 small ripples, as in `LinearGravity`. That the response of 2 is what the depth reads needs a bill in which load and depth are together. This is not shown.

`scalar_cost`, `uniform_response`, `in_own_units` and the response of rest and light were found by a review of this library (Codex).
-/

noncomputable section
namespace E8Transitions.LoadResponse
open Finset E8Action.LinearGravity

/-! ## 1. The bill of a depth -/

/-- A depth `d`: clocks slow and space stretches by the same part. -/
def depthRipple (d : ℝ) : Ripple := fun i j => if i = j then -2 * d else 0

/-- **The bill has one sign**, with three times as much for a change in time. -/
theorem scalar_cost (p : Vector) (d : ℝ) : cost 1 (-2) 2 (-1) (signs (-1)) p (depthRipple d) = 8 * d ^ 2 * (3 * p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
  simp [cost, pSq, hSq, trace, pMul, pHp, signs, depthRipple, Fin.sum_univ_four]; ring

/-- **A change that is alike everywhere.** `u` is the second difference of the depth in time. -/
theorem uniform_response (u : ℝ) : let Φ : Axis → Axis → ℝ := fun μ ν => if μ = 0 ∧ ν = 0 then u else 0
    einstein (signs (-1)) (MovingPull.slow Φ Φ) 0 0 = 0 ∧ ∀ j : Axis, j ≠ 0 → einstein (signs (-1)) (MovingPull.slow Φ Φ) j j = 2 * u := by
  intro Φ
  constructor
  · simp [einstein, ricci, signs, MovingPull.slow, Φ, Fin.sum_univ_four]; ring
  · intro j hj
    fin_cases j <;> simp_all [einstein, ricci, signs, MovingPull.slow, Φ, Fin.sum_univ_four] <;> ring

/-- **In the clock and the ruler of a loaded site.** `v/w` is the change of the depth in a tick and `g` its difference for a hop. A tick is `1/w` long and a hop `w`, so one site for one tick is `w³/w`. -/
theorem in_own_units {w : ℝ} (hw : 0 < w) (v g₁ g₂ g₃ : ℝ) :
    w ^ 3 / w * cost 1 (-2) 2 (-1) (signs (-1)) ![v / w * w, g₁ / w, g₂ / w, g₃ / w] (depthRipple 1) = 8 * (3 * FreeShare.cost w v 0 + (g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2)) := by
  rw [scalar_cost]
  simp only [FreeShare.cost, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-! ## 2. The response of a load -/

/-- The bill of a record in a tick, at the depth `φ`: motion with the factor of a hop and rest with that of one site. -/
def bill (r k φ : ℝ) : ℝ := √((Real.exp (-φ) ^ 2 * k) ^ 2 + (Real.exp (-φ) * r) ^ 2)

/-- **How the bill goes with the depth.** -/
theorem response {r k φ : ℝ} (h : 0 < bill r k φ) : HasDerivAt (bill r k) (-(bill r k φ + (Real.exp (-φ) ^ 2 * k) ^ 2 / bill r k φ)) φ := by
  have e : HasDerivAt (fun φ : ℝ => Real.exp (-φ)) (-Real.exp (-φ)) φ := by simpa using (hasDerivAt_neg φ).exp
  have a := (((e.pow 2).mul_const k).pow 2).add ((e.mul_const r).pow 2)
  have sq : 0 < (Real.exp (-φ) ^ 2 * k) ^ 2 + (Real.exp (-φ) * r) ^ 2 := Real.sqrt_pos.1 h
  refine (a.sqrt sq.ne').congr_deriv ?_
  have s : bill r k φ ^ 2 = (Real.exp (-φ) ^ 2 * k) ^ 2 + (Real.exp (-φ) * r) ^ 2 := Real.sq_sqrt sq.le
  have b0 := h.ne'
  change _ / (2 * bill r k φ) = _
  rw [div_eq_iff (by positivity)]
  have : -(bill r k φ + (Real.exp (-φ) ^ 2 * k) ^ 2 / bill r k φ) * (2 * bill r k φ) = -2 * (bill r k φ ^ 2 + (Real.exp (-φ) ^ 2 * k) ^ 2) := by field_simp
  rw [this, s]; push_cast; simp only [Pi.pow_apply]; ring

theorem response_rest (r φ : ℝ) : bill r 0 φ + (Real.exp (-φ) ^ 2 * 0) ^ 2 / bill r 0 φ = bill r 0 φ := by simp

theorem response_light {k φ : ℝ} (hk : 0 < k) : bill 0 k φ + (Real.exp (-φ) ^ 2 * k) ^ 2 / bill 0 k φ = 2 * bill 0 k φ := by
  have b : bill 0 k φ = Real.exp (-φ) ^ 2 * k := by
    unfold bill; rw [mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
  have : 0 < Real.exp (-φ) ^ 2 * k := by positivity
  rw [b]; field_simp; ring

/-- **Terms that wait for free sites never push.** The term `i` needs `S i` sites and has the bill `P i` in an empty place. -/
theorem free_sites_pull {ι : Type*} (T : Finset ι) (S : ι → ℕ) (P : ι → ℝ) (pos : ∀ i ∈ T, 0 ≤ P i) (φ : ℝ) :
    ∃ q, 0 ≤ q ∧ HasDerivAt (fun φ => ∑ i ∈ T, Real.exp (-φ) ^ S i * P i) (-q) φ := by
  refine ⟨∑ i ∈ T, S i * (Real.exp (-φ) ^ S i * P i), sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pos i hi)), ?_⟩
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  simp only [← Real.exp_nat_mul]
  have := (((hasDerivAt_neg φ).const_mul (S i : ℝ)).exp).mul_const (P i)
  exact this.congr_deriv (by ring)

/-! ## 3. One rule for each term -/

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

/-! ## 4. The strength of gravity -/

/-- **A bill of the depth with fixed prices of a hop** does not go by the share (the case `s = 0` of `FreeShare.pull_stays`) exactly if it goes as the square of a mass. -/
theorem stiffness {q m f : ℝ} (hq : q ≠ 0) (hm : 0 < m) (h0 : 0 < f) (h1 : f < 1) (a : ℝ) : power q m a f = power q m a 1 ↔ a = 2 := by
  have n : q * m ^ a ≠ 0 := mul_ne_zero hq (Real.rpow_pos_of_pos hm a).ne'
  rw [power_is q hm h0, power_is q hm one_pos, mul_right_inj' n, Real.one_rpow]
  constructor
  · intro h
    have : f ^ (2 - a) = f ^ (0 : ℝ) := by rw [h, Real.rpow_zero]
    linarith [(Real.rpow_right_inj h0 h1.ne).1 this]
  · rintro rfl; simp

/-! ## 5. What holds the share -/

open E8Action.NativeCarrierState in
/-- **The native machine has no even change.** `n` and `n'` are the full slots at each site, before and after `t` ticks. -/
theorem even_kept {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (o : X) (e : Equiv.Perm X) (s : Config X Bool) (t n n' : ℕ)
    (before : ∀ x, ∑ c, (if s (x, c) then 1 else 0) = n) (after : ∀ x, ∑ c, (if ((tick o e)^[t] s) (x, c) then 1 else 0) = n') : n' = n := by
  have kept : occupation ((tick o e)^[t] s) = occupation s := by
    induction t with
    | zero => rfl
    | succ t _ => 
      have k : ∀ t, occupation ((tick o e)^[t] s) = occupation s := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', occupation_preserved, ih]
      exact k _
  unfold occupation at kept
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at kept
  simp only [before, after, sum_const, card_univ, smul_eq_mul] at kept
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos kept

end E8Transitions.LoadResponse
