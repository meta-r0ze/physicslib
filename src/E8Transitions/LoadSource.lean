import E8Transitions.LoadingAct
import E8Action.Execution.ModeRecord

/-!
# Where could a steady added load come from?

`LoadingAct`: an act that needs one free site and adds the same depth each time gives a steady push. This module goes through what could do such an act, and through the lead that the price of the links comes from matter. Both answers are no.

**1. Not the vacuum, if it is at rest.** `rest_adds_nothing`: the reference of the vacuum is a zero mode, and one tick leaves it as it is (`E8Action.Execution.ModeRecord.stationary_fixed`). So each reading of it, a load too, is the same after the tick.

**2. Not the loads that are there.** Let acts that take `r` loads add depth in proportion to `φ^r`: `r = 1` if a load makes load, `r = 2` if two loads meet.
* `fed_rate`: then the rate of the stretch in own time is `k φ^r`.
* `steady_source`: it is the same at all depths exactly if `r = 0`. **So the source of a steady push does not know how much load is there.** A meeting with its copy (`SplitRecord.record_price`, `Birth.copy_by_meeting`) takes two, so it is out.
* `breeds`: a load that makes load by a fixed part in each own tick passes each bound. This is a system with no Governor (`PersistenceMechanics.Pillars.runaway`).

**So neither of these two gives a steady push by adding load.** They are not all sources that one can write down. A constant next to the part that goes by the load, a boundary or a vacuum that is not at rest are not covered. `OneModel.each_push`: a push that is kept from the start needs no source at all, if a tick counts volume.

**3. The price of the links does not come from matter alone.** `matter_gives` in `LoadingAct` was the lead. `part_moved`: if all of `1/α` came from there, it would be `N (c₀ + s log (1/(m w)))` for `N` kinds, and the part of it that moves for each unit of `log w` is `s/(c₀ + s log (1/(m w)))`, for each `N`. By number this is `0.17` at the mass of one event (`tools/link_screening.py`), and `10⁻⁸` is measured. It would also take some `110` light kinds to reach `137`. **The lead is closed.**

**4. A way out that E8 does not have: more places at a load.** `more_places`: let rest **and** hop have the factor `f`, and let the way through a loaded place have `1/f` times as many places. Then light takes the time `1/f²` for it, just as for a hop with `f²` on the old number of places, so the bend is the same. And the mass in prices of a hop does not change, so the pull far away does not drift. **So with more places at a load the clash of `FreeShare.bend_or_mass` is gone.** `OneModel.same_long`: for long waves this is so for all clocks and rulers. **But E8 has no such places** (`OneModel.no_longer`): its further addresses at one place (`WaysToGrow.hidden`) put no place between two others. It also asks that a hop pays once, with `f`. That is so only if loads take neighbours together (`OneModel.block`), and then light is not bent as measured on the places that E8 has.

**Premises.** Those of `LoadingAct`. In 2 the acts go by the number of loads and by nothing else, and the depth goes with this number.
-/

noncomputable section
namespace E8Transitions.LoadSource

/-- **The vacuum at rest adds nothing**, for each reading `load` of its state. -/
theorem rest_adds_nothing {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (v : ι → ℂ) (hv : Matrix.mulVec H v = 0) (τ : ℝ) (load : (ι → ℂ) → ℝ) :
    load (Matrix.mulVec (E8Action.Execution.ModeRecord.modeUpdate H τ) v) - load v = 0 := by
  rw [E8Action.Execution.ModeRecord.stationary_fixed H v hv τ, sub_self]

/-- **The rate for a source that goes by the depth.** `g` says how much a free site gets at each depth. -/
theorem fed_rate {φ g : ℝ → ℝ} {t : ℝ} (adds : HasDerivAt φ (g (φ t) * Real.exp (-φ t)) t) : HasDerivAt (fun t => Real.exp (φ t)) (g (φ t)) t := by
  refine adds.exp.congr_deriv ?_
  rw [mul_left_comm, ← Real.exp_add]; simp

/-- **Steady exactly if it does not go by the load.** -/
theorem steady_source {k : ℝ} (hk : k ≠ 0) (r : ℕ) : (∀ φ : ℝ, 0 < φ → k * φ ^ r = k) ↔ r = 0 := by
  constructor
  · intro all
    by_contra ne
    have e : (2 : ℝ) ^ r = 1 := mul_left_cancel₀ hk ((all 2 two_pos).trans (mul_one k).symm)
    have : (1 : ℝ) < 2 ^ r := one_lt_pow₀ (by norm_num) ne
    linarith
  · rintro rfl φ _; simp

/-- **Load that makes load passes each bound.** -/
theorem breeds {x : ℕ → ℝ} {k : ℝ} (hk : 0 < k) (h0 : 0 < x 0) (h : ∀ t, x (t + 1) = (1 + k) * x t) (B : ℝ) : ∃ t, B < x t :=
  PersistenceMechanics.Pillars.runaway (by linarith) h0 h B

/-- **If all of `1/α` came from `N` kinds of matter**, the part of it that moves for each unit of `log w` does not depend on `N`. -/
theorem part_moved {N c₀ s m w w' : ℝ} (hN : N ≠ 0) (hm : 0 < m) (hw : 0 < w) (hw' : 0 < w') :
    (N * ShareLimits.farInverse 0 c₀ s m w' - N * ShareLimits.farInverse 0 c₀ s m w) / (N * ShareLimits.farInverse 0 c₀ s m w) = -(s / ShareLimits.farInverse 0 c₀ s m w) * Real.log (w' / w) := by
  rw [← mul_sub, ShareLimits.far_drifts hm hw hw', mul_div_mul_left _ _ hN]; ring

/-- **More places at a load.** `n` hops at the pace `c f²`, or `n/f` hops at the pace `c f`: light takes the same time. In the second case the mass in prices of a hop is the one of an empty place. -/
theorem more_places {n c m f : ℝ} (hf : f ≠ 0) : (n / f) / (c * f) = n / (c * f ^ 2) ∧ FreeShare.massInHops m f 1 = m := by
  constructor
  · rw [div_div]; ring_nf
  · rw [FreeShare.massInHops, Real.rpow_one, mul_div_cancel_right₀ _ hf]

end E8Transitions.LoadSource
