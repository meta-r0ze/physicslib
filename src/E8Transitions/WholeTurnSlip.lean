import E8Transitions.FullTurn
import E8Action.Circulation
import E8Action.Link.PulseBalance
import PersistenceMechanics.Requirements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The whole-turn slip

A tick is a step. So it keeps the phase of a whole only up to `2π`. **A whole-turn slip** is an event in which the phases of what comes out are more than those of what went in by one whole turn. If it is allowed, the clock pays for new records.

**A. Is it allowed?** By the three requirements, yes.
* `tick_blind`: two accounts of the phase that differ by whole turns give the same tick, and so the same history. **Nothing in a world of ticks tells them apart.**
* `requirements_allow`: a world with two states, one with the bill `0` and one with `2π`, that go into each other, has Finiteness, Conservation and Causality. `slip_unseen`: its update keeps the phase factor of the tick and does not keep the bill.
* So "the bill is kept with no whole turn" is one more law. `PersistenceMechanics.OperationalBilling.priced_phase` says what a running record pays. It does not say that the bill of the whole is kept.

**B. Would it be used?** Yes, and much.
* `mirror`: a carrier hops at each tick. So the step at the momentum `k + (π, π, π)` is minus the step at `k`, for the walk and for each unitary with the symmetry of E8 (`mirror_six`). `mirror_phase`: a wave with the phase `ω` has a partner with `π − ω`.
* **So each event has a mirror that is a slip.** Take the two waves of matter in "light in, pair out" to their partners. This gives "nothing in, pair and light out", with one whole turn, and the same amplitude (by number, `tools/whole_turn_slip.py`).
* `one_light_never`: a pair of waves of the walk and **one** wave of light never make a whole turn, for each price below `1/3`. This is the mirror of `PairRecords.one_not_enough`.
* `two_lights_slip`: a pair and **two** waves of light do. So matter waves use the slip in second order.
* The flows of `E8Action.Circulation` use it with one wave of light. By number about `0.6 q` for each place and tick, that is `3` in `100`.

**So the slip is not rare.** With one tick for each hop the waves fill the whole turn, and a few of them are enough. A vacuum in which the slip is allowed does not last. The vacuum lasts. **So for this step the slip has to be closed.** One tick as one pulse of one total does it, and a step that must hop can not (`E8Action.OnePulse`). It needs a law that keeps the bill (`E8Action.PulseBalance.full_turn_zero`: then the slip has the amplitude zero), or by excitations that each take a small part of a turn. Then the clock pays for nothing, or almost nothing.

**C. Can light become a pair, with nothing driven by hand?** Yes, by number. With the rule of links of `WholeRate` and the step of six ways in one unitary, two waves of light go over to a pair in second order. The amplitude is not zero for a pair in motion. For a slow pair and two lights head on it goes down with the momentum. What the pair gains, the light loses, in the phases of the free step and in this order.
* The same holds for the pulse that E8 has by itself (`PortCoin.pulse`), near `t = π/4`: matter with the mass `|4t − π|/2`, a round cone at long waves, and an amplitude that is not zero.
* The states are those of the step itself with `q` small: its own waves, the lower ones taken, and its light with small phases. For a strong field this says nothing: `E8Action.PulseBalance.no_balance` has states whose bill grows by any amount in one tick. **So the step as it is keeps no bill**, and the slip is one sign of this.

**D. Does each last?** In motion, yes (`PairRecords.both_last`).

**E. Do they part?** `they_part`: the two go opposite ways, with speeds that are not zero, for each momentum along the diagonal that is not at an end. With opposite charges and little speed they can come back. Room without end is needed so that they do not meet again (`PairBirth.undone_tail`).
-/

noncomputable section
namespace E8Transitions.WholeTurnSlip
open Matrix E8Action E8Action.ForwardStep E8Action.LightPrice E8Action.TickLight E8Action.ConcreteFermion

/-! ## A. Is it allowed? -/

/-- **The tick does not see a whole turn.** `b` and `b'` are two accounts of the phase of each state that differ by whole turns. -/
theorem tick_blind {ι : Type*} [Fintype ι] [DecidableEq ι] (b b' : ι → ℝ) (n : ι → ℤ) (h : ∀ i, b' i = b i + 2 * Real.pi * n i) :
    (Matrix.diagonal fun i => Complex.exp (-(Complex.I * b i))) = Matrix.diagonal fun i => Complex.exp (-(Complex.I * b' i)) := by
  congr 1; funext i
  rw [h, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n i, by push_cast; ring⟩

/-- Two states: nothing there, and excitations with the phase of one whole turn together. -/
def bill : Bool → ℝ := fun s => if s then 2 * Real.pi else 0

/-- **The three requirements allow the slip.** -/
def requirements_allow : PersistenceMechanics.Requirements.PMRequirements Bool where
  step := Bool.not
  cost := bill
  finiteness := fun _ => Set.toFinite _
  conservation := fun a b h => by cases a <;> cases b <;> simp_all
  causality := fun b => ⟨!b, Bool.not_not b⟩

/-- **The bill changes, and the phase factor of the tick does not.** -/
theorem slip_unseen : (∀ s, Complex.exp (-(Complex.I * bill (requirements_allow.step s))) = Complex.exp (-(Complex.I * bill s))) ∧ bill (requirements_allow.step false) - bill false = 2 * Real.pi := by
  have e : Complex.exp (-(Complex.I * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
    rw [show -(Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = -(2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  constructor
  · intro s; cases s <;> simp only [requirements_allow, bill, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, e] <;> simp
  · simp [requirements_allow, bill]

/-! ## B. The mirror -/

/-- Half a turn of the momentum on each axis. -/
def half : Fin 3 → ℝ := LightPrice.diagonal Real.pi

theorem mean_mirror (k : Fin 3 → ℝ) : mean (k + half) = -mean k := by
  simp only [mean, half, LightPrice.diagonal, Pi.add_apply, Real.cos_add_pi]; ring

/-- **The step at the partner is minus the step.** -/
theorem mirror (μ : ℝ) (k : Fin 3 → ℝ) : pair μ (k + half) = -pair μ k := by
  have t : turn (k + half) = -turn k := by
    have a : (fun j => Real.sin ((k + half) j) / √3) = -fun j => Real.sin (k j) / √3 := by
      funext j; simp only [half, LightPrice.diagonal, Pi.add_apply, Pi.neg_apply, Real.sin_add_pi]; ring
    have b : tilt (k + half) = -tilt k := by simp only [tilt, half, LightPrice.diagonal, Pi.add_apply, Real.cos_add_pi]; ring
    have c : tilt' (k + half) = -tilt' k := by simp only [tilt', half, LightPrice.diagonal, Pi.add_apply, Real.cos_add_pi]; ring
    rw [turn, turn, a, b, c, five_eq, five_eq]
    simp only [Pi.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]; abel
  have w : walk (k + half) = -walk k := by
    rw [walk, walk, mean_mirror, t, Complex.ofReal_neg, neg_smul, smul_neg]; abel
  have b : both (k + half) = -both k := by
    rw [both, both, w, conjTranspose_neg, fromBlocks_neg, neg_zero]
  rw [ForwardStep.pair, ForwardStep.pair, b, Matrix.neg_mul]

/-- **The same for each unitary on the six ways.** The hop has minus the phase for each way. -/
theorem mirror_six (k : Fin 3 → ℝ) (a : JointStep.Way) : JointStep.ph (k + half) a = -JointStep.ph k a := by
  obtain ⟨j, s⟩ := a
  have p : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have m : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by rw [Complex.exp_neg, p]; norm_num
  cases s
  · simp only [JointStep.ph, half, LightPrice.diagonal, Pi.add_apply, Bool.false_eq_true, ite_false]
    rw [show Complex.I * ((-(k j + Real.pi) : ℝ) : ℂ) = Complex.I * ((-k j : ℝ) : ℂ) + -(Complex.I * (Real.pi : ℂ)) by push_cast; ring, Complex.exp_add, m, mul_neg_one]
  · simp only [JointStep.ph, half, LightPrice.diagonal, Pi.add_apply, ite_true]
    rw [show Complex.I * ((k j + Real.pi : ℝ) : ℂ) = Complex.I * ((k j : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) by push_cast; ring, Complex.exp_add, p, mul_neg_one]

/-- **A wave with the phase `ω` has a partner with `π − ω`.** -/
theorem mirror_phase (μ : ℝ) (k : Fin 3 → ℝ) : phase μ (k + half) = Real.pi - phase μ k := by
  rw [phase, phase, mean_mirror, mul_neg, Real.arccos_neg]

/-- One wave of light has less phase than any pair with its momentum, for a price below `1/3` and matter with mass. -/
theorem light_is_less {g μ : ℝ} (g1 : g < 1 / 3) (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 2) (k K : Fin 3 → ℝ) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = g * size K) : ω < phase μ k + phase μ (k - K) := by
  have m := mean_le K
  by_cases z : size K = 0
  · have s : Real.sin (ω / 2) = 0 := by rw [z, mul_zero] at light; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have : ω = 0 := by
      by_contra ne
      have p : 0 < ω := lt_of_le_of_ne w0 (Ne.symm ne)
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne' s
    rw [this]; exact (FullTurn.two_too_few h0 h1 k (k - K)).2.1
  · have pos : 0 < size K := lt_of_le_of_ne (by unfold size; positivity) (Ne.symm z)
    have full := (same_cone K (Real.arccos (mean K))).2 (Real.cos_arccos m.2 m.1)
    refine lt_of_lt_of_le ?_ (PairBirth.one_light μ k K (Real.arccos_nonneg _) (Real.arccos_le_pi _) full)
    have c (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this; nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    refine (Real.strictAntiOn_cos.lt_iff_gt ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨w0, w1⟩).1 ?_
    rw [c, c]; nlinarith

/-- **A pair of matter waves and one wave of light never make a whole turn.** -/
theorem one_light_never {g μ : ℝ} (g1 : g < 1 / 3) (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 2) (k K : Fin 3 → ℝ) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = g * size K) :
    phase μ k + phase μ (k - K) + ω < 2 * Real.pi := by
  have h := light_is_less g1 h0 h1 (k + half) K w0 w1 light
  rw [show k + half - K = k - K + half by abel, mirror_phase, mirror_phase] at h
  linarith

/-- **A pair and two waves of light do**, with no momentum of the light, and each of the pair at the partner of rest. -/
theorem two_lights_slip {g μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 3) (low : Real.cos μ ^ 2 / 3 ≤ g) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi ∧ 4 * Real.sin (μ / 2) ^ 2 = g * size (LightPrice.diagonal t) ∧ 4 * Real.sin (μ / 2) ^ 2 = g * size (LightPrice.diagonal (-t)) ∧ LightPrice.diagonal t + LightPrice.diagonal (-t) = 0 ∧
      phase μ half + phase μ half + μ + μ = 2 * Real.pi := by
  obtain ⟨t, t0, t1, a, b, c, _⟩ := PairRecords.two_enough h0 h1 low
  refine ⟨t, t0, t1, a, b, c, ?_⟩
  have := mirror_phase μ 0
  rw [zero_add, pair_rest h0.le (by linarith [Real.pi_pos])] at this
  rw [this]; ring

/-! ## E. They part -/

/-- **The two of a pair go opposite ways.** `t` is the momentum on each axis, and the change of the phase with it is the speed. -/
theorem they_part {μ t : ℝ} (h0 : 0 < μ) (h1 : μ < Real.pi / 2) (t0 : 0 < t) (t1 : t < Real.pi) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun s => phase μ (LightPrice.diagonal s)) v t ∧ HasDerivAt (fun s => phase μ (LightPrice.diagonal s)) (-v) (-t) := by
  have c0 : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have c1 : Real.cos μ < 1 := by rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
  have f : (fun s => phase μ (LightPrice.diagonal s)) = fun s => Real.arccos (Real.cos μ * Real.cos s) := by funext s; rw [phase, LightPrice.mean_diagonal]
  have lo := Real.neg_one_le_cos t
  have hi := Real.cos_le_one t
  have n1 : Real.cos μ * Real.cos t ≠ -1 := by nlinarith
  have n2 : Real.cos μ * Real.cos t ≠ 1 := by nlinarith
  have r : 0 < Real.sqrt (1 - (Real.cos μ * Real.cos t) ^ 2) := Real.sqrt_pos.2 (by nlinarith [mul_nonneg c0.le (by linarith : 0 ≤ 1 + Real.cos t), mul_nonneg c0.le (by linarith : 0 ≤ 1 - Real.cos t)])
  have s0 := Real.sin_pos_of_pos_of_lt_pi t0 t1
  refine ⟨Real.cos μ * Real.sin t / Real.sqrt (1 - (Real.cos μ * Real.cos t) ^ 2), by positivity, ?_, ?_⟩
  · rw [f]
    have := (Real.hasDerivAt_arccos n1 n2).comp t ((Real.hasDerivAt_cos t).const_mul (Real.cos μ))
    exact this.congr_deriv (by ring)
  · rw [f]
    have m1 : Real.cos μ * Real.cos (-t) ≠ -1 := by rwa [Real.cos_neg]
    have m2 : Real.cos μ * Real.cos (-t) ≠ 1 := by rwa [Real.cos_neg]
    have := (Real.hasDerivAt_arccos m1 m2).comp (-t) ((Real.hasDerivAt_cos (-t)).const_mul (Real.cos μ))
    exact this.congr_deriv (by rw [Real.cos_neg, Real.sin_neg]; ring)

end E8Transitions.WholeTurnSlip
