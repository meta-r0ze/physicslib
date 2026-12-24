import E8Transitions.Record
import E8Substrate.ClockScale
import PersistenceMechanics.Gibbs
import PersistenceMechanics.MinimumMargin

/-!
# Conditional survival share of a site write

`share` compares two histories of equal prior weight at unit hazard scale.
`share_iff_equal_prior` isolates the prior. `exposure_gap` separates the
trial clocks. `discrete_gap` separates one finite update from a continuous
intensity. Neither PM hazard composition nor a reversible insertion
supplies a stochastic transition kernel.

`toll_gives_rate` assumes the differential volume law at the point in
question. Only with this law throughout an interval and zero load does
`rate_small` bound the corresponding cosmological constant.
`empty_margin` reports zero required gain at zero disturbance.
-/

noncomputable section
namespace E8Transitions.NewSite
open Real PersistenceMechanics

/-- Conditional survivor share of the add history at excess cost `S`. -/
def share (S : ℝ) : ℝ := Gibbs.probability 1 ![0, S] 1

theorem share_eq (S : ℝ) : share S = 1 / (1 + exp S) := by
  have h : exp (-S) * exp S = 1 := by rw [← exp_add]; simp
  simp only [share, Gibbs.probability, Gibbs.partition, Gibbs.weight, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul, one_mul, neg_zero, exp_zero]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

/-- Both histories have positive weight in this ensemble. -/
theorem share_pos (S : ℝ) : 0 < share S := by rw [share_eq]; positivity

theorem share_le (S : ℝ) : share S ≤ exp (-S) := by
  rw [share_eq, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos S) (by linarith)

/-- A dearer site is rarer. -/
theorem share_anti : StrictAnti share := fun a b h => by
  rw [share_eq, share_eq]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [exp_lt_exp.2 h])

/-- **The share fixes the cost.** -/
theorem toll_of_share (S : ℝ) : S = log (1 / share S - 1) := by
  rw [share_eq, one_div_one_div, add_sub_cancel_left, log_exp]

/-- Even with the hazard and unit calibration granted, the logistic
share requires equal prior weights on the two alternatives. -/
theorem share_iff_equal_prior (S : ℝ) (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) :
    Selection.survivor p 1 ![0, S] 1 = share S ↔ p 0 = p 1 := by
  rw [share_eq]
  simp only [Selection.survivor, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul, one_mul, exp_zero, exp_neg]
  have h0 := hp 0
  have h1 := hp 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h := exp_pos S
  constructor
  · intro e
    field_simp at e
    apply mul_right_cancel₀ h.ne'
    linear_combination -e
  · intro e
    rw [e]
    field_simp
    ring

/-- **Unequal priors only shift the cost.** If adding is offered `p₁/p₀` times as often as staying, the share is that of the
cost `S - log (p₁/p₀)`. So the form of the share does not depend on the priors, as long as adding is offered at all. -/
theorem prior_shifts_cost (S : ℝ) (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) :
    Selection.survivor p 1 ![0, S] 1 = share (S - log (p 1 / p 0)) := by
  have h0 := hp 0
  have h1 := hp 1
  rw [share_eq, exp_sub, exp_log (div_pos h1 h0)]
  simp only [Selection.survivor, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul,
    neg_zero, exp_zero, exp_neg]
  have := exp_pos S
  field_simp

/-- Adding that is never offered never happens, at any cost. -/
theorem no_offer (S : ℝ) (p : Fin 2 → ℝ) (h : p 1 = 0) : Selection.survivor p 1 ![0, S] 1 = 0 := by
  simp [Selection.survivor, h]

/-- The clock converts a supplied trial frequency. One expected yield
per tick and the same yield per refresh are different rates. -/
theorem exposure_gap (S : ℝ) :
    E8Substrate.ClockScale.perElectronTime E8Substrate.ClockScale.recordTick
      (share S) E8Substrate.E8Values.Delta <
    E8Substrate.ClockScale.perElectronTime E8Substrate.ClockScale.recordTick
      (share S) 1 := by
  norm_num [E8Substrate.ClockScale.perElectronTime, E8Substrate.ClockScale.recordTick]
  linarith [share_pos S]

/-- If an interval produces an expected extra fraction p, matching
one interval by exponential growth requires log(1+p), strictly below p.
The continuous intensity assumption is stronger than a discrete share. -/
theorem discrete_gap (S : ℝ) : log (1 + share S) < share S := by
  have p := share_pos S
  rw [log_lt_iff_lt_exp (by positivity)]
  simpa [add_comm] using add_one_lt_exp p.ne'

/-- Consequence of the supplied volume derivative. At zero load `Λ = 3H²`. -/
theorem toll_gives_rate {a : ℝ → ℝ} {a₁ t S : ℝ} (ha : HasDerivAt a a₁ t) (h0 : a t ≠ 0)
    (adds : HasDerivAt (fun s => a s ^ 3) (share S * a t ^ 3) t) :
    a₁ / a t = share S / 3 ∧ 3 * (a₁ / a t) ^ 2 = share S ^ 2 / 3 ∧ 0 < 3 * (a₁ / a t) ^ 2 := by
  have h := (Record.steady_rate_iff ha h0).mp adds
  have p := share_pos S
  refine ⟨h, by rw [h]; ring, by rw [h]; positivity⟩

/-- **A moderate cost gives a tiny `Λ`.** -/
theorem rate_small (S : ℝ) : share S ^ 2 / 3 ≤ exp (-(2 * S)) / 3 := by
  have h := pow_le_pow_left₀ (share_pos S).le (share_le S) 2
  rw [← exp_nat_mul] at h
  have e : ((2 : ℕ) : ℝ) * -S = -(2 * S) := by push_cast; ring
  rw [e] at h
  linarith

/-- **Margin asks for nothing where nothing disturbs.** The least correction rate `W/R` is zero for `W = 0`. -/
theorem empty_margin (R : ℝ) : MinimumMargin.optimalGain 0 R = 0 := by simp [MinimumMargin.optimalGain]

end E8Transitions.NewSite
