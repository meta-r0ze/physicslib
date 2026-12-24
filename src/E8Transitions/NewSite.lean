import E8Transitions.Growth
import PersistenceMechanics.Gibbs

/-!
# If a new site is offered at a cost

Suppose a site may, once per interval, stay (cost `0`) or add a site (cost `S` events), and that selection weighs the two.

* `share_eq`: the share that adds is `1/(1 + eˢ)`. `share_pos`, `share_le`: it is positive and at most `e⁻ˢ`.
* `prior_shifts_cost`: if adding is offered more or less often than staying, that only shifts `S`.
* `no_offer`: if it is never offered, it never happens at any cost.
* `toll_gives_rate`, `rate_small`: if every site adds this share, then `H = share/3` and `0 < Λ ≤ e⁻²ˢ/3` at zero load.

**Not derived:** that the offer exists, its interval (a tick or a refresh), and `S`. So this gives no value of `Λ`. It says what
a value would rest on.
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

/-- **Unequal priors only shift the cost.** If adding is offered `p₁/p₀` times as often as staying, the share is that of the
cost `S - log (p₁/p₀)`. So the form of the share does not depend on the priors, as long as adding is offered at all. -/
theorem prior_shifts_cost (S : ℝ) (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) :
    Selection.survivor p 1 ![0, S] 1 = share (S - log (p 1 / p 0)) := by
  have h0 := hp 0
  have h1 := hp 1
  rw [share_eq, exp_sub, exp_log (div_pos h1 h0)]
  simp only [Selection.survivor, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul,
    exp_zero, exp_neg]
  have := exp_pos S
  field_simp
  ring

/-- Adding that is never offered never happens, at any cost. -/
theorem no_offer (S : ℝ) (p : Fin 2 → ℝ) (h : p 1 = 0) : Selection.survivor p 1 ![0, S] 1 = 0 := by
  simp [Selection.survivor, h]

/-- Consequence of the supplied volume derivative. At zero load `Λ = 3H²`. -/
theorem toll_gives_rate {a : ℝ → ℝ} {a₁ t S : ℝ} (ha : HasDerivAt a a₁ t) (h0 : a t ≠ 0)
    (adds : HasDerivAt (fun s => a s ^ 3) (share S * a t ^ 3) t) :
    a₁ / a t = share S / 3 ∧ 3 * (a₁ / a t) ^ 2 = share S ^ 2 / 3 ∧ 0 < 3 * (a₁ / a t) ^ 2 := by
  have h := (Growth.steady_rate_iff ha h0).mp adds
  have p := share_pos S
  refine ⟨h, by rw [h]; ring, by rw [h]; positivity⟩

/-- **A moderate cost gives a tiny `Λ`.** -/
theorem rate_small (S : ℝ) : share S ^ 2 / 3 ≤ exp (-(2 * S)) / 3 := by
  have h := pow_le_pow_left₀ (share_pos S).le (share_le S) 2
  rw [← exp_nat_mul] at h
  have e : ((2 : ℕ) : ℝ) * -S = -(2 * S) := by push_cast; ring
  rw [e] at h
  linarith

end E8Transitions.NewSite
