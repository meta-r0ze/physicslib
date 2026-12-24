import E8Transitions.Record
import PersistenceMechanics.Gibbs
import PersistenceMechanics.MinimumMargin

/-!
# The Toll and the Margin of a new site

PM calls the step replication: write the Map onto fresh Capacity. At each site and tick there are two options, stay
(cost `0`) or add a site (cost `S` events, the Toll).

**Toll.** Selection weighs the options by cost (`Gibbs.probability`).
* `share_eq`: the share that adds a site is `1/(1 + eˢ)`.
* `share_pos`: a finite cost never forbids it. `share_le`: the share is at most `e⁻ˢ`.
* `toll_gives_rate`: the same share at every site makes the volume grow in proportion to itself. That is a constant
  rate, with `Λ = share²/3 > 0` at zero load. `rate_small`: `Λ ≤ e⁻²ˢ/3`. So a moderate cost gives a tiny `Λ`.
* `toll_of_share`: the share fixes the cost.

**Margin.** A reserve of size `R` against disturbances of size `W` per tick needs correction at the rate `W/R` and no
more (`MinimumMargin.minimum_iff`). Where nothing disturbs, no rate is asked for (`empty_margin`). So in empty space
Margin adds no sites, and only the Toll sets the rate.

**Readings:** a new site is weighed by the same survival law as a decay (`HazardForm`), once per site and tick, with one
event as the unit (`TollAmplitude`). The value of `S` is open.
-/

noncomputable section
namespace E8Transitions.NewSite
open Real PersistenceMechanics

/-- The share of ticks in which a site adds a site at the cost `S`. -/
def share (S : ℝ) : ℝ := Gibbs.probability 1 ![0, S] 1

theorem share_eq (S : ℝ) : share S = 1 / (1 + exp S) := by
  have h : exp (-S) * exp S = 1 := by rw [← exp_add]; simp
  simp only [share, Gibbs.probability, Gibbs.partition, Gibbs.weight, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul, one_mul, neg_zero, exp_zero]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

/-- **A finite cost never forbids a new site.** -/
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

/-- **The Toll gives a constant rate and a positive `Λ`.** Every site adds the same share per tick, so the volume `a³`
grows by `share · a³`. At zero load `Λ = 3H²`. -/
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
