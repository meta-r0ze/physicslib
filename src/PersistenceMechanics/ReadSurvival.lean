import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A reading needs the record to survive it

A channel reads a record by completed readings, each taking time `τ`. A record that decays at rate
`r` survives time `t` with probability `survival r t = exp(-r t)` (`DecayChannel`'s constant-rate
survival). The `n`-th reading completes only if the record survives `n τ`, so the expected number of
completed readings is the geometric sum `Σ_{n ≥ 1} exp(-n r τ) = q/(1 - q)` with `q = exp(-r τ)`
(`expected_reads_eq`).

* `survival_le`: if `r τ ≥ K`, one reading completes with probability at most `exp(-K)`.
* `Unread`: fewer than one completed reading is expected. `unread_of`: this holds exactly when
  `r τ > log 2` (sufficiency here).

Reading of `StateIdentity`: a channel holds a reading of a record only through completed readings;
a record expected to complete fewer than one reading in a channel is not read by that channel.
-/

noncomputable section
namespace PersistenceMechanics.ReadSurvival

/-- Survival over time `t` at constant rate `r`. -/
def survival (r t : ℝ) : ℝ := Real.exp (-(r * t))

theorem survival_le {r t K : ℝ} (h : K ≤ r * t) : survival r t ≤ Real.exp (-K) := by
  unfold survival
  exact Real.exp_le_exp.mpr (by linarith)

/-- Expected completed readings of duration `τ` before decay, in closed form. -/
def expectedReads (r τ : ℝ) : ℝ := Real.exp (-(r * τ)) / (1 - Real.exp (-(r * τ)))

/-- **The expected number of completed readings is the geometric sum.** -/
theorem expected_reads_eq {r τ : ℝ} (h : 0 < r * τ) :
    ∑' n : ℕ, survival r ((n + 1) * τ) = expectedReads r τ := by
  have hq0 : 0 ≤ Real.exp (-(r * τ)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(r * τ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : ∀ n : ℕ, survival r ((n + 1) * τ) =
      Real.exp (-(r * τ)) * Real.exp (-(r * τ)) ^ n := by
    intro n
    unfold survival
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hs]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, expectedReads, div_eq_mul_inv]

/-- Fewer than one completed reading is expected. -/
def Unread (r τ : ℝ) : Prop := expectedReads r τ < 1

/-- **A record whose decay over one reading exceeds `log 2` is not read by that channel.** -/
theorem unread_of {r τ : ℝ} (h : Real.log 2 < r * τ) : Unread r τ := by
  have hq : Real.exp (-(r * τ)) < 1 / 2 := by
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have : Real.exp (-(r * τ)) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    rwa [h2] at this
  have hpos : 0 < 1 - Real.exp (-(r * τ)) := by linarith
  unfold Unread expectedReads
  rw [div_lt_one hpos]
  linarith

end PersistenceMechanics.ReadSurvival
