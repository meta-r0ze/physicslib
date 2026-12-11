import PMSubstrate.ClockScale
import Mathlib.Tactic

/-! **Experimental/candidate module.**

# Clock composition laws

The substrate's period is `Δ = 43` root updates (`periodUpdates`; one period lasts one electron time unit,
`PMSubstrate.ClockScale.recordTick_period`).  This module records three distinct ways a system can compose
that period, counted in root updates:

* nested gating: `period = k₁ · k₂ · … · Δ`
* parallel channels: use `PersistenceMechanics.Rates.parallelRate` to sum rates
* serial waits: `lifetime = Σ lifetimeᵢ`

They are not interchangeable.  The clock formulas give the algebra. The E8
composition rule remains a model question.
-/

noncomputable section
namespace PMAtoms
open scoped BigOperators

/-- Root updates in one substrate period. -/
def periodUpdates : ℝ := (PMSubstrate.E8Values.Delta : ℝ)

theorem periodUpdates_eq : periodUpdates = 43 := by
  norm_num [periodUpdates, PMSubstrate.E8Values.Delta_eq]

/-- Nested clock period in root updates: each level multiplies the previous period by an
integer gate factor. -/
def nestedPeriod : List Nat → ℝ
  | [] => periodUpdates
  | k :: ks => (k : ℝ) * nestedPeriod ks

theorem nestedPeriod_nil : nestedPeriod [] = periodUpdates := rfl

theorem nestedPeriod_cons (k : Nat) (ks : List Nat) :
    nestedPeriod (k :: ks) = (k : ℝ) * nestedPeriod ks := rfl

theorem nestedPeriod_eq_prod_mul_tick (factors : List Nat) :
    nestedPeriod factors = (factors.prod : ℝ) * periodUpdates := by
  induction factors with
  | nil => simp [nestedPeriod]
  | cons k ks ih =>
      simp [nestedPeriod, List.prod_cons, ih]
      ring

theorem nestedPeriod_pos {factors : List Nat}
    (h : ∀ k ∈ factors, 0 < k) : 0 < nestedPeriod factors := by
  induction factors with
  | nil => unfold nestedPeriod; rw [periodUpdates_eq]; norm_num
  | cons k ks ih =>
      rw [nestedPeriod_cons]
      have hk : (0 : ℝ) < k := by exact_mod_cast h k (by simp)
      have hks : 0 < nestedPeriod ks := ih (by intro j hj; exact h j (by simp [hj]))
      exact mul_pos hk hks

/-- Nested clock flux: one over the nested period. -/
def nestedFlux (factors : List Nat) : ℝ := 1 / nestedPeriod factors

theorem nestedFlux_eq (factors : List Nat) :
    nestedFlux factors = 1 / nestedPeriod factors := rfl

theorem nestedFlux_pos {factors : List Nat}
    (h : ∀ k ∈ factors, 0 < k) : 0 < nestedFlux factors :=
  one_div_pos.mpr (nestedPeriod_pos h)

/-- Serial independent waits: lifetimes add. -/
def serialLifetime (lifetimes : List ℝ) : ℝ := lifetimes.sum

theorem serialLifetime_nil : serialLifetime [] = 0 := rfl

theorem serialLifetime_cons (t : ℝ) (ts : List ℝ) :
    serialLifetime (t :: ts) = t + serialLifetime ts := rfl

/-- Gated rate: nested flux times a per-cycle weight. -/
def clockDividedRate (factors : List Nat) (weight : ℝ) : ℝ :=
  nestedFlux factors * weight

theorem clockDividedRate_eq (factors : List Nat) (weight : ℝ) :
    clockDividedRate factors weight = weight / nestedPeriod factors := by
  unfold clockDividedRate nestedFlux
  ring

theorem clockDividedRate_pos {factors : List Nat} {weight : ℝ}
    (h : ∀ k ∈ factors, 0 < k) (hw : 0 < weight) :
    0 < clockDividedRate factors weight :=
  mul_pos (nestedFlux_pos h) hw

end PMAtoms
