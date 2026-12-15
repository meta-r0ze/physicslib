import PersistenceMechanics.CapacityPartitioning
import ParticleAction.Transfer.GenerationLink
import Mathlib.Tactic

set_option linter.unusedSectionVars false

/-!
# Balanced transfer on a supplied generation policy

The policy, its nonnegative rates and its population bound are inputs.
Bounded drift is the canonical CapacityPartitioning.bounded_backlog_zero_drift
result, applied at each index. There is no second backlog-growth proof here.
Symmetric pair rates satisfy balance automatically. This condition alone
selects neither a positive transfer workload nor a mixing amplitude.
-/

noncomputable section
namespace ParticleTransfer.GenerationPersistence

section transfer_persistence
variable {g : Type*} [DecidableEq g] [Fintype g]

/-- A transfer policy assigns nonnegative rates between generations.
`r i j` is the transfer rate from generation i to generation j. -/
def IsTransferPolicy (r : g → g → ℝ) : Prop := ∀ i j, 0 ≤ r i j

/-- Net drift into generation i: inflow minus outflow.
Positive means the generation is gaining population; negative means draining. -/
def net_drift (r : g → g → ℝ) (i : g) : ℝ := ∑ j, r j i - ∑ j, r i j

/-- A transfer policy is balanced at generation i if net drift is zero. -/
def BalancedAt (r : g → g → ℝ) (i : g) : Prop := ∑ j, r j i = ∑ j, r i j

/-- A transfer policy is balanced if it is balanced at every generation. -/
def Balanced (r : g → g → ℝ) : Prop := ∀ i, BalancedAt r i

/-- Persistence selects balanced transfer. If bounded population is required
and transfer rates are nonnegative, then the net drift must be zero at each
generation. A policy that starves any generation cannot persist. -/
theorem persistence_selects_balanced (r : g → g → ℝ)
    (_hpolicy : IsTransferPolicy r)
    (hbacklog : ∃ B : ℝ, ∀ i, ∀ n : ℕ, |(net_drift r i)| * ↑n ≤ B) :
    Balanced r := by
  intro i
  obtain ⟨B,hB⟩ := hbacklog
  have hz : net_drift r i=0 :=
    PersistenceMechanics.CapacityPartitioning.bounded_backlog_zero_drift 0 _ B
      (fun n => by simpa [mul_comm] using hB i n)
  exact sub_eq_zero.mp hz

/-- For three generations with symmetric transfer rates, balanced transfer
holds trivially (inflow = outflow for each gen by symmetry). -/
theorem three_gen_balanced_trivial (r : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, r i j = r j i) :
    Balanced r := by
  intro i
  simp [BalancedAt]
  -- By symmetry, inflow = sum of r j i = sum of r i j = outflow
  congr! 1
  apply hsym

end transfer_persistence
end ParticleTransfer.GenerationPersistence
