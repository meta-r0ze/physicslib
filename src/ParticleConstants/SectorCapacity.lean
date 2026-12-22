import PersistenceMechanics.CapacityPartitioning
import PersistenceMechanics.Hierarchy
import PersistenceMechanics.LedgerSigns
import ParticleSubstrate.LineCount
import ParticleSubstrate.SectorPillarsCPG
import E8Substrate.PersistenceCounts
import ParticleAction.TierLedger
import E8Constants.ElectroweakE8
/-!
# Subsystem A: line capacity

`lineCapacity`: the principal-phase intake per line (ParticleSubstrate). `RefreshAllocation`: all service fits in
one refresh. `additive_line_reading`: Rule 1 gives the additive line budget. `provisionEntry`: a
Capacity ledger entry.
-/
noncomputable section
namespace ParticleConstants.SectorCapacity
open ParticleAction
open Finset PersistenceMechanics E8Substrate E8Substrate.E8Values
open E8Substrate.PersistenceCounts.CausalCones
open ParticleAction.ProtocolDynamics

/-- Reuse the canonical principal-phase intake; no second capacity value. -/
abbrev lineCapacity : ℝ := ParticleSubstrate.SectorPillarsCPG.lineIntake

/-- [Execution contract] All service must fit in one refresh. Overhead is PER
worker; its sum is the total h in the count bound. This is aggregate divisible
service, not a theorem selecting physical independent lines or a tick schedule. -/
structure RefreshAllocation {J : Type*} [Fintype J]
 (w : ℝ) (overhead : J → ℝ) (service : Unit → J → ℝ) : Prop where
 workload_nonneg : 0≤w
 overhead_nonneg : ∀ j,0≤overhead j
 rule1 : CapacityPartitioning.Feasible (fun _ : Unit => w) (fun _ : J => lineCapacity) overhead service

/-- **When one line can serve.** A single line has a refresh allocation exactly when work and overhead
are nonnegative and fit in its intake. -/
theorem refreshAllocation_one_line (w overhead : ℝ) :
    RefreshAllocation w (fun _ : Unit => overhead) (fun _ _ => w) ↔
      0 ≤ w ∧ 0 ≤ overhead ∧ w + overhead ≤ lineCapacity :=
  ⟨fun h => ⟨h.workload_nonneg, h.overhead_nonneg (), by simpa using h.rule1.fits ()⟩,
   fun h => ⟨h.1, fun _ => h.2.1,
    ⟨fun _ _ => h.1, fun _ => by simp, fun _ => by simpa using h.2.2⟩⟩⟩

/-- The Rule 1 allocation also gives LineCount's additive real phase budget,
IF service-plus-overhead is the admitted independent-line phase reading. -/
theorem additive_line_reading {n : ℕ} {w : ℝ} {overhead : Fin n → ℝ}
 {service : Unit → Fin n → ℝ} (hf : RefreshAllocation w overhead service) :
 w+∑ j,overhead j = ∑ j,(service () j+overhead j) ∧
 ⌈(w+∑ j,overhead j)/lineCapacity⌉₊≤n := by
 have hs : ∑ j,service () j=w := hf.rule1.serves ()
 have ha : w+∑ j,overhead j=∑ j,(service () j+overhead j) := by
   rw [sum_add_distrib,hs]
 refine ⟨ha,ParticleSubstrate.LineCount.additive_line_count n _ _ ?_ ha⟩
 intro j
 simpa using hf.rule1.fits j

/-- Positive provision relative to a named baseline; no saving is inferred
from unused capacity. The paid amount is an explicit pricing input. -/
def provisionEntry (amount : ℝ) (ha : 0≤amount) : LedgerSigns.Entry :=
 ⟨amount,0,ha,le_rfl⟩

end ParticleConstants.SectorCapacity
