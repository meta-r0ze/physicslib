import E8Constants.ProgramClasses
import E8Action.ClockAlignment
import ParticleSubstrate.ClockSites
import ParticleAction.RingSurvivors
import PersistenceMechanics.Requirements

/-!
# The clock walk is generation-blind

A clock step is a clock-axis root of the spacetime `D4`. Spacetime roots have glue key `0`
(`clockAxis_key`), and the glue key is additive (`ClockAlignment.glueKey_add`), so a step never
changes a packet's glue coset (`step_keeps_generation`). Walking forward `n` steps keeps the coset
and moves the receiver site `n` places (`forward_walk`); the same holds backward
(`backward_walk`). Every generation has a root in its coset (`exists_root_of_key`).

This is the one-step, lattice form. The walk-operator form, for the whole amplitude walk, is ParticleSubstrate
`AlignedRootWalk.walk_preserves_generation`. The record-level six pillars are in ParticleConstants `RowRecord`
(the retired supplied-firing ring screen is in git history).
-/

noncomputable section

namespace ParticleAction.ClockWalk
open E8Substrate (Generation)

open E8Action.ClockRing E8Action.ClockAlignment ParticleSubstrate.ClockSites
open E8Constants.PacketGaugeActions

/-- Clock-axis roots are spacetime roots, so their glue key is `0`. -/
theorem clockAxis_key {f : V} (hf : f ∈ clockAxisRoots) : glueKey f = 0 := by
  have h1 := (List.mem_filter.1 hf).1
  exact (of_decide_eq_true (List.mem_filter.1 h1).2).1

/-- **A ring step never changes the generation.** -/
theorem step_keeps_generation (z f : V) (hf : f ∈ clockAxisRoots) :
    glueKey (z + f) = glueKey z := by
  rw [glueKey_add, clockAxis_key hf, add_zero]

/-- There are forward and backward ring steps. -/
theorem exists_forward : ∃ f ∈ clockAxisRoots, clockReading f = 1 := by decide +kernel
theorem exists_backward : ∃ f ∈ clockAxisRoots, clockReading f = -1 := by decide +kernel

/-- Walking `n` forward steps keeps the coset and advances the site `n` places. -/
theorem forward_walk (z f : V) (hf : f ∈ clockAxisRoots) (h1 : clockReading f = 1)
    (n : ℕ) :
    glueKey (z + n • f) = glueKey z ∧ site (z + n • f) = (finRotate 43)^[n] (site z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz : z + (n + 1) • f = (z + n • f) + f := by rw [succ_nsmul]; abel
    rw [hz, step_keeps_generation _ _ hf, site_add_forward f _ h1, ih.1, ih.2,
      Function.iterate_succ_apply']
    exact ⟨rfl, rfl⟩

/-- Walking `n` backward steps keeps the coset and moves the site back `n` places. -/
theorem backward_walk (z f : V) (hf : f ∈ clockAxisRoots) (h1 : clockReading f = -1)
    (n : ℕ) :
    glueKey (z + n • f) = glueKey z ∧
      site (z + n • f) = (⇑(finRotate 43).symm)^[n] (site z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz : z + (n + 1) • f = (z + n • f) + f := by rw [succ_nsmul]; abel
    rw [hz, step_keeps_generation _ _ hf, site_add_backward f _ h1, ih.1, ih.2,
      Function.iterate_succ_apply']
    exact ⟨rfl, rfl⟩

/-- Every generation has a root in its coset. -/
theorem exists_root_of_key : ∀ g : Generation, ∃ r ∈ rootList, glueKey r = g.1 := by
  decide +kernel

end ParticleAction.ClockWalk

end
