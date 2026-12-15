import ParticleTransfer.ChordBranch
import PersistenceMechanics.CoherentAction

/-!
# Coherence tests for supplied phases

These are phase-window and exact restoration predicates. The Delta
specialization uses a frame count, not a derived physical duration.
PreparationSpreadBound is an input. No generator or amplitude is selected.
-/

noncomputable section
namespace ParticleTransfer.FlavorCoherence

open ParticleTransfer.ChordBranch

/-- Phase drift over a tick. -/
def phaseDrift (e : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  t * (e 2 - e 0)

/-- Coherent branch: phase drift stays within one half-turn. -/
def coherentBranch (e : Fin 3 → ℝ) (t : ℝ) : Prop :=
  phaseDrift e t ≤ Real.pi

theorem coherentBranch_iff_tStar (e : Fin 3 → ℝ) (t : ℝ)
    (ht : 0 < t) (h02 : e 0 < e 2) :
    coherentBranch e t ↔ t ≤ tStar e := by
  unfold coherentBranch phaseDrift
  exact branch_iff_tick_le e t ht h02

/-- The substrate (E8Substrate.E8Values.Delta : ℝ) is coherent when the spread is at most `π/43`. -/
theorem frameCountCoherent (e : Fin 3 → ℝ) (h02 : e 0 < e 2)
    (hspread : e 2 - e 0 ≤ Real.pi / (E8Substrate.E8Values.Delta : ℝ)) :
    coherentBranch e (E8Substrate.E8Values.Delta : ℝ) := by
  unfold coherentBranch phaseDrift
  exact frame_count_branch_condition e h02 hspread

/-- Exact per-step restoration: the phase step is a full `2π` multiple. -/
def perStepRestores (phaseStep : ℝ) : Prop :=
  ∃ n : ℤ, phaseStep = 2 * Real.pi * (n : ℝ)

theorem zero_restores : perStepRestores 0 :=
  ⟨0, by norm_num⟩

/-- A phase-preserving update has unit modulus. -/
theorem phaseWeight_unit (phase : ℝ) :
    Complex.normSq (PersistenceMechanics.CoherentAction.phaseWeight phase) = 1 :=
  PersistenceMechanics.CoherentAction.phaseWeight_normSq phase

/-- The physical preparation spread is an explicit input. -/
def PreparationSpreadBound (e : Fin 3 → ℝ) : Prop :=
  e 2 - e 0 ≤ Real.pi / (E8Substrate.E8Values.Delta : ℝ)

theorem frameCountCoherent_of_preparation (e : Fin 3 → ℝ) (h02 : e 0 < e 2)
    (h : PreparationSpreadBound e) : coherentBranch e (E8Substrate.E8Values.Delta : ℝ) :=
  frameCountCoherent e h02 h

end ParticleTransfer.FlavorCoherence
