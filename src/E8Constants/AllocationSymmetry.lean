import E8Constants.SelectedAvailability
import E8Constants.PreparationSelection
import E8Substrate.PersistenceMaximin

/-! ## Which sample is transitive?

Distinguish the channel symmetry before readout from the six preserved
types after readout. A transitive schedule and its invariant workload
are separate assertions. -/
namespace E8Constants
open AvailabilityAudit General.ReferenceCapacity
open Fin.NatCast

/-- Independent direction and phase moves reach the full grid.
The direction move is extra relative to the D4 diagram group. -/
theorem grid_reachable (a b : Grid) :
    ∃ i j : ℕ, gridTick^[j] (dirTick^[i] a) = b := by
  obtain ⟨i,hi⟩ := dir_cycle_transitive a.1 b.1
  have hd (k : ℕ) : dirTick^[k] a = ((finRotate 4)^[k] a.1,a.2) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl
  refine ⟨i,(b.2-a.2).val,?_⟩
  rw [hd,hi,tick_iter,rot_add]
  simp [Fin.cast_val_eq_self]

/-- Maximin supplies the selected grid law without assuming a direction
symmetry. It still needs every address to be an equally exposed claim. -/
theorem grid_exclusion_of_maximin (μ : Mass) (h : E8Substrate.PersistenceMaximin.Maximin μ)
    (x : Grid) : excluded μ x = 171/172 := by
  rw [(E8Substrate.PersistenceMaximin.maximin_iff_selected μ).mp h]
  exact SelectedAvailability.selected_excluded x

namespace CarrierReadoutOrbits
open CarrierActions GaugeReadoutWeights
local instance : Nonempty Packet := ⟨enumeration.symm 0⟩
/-- The internal weak and colour gates cannot mix all sixteen slots. -/
theorem packet_not_transitive :
    ¬ ∀ x y : Packet, ∃ gs : List Gate, run gs x = y := by
  intro h
  have he := (protocol_reachable_iff _ _).mp (h (representative .e) (representative .n))
  rw [representative_type, representative_type] at he
  contradiction

/-- Maximin is an alternative to inherited channel symmetry. Applied
to actual packets rather than types it fixes each type weight per slot. -/
theorem weights_of_packet_maximin (w : RequirementTable.Ty → ℝ)
    (h : E8Substrate.PersistenceMaximin.Maximin (typed w)) :
    w = uniformWeights := by
  apply weights_unique
  rw [typed_uniform]
  exact (E8Substrate.PersistenceMaximin.maximin_iff_selected _).mp h
end CarrierReadoutOrbits
end E8Constants
