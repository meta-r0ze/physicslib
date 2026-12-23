import E8Constants.RepairBudget
import E8Action.Machine.CoherentRecordRestoration

/-!
# The scalar budget with a coherent restorer as the repair

Paper II's `CoherentRecordRestoration` gives an explicit unitary, retained-record restorer of the actual reference
tangent: live and record copies of the lepton-doublet modes, record prepared in the reference, and
the mode exchange. Its protocol is restated here in the same form and plugged into
`E8Constants.RepairBudget.ExactRepair`.

* `coherent_repair`: the exchange protocol is an `ExactRepair`: it returns every displacement,
  not only small ones, exactly to the reference.
* Applying `RepairBudget.repair_gain` to this witness gives trace three.
  The swap itself is one operation. Identifying the scalar account with
  restored gain remains a readout condition.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace E8Constants.CoherentBudget
open E8Constants.ReferenceDirections (RepairDisplacement)
open E8Constants.ReferenceDirections.DoubletChart
open Matrix E8Action.CoherentRecordRestoration E8Action.BranchMixerSynthesis
abbrev Modes := Fin 2 ⊕ Fin 2

theorem displacement_reference : displacement referenceDoublet = 0 := by
  simp [displacement, referenceDoublet]

theorem displacement_input (d : RepairDisplacement) : displacement (input d) = d := by
  rcases d with ⟨x, z⟩
  ext <;> simp [displacement, input, referenceDoublet, tangent]
  ring_nf
  simp

def prepare (d : RepairDisplacement) : Modes → ℂ := Sum.elim (input d) referenceDoublet
def update (ψ : Modes → ℂ) : Modes → ℂ := exchange *ᵥ ψ
def observe (ψ : Modes → ℂ) : RepairDisplacement := displacement (fun s => ψ (.inl s))

theorem exact (d : RepairDisplacement) : observe (update (prepare d)) = 0 := by
  simp only [observe, update, prepare, exchange_action, Sum.elim_inl]
  exact displacement_reference

/-- **The coherent restorer is an exact repair.** -/
def coherent_repair : RepairBudget.ExactRepair where
  T := Modes → ℂ
  prepare := prepare
  run := update
  observe := observe
  K := ContinuousLinearMap.id ℝ RepairDisplacement
  exact_small := Filter.Eventually.of_forall exact
  net_derivative := by
    have h : (fun d : RepairDisplacement => d - observe (update (prepare d))) = id := by
      funext d; rw [exact]; simp
    rw [h]; exact hasFDerivAt_id (0 : RepairDisplacement)

end E8Constants.CoherentBudget
